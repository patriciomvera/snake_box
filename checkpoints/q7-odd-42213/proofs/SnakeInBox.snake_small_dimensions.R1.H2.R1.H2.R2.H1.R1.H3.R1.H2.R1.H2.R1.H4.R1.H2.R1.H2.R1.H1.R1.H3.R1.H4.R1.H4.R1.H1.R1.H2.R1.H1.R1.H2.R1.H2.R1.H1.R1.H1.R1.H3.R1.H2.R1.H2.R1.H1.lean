import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2742106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 97318121824393) (lf 9445602264933595545760) (lf 9003074085041039229124)) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 8781505959783715618958) (lf 1053962173398220994) (lf 13503584176538181550126)) (node (node (lf 450583) (lf 139654083887216) (lf 450583) (lf 450583)) (lf 101716973625493) (lf 5839151123) (lf 974903)) (node (lf 1368227) (lf 4094009373) (lf 123709890863261) (lf 3260685))) (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 1613957) (lf 131407143297191)) (node (node (lf 113811198697607) (lf 126455917625396) (lf 113811198697607) (lf 113811198697607)) (lf 62125695639569) (lf 14832738445) (lf 62129856946225)) (node (lf 1476558856) (lf 101717107859607) (lf 134155184259220) (lf 1144052309766652090)) (node (lf 125905692598437) (lf 4362592311) (lf 69825364418639) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 127008023109831) (lf 1080992019110461608)) (node (node (lf 1812111379) (lf 125357211287616) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 16040730831) (lf 9445818464107210014896)) (node (lf 51131384569877) (lf 1531963) (lf 118211594469526) (lf 572024230268092478)) (node (lf 56628540153895) (lf 140200686117047) (lf 53332622934096) (lf 3178813))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 127556637982856) (lf 132507057627309)) (node (node (lf 3556941829) (lf 131955757547606) (lf 3556941829) (lf 3556941829)) (lf 92484965266054652776169490) (lf 12396716465226540220432) (lf 2007267)) (node (lf 51678791516174) (lf 1548349) (lf 14698569883) (lf 141304291655872)) (node (lf 6715398561535624495238) (lf 106115691389105) (lf 6913040483) (lf 3195211)))) (node (node (node (node (lf 1161947396767268868) (lf 3285391) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 97318121808009) (lf 1614019) (lf 9003074083391570215076)) (node (node (lf 9887797121271134789636) (lf 123156577386536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62125695688745) (lf 7315529805) (lf 140203907735759)) (node (lf 5838921751) (lf 9002839869819446395028) (lf 1728659) (lf 7986798679)) (node (lf 29140078370853) (lf 103916399665309) (lf 53332690034775) (lf 3178773))) (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 1532077) (lf 15369543813) (lf 1071984270166769830)) (node (node (lf 26939175854089) (lf 105565330604086) (lf 26939175854089) (lf 26939175854089)) (lf 91882494649641645491191824) (lf 5436465223) (lf 62129789599792)) (node (lf 163848) (lf 855785096552530070) (lf 1761367) (lf 7315628093)) (node (lf 99517413499013) (lf 8523358271) (lf 123710025195735) (lf 3244331))) (node (node (node (lf 2617319431) (lf 15771861020) (lf 2617319431) (lf 2617319431)) (lf 3984766962290204639244) (lf 8486466157489704943750) (lf 2056427)) (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (lf 132504104607889) (lf 16040845519) (lf 9445818463007429755056)) (node (lf 121506840682651) (lf 8254890043) (lf 6376104027) (lf 140203773386943)) (node (lf 88858040197222780681601030) (lf 864796144299327662) (lf 123710025212113) (lf 3277119))) (node (node (node (lf 1140924423) (lf 15033720928) (lf 1140924423) (lf 1140924423)) (lf 4228243495) (lf 745549) (lf 1067481769849749676)) (node (node (lf 10537312403) (lf 15772418144) (lf 10537312403) (lf 10537312403)) (lf 12550856883) (lf 123709085573265) (lf 2056403)) (node (lf 106113677893777) (lf 33539064504349) (lf 53332555816989) (lf 3195139)) (node (lf 1384489) (lf 141300197744817) (lf 1876069) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 1613893) (lf 56631493189671)) (node (node (lf 112710479126669) (lf 131952670539816) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605737) (lf 3984911095072614285324) (lf 140203773452463)) (node (lf 5838921751) (lf 34638307680295) (lf 14832787653) (lf 1040507)) (node (lf 55528088969221) (lf 103915996946589) (lf 69825498701911) (lf 3326235))) (node (node (node (lf 10000343173) (lf 139647641436176) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 1468220762757849094) (lf 128108608659625)) (node (node (lf 360314359609671688) (lf 125356540198966) (lf 360314359609671688) (lf 360314359609671688)) (lf 106114751783057) (lf 6375989319) (lf 141303419363561)) (node (lf 10404369013426366930962) (lf 106115288719541) (lf 423386199232135190) (lf 67077457805372)) (node (lf 8412526040113757855906) (lf 4228309039) (lf 140202833862863) (lf 3178801))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 15638077639) (lf 7584194637)) (node (node (lf 14161207443) (lf 15436636262) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497320592) (lf 1712209) (lf 1007715)) (node (lf 6936696433977169445004) (lf 12685107379) (lf 6376087579) (lf 1153061708313116862)) (node (lf 96218610196615) (lf 35738289143856) (lf 141302345474209) (lf 3293509))) (node (node (node (lf 2751602697) (lf 15436374118) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 1679555) (lf 62129856897071)) (node (node (lf 12147990677) (lf 15772450916) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 123709085556881) (lf 1728691)) (node (lf 105563922071696) (lf 35738221977629) (lf 6510321693) (lf 3285391)) (node (lf 26940786647049) (lf 106115557105825) (lf 59380406698020) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 1679557) (lf 531481387455791142)) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 14832738501) (lf 9372026984762365821102)) (node (lf 100065692762246) (lf 531458844581576726) (lf 14832672917) (lf 8523833403)) (node (lf 88255274378863047984037892) (lf 35738356244535) (lf 8523620447) (lf 3309861))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 13893165191) (lf 16175145189)) (node (node (lf 7674638256168252850312) (lf 139650191573046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 7449731087) (lf 141303419314353)) (node (lf 119859250946194) (lf 105565532897460) (lf 4353854987594686316566) (lf 69826438225983)) (node (lf 1368103) (lf 96114251527134608856891438) (lf 1144037465621479630) (lf 3309873))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 14027366537) (lf 7315497005)) (node (node (lf 3556941843) (lf 123159664394326) (lf 3556941843) (lf 3556941843)) (lf 3557187603) (lf 53331750395921) (lf 811059)) (node (lf 8117414157133615890572) (lf 16845889723) (lf 16846135515) (lf 141304358772929)) (node (lf 127004935774343) (lf 4362567728) (lf 9445746397716005126304) (lf 3227975))) (node (node (node (lf 9731907717) (lf 16107462768) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 1794255) (lf 69826438291535)) (node (node (lf 188435) (lf 131956831289446) (lf 188435) (lf 188435)) (lf 32988906012692) (lf 132506252353681) (lf 2007221)) (node (lf 319523) (lf 4362575901) (lf 123709890977949) (lf 3178761)) (node (lf 26391030824968) (lf 141300197695649) (lf 128108474425509) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 155653) (lf 155653)) (lf 128104984289447) (lf 9445602264933595480224) (lf 9003074085041039229092)) (node (node (lf 42333143965709) (lf 105564391079976) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 1679437) (lf 140203907735783)) (node (lf 712727) (lf 6936804533563976614036) (lf 1522266157846519826) (lf 8523800679)) (node (lf 1466531) (lf 95507501207548606221221916) (lf 14832738461) (lf 3162383))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 2483101701) (lf 2483101701)) (lf 1342104577880981538) (lf 15369543813) (lf 1071984270166999238)) (node (node (lf 95667176464518) (lf 15772057652) (lf 95667176464518) (lf 95667176464518)) (lf 62126769446929) (lf 15906480269) (lf 62129722499121)) (node (lf 180244) (lf 105015642841239) (lf 134154513055892) (lf 8255283293)) (node (lf 99517145063557) (lf 69823350956087) (lf 6376054863) (lf 3326247))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 118211393151111) (lf 1941739)) (node (node (lf 3422724115) (lf 126456722931776) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 14027448463) (lf 8892402629997261095088)) (node (lf 414347110381682700) (lf 4228358203) (lf 122060220711062) (lf 572022031244836926)) (node (lf 56627600613383) (lf 140200686117039) (lf 6510329948) (lf 3195197))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 127557309087880) (lf 130307497500845)) (node (node (lf 29139004465157) (lf 139652339056726) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 15101206735) (lf 2007251)) (node (lf 51681207468054) (lf 35738222026805) (lf 9224371956933029675162) (lf 141303352131776)) (node (lf 8486322024707362447522) (lf 106115691389089) (lf 1594330349893869602) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 128104984289445) (lf 1630403) (lf 9003074085041038983332)) (node (node (lf 86321394720901) (lf 125355600674856) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 6241755205) (lf 140203907735727)) (node (lf 5838659603) (lf 9002857884217955877012) (lf 14698602707) (lf 7986798647)) (node (lf 55528357437477) (lf 106115557138605) (lf 69825498701915) (lf 3277077))) (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 44531361898505) (lf 13087719478) (lf 44531361898505) (lf 44531361898505)) (lf 106114751783081) (lf 6376005711) (lf 62129655382064)) (node (lf 1269787) (lf 828762948696850582) (lf 52232641470535) (lf 8188166236)) (node (lf 125906229502117) (lf 4228341815) (lf 140202833862875) (lf 3260715))) (node (node (node (lf 4764803079) (lf 131951865233436) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 14027382981) (lf 1941613)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (lf 7084346957107568115856) (lf 14966972559) (lf 1007735)) (node (lf 86322065875085) (lf 4228341811) (lf 6241869907) (lf 1153061709118554334)) (node (lf 88859811084653856798556166) (lf 1144019871287689390) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 2751537159) (lf 15301640227) (lf 2751537159) (lf 2751537159)) (lf 3154436111) (lf 745551) (lf 1957999)) (node (node (lf 12147925139) (lf 131956428636256) (lf 12147925139) (lf 12147925139)) (lf 12282388627) (lf 15101206733) (lf 2056371)) (node (lf 123705863938193) (lf 4094124085) (lf 6241869853) (lf 3227907)) (node (lf 26940786663461) (lf 141300197744801) (lf 59930162520101) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 55530505150469) (lf 61029808136231)) (node (node (lf 112711552835717) (lf 139649252048936) (lf 112711552835717) (lf 112711552835717)) (lf 26941055115281) (lf 14027432133) (lf 140203773255855)) (node (lf 47832446984199) (lf 34638307581975) (lf 14832787605) (lf 1007707)) (node (lf 55528894341157) (lf 864795044787617948) (lf 6510338135) (lf 3178789))) (node (node (node (lf 11074084997) (lf 10469269532) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 1468229558850871302) (lf 16175145191)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 7449731143) (lf 132507191877809)) (node (lf 120407060603027) (lf 101717107974313) (lf 531476438915366934) (lf 7248511036)) (node (lf 8412490009117514285188) (lf 69823216672815) (lf 140202699612375) (lf 3211569))) (node (node (node (lf 4764917767) (lf 12080021539) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 14027382921) (lf 7584194605)) (node (node (lf 7748434236364146507923) (lf 1925315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 62128917192783) (lf 1007699)) (node (lf 8117288054694580748428) (lf 12685107355) (lf 4501428942933745877018) (lf 1148555359906676926)) (node (lf 127005338443943) (lf 4362584124) (lf 1153045214564942032) (lf 3342661))) (node (node (node (lf 9740061023700435124228) (lf 1925155) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 1794253) (lf 69826572574799)) (node (node (lf 12147925125) (lf 131956697071716) (lf 12147925125) (lf 12147925125)) (lf 33538661834773) (lf 16175079633) (lf 1126034062429536434)) (node (lf 123156108116112) (lf 4362575925) (lf 6241755165) (lf 3293443)) (node (lf 26391030841380) (lf 141300197728433) (lf 55531914428452) (lf 3277139)))) (node (node (node (node (lf 1597587) (lf 92368640737296) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 15369609413) (lf 531485236082032678)) (node (node (lf 5301739535) (lf 117659824472116) (lf 5301739535) (lf 5301739535)) (lf 62125695672337) (lf 15906480325) (lf 9372022478413690945710)) (node (lf 117657878806662) (lf 531454995955236886) (lf 16443285653) (lf 17114816731)) (node (lf 88255274414894044026257412) (lf 4362592315) (lf 69825364451415) (lf 3326245))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 15503909063) (lf 132506789388457)) (node (node (lf 7674638256168252833928) (lf 13087801408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 4058707078566841466894) (lf 132506789224625)) (node (lf 1286173) (lf 101717040857256) (lf 122609976533143) (lf 572024230805094494)) (node (lf 30239724216359) (lf 106115691405495) (lf 1144036915530088654) (lf 3227955))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 127557309087940) (lf 13429734148748914294828)) (node (node (lf 29139004465171) (lf 125358687682646) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 62127843418129) (lf 679987)) (node (lf 6375858203) (lf 12550824091) (lf 14832853147) (lf 141303419248833)) (node (lf 100617059360903) (lf 106115691421873) (lf 1153045214564843680) (lf 3293511))) (node (node (node (lf 11342520453) (lf 17046683683) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 1925327) (lf 69826438291503)) (node (node (lf 3691175955) (lf 139653412798566) (lf 3691175955) (lf 3691175955)) (lf 29140413874196) (lf 8855446076609906966672) (lf 1040503)) (node (lf 417827) (lf 33538661785629) (lf 14832853149) (lf 3227913)) (node (lf 97318121824421) (lf 141300197630113) (lf 130307497681061) (lf 3228003))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 286725) (lf 286725)) (lf 128105521160359) (lf 9445602264933327044768) (lf 8707908163813707907236)) (node (node (lf 42333143932933) (lf 13087604776) (lf 42333143932933) (lf 42333143932933)) (lf 35737416622121) (lf 5436448837) (lf 132507192058063)) (node (lf 3691175943) (lf 9002857885867424759972) (lf 1761491) (lf 8523800663)) (node (lf 1859747) (lf 106115557187765) (lf 1008927827197264028) (lf 3244303))) (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 15369609413) (lf 1071984270166999206)) (node (node (lf 113261375774854) (lf 131953475846196) (lf 113261375774854) (lf 113261375774854)) (lf 91882494649641645491191848) (lf 8707854109071898083468) (lf 62129789829200)) (node (lf 1476558856) (lf 105015642742935) (lf 1098999269451923604) (lf 8255283261)) (node (lf 125906229469349) (lf 4362592303) (lf 8523604055) (lf 3162411))) (node (node (node (lf 1006706695) (lf 125354795368476) (lf 1006706695) (lf 1006706695)) (lf 7315234853) (lf 127007486173319) (lf 1958123)) (node (node (lf 5570207763) (lf 15772155968) (lf 5570207763) (lf 5570207763)) (lf 132504104607913) (lf 14966972615) (lf 9445818464107209818288)) (node (lf 414364153013288972) (lf 4094124083) (lf 999917328870719638) (lf 141304358985951)) (node (lf 56628540203047) (lf 140200551866551) (lf 6510329936) (lf 3326269))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719375) (lf 127557309071496) (lf 1080994218402152620)) (node (node (lf 10182836931262867980292) (lf 125359358771296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550840499) (lf 16174948559) (lf 2007219)) (node (lf 51681207468046) (lf 35738222026781) (lf 1810525) (lf 3162371)) (node (lf 8486285992611741450374) (lf 141300197744825) (lf 15504023779) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 101716705222793) (lf 1728707) (lf 1892455)) (node (node (lf 112709673787525) (lf 126455112319016) (lf 112709673787525) (lf 112709673787525)) (lf 62126769446959) (lf 7315497029) (lf 132507191861423)) (node (lf 47832446984211) (lf 9002857885867424645268) (lf 14430134419) (lf 7986667575)) (node (lf 29139809902597) (lf 106115557138589) (lf 6510338139) (lf 3277083))) (node (node (node (lf 4630814725) (lf 15771762704) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 56630687948871) (lf 132506789404901)) (node (node (lf 44533509398537) (lf 117659958689846) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 7449747535) (lf 132507192107241)) (node (lf 3959660571) (lf 855785096552431766) (lf 52232641372183) (lf 8188166204)) (node (lf 125906229436549) (lf 69823216705591) (lf 123710025162959) (lf 3309867))) (node (node (node (lf 1543626759) (lf 139648446742556) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 15637995717) (lf 7584194661)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320616) (lf 16040714383) (lf 974931)) (node (lf 121506840682637) (lf 8254906427) (lf 8255152219) (lf 1153061709118554302)) (node (lf 88859811120685952352403462) (lf 1144019321196298414) (lf 123710025113761) (lf 3178821))) (node (node (node (lf 1140924421) (lf 15302156388) (lf 1140924421) (lf 1140924421)) (lf 7449468967) (lf 181425459019852) (lf 69826572574823)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 16174948557) (lf 1859795)) (node (lf 123708011454621) (lf 4094124061) (lf 6510321741) (lf 3252619)) (node (lf 22542605918217) (lf 106115557171377) (lf 59930162274341) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 178125984538628) (lf 531485236082262086)) (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672361) (lf 14832771277) (lf 9372026984762366017742)) (node (lf 118209782145171) (lf 279253416822489110) (lf 14161584277) (lf 1007675)) (node (lf 55528894275589) (lf 851282596235411612) (lf 69825498701903) (lf 3195173))) (node (node (node (lf 13221568645) (lf 10940022812) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 14430101703) (lf 132506789404841)) (node (node (lf 7674566190327676371080) (lf 15772074038) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 5302181903) (lf 141303419347153)) (node (lf 102265051635858) (lf 106115288719529) (lf 531472590289027094) (lf 2089087)) (node (lf 8412526037914533249156) (lf 8523341879) (lf 140202699579599) (lf 3244337))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 15637995657) (lf 7315693645)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 53331750412305) (lf 1007667)) (node (lf 8117414157133615939732) (lf 16845873339) (lf 14967087323) (lf 141304358904033)) (node (lf 100616656707719) (lf 35738289143856) (lf 1013431976714698912) (lf 3162439))) (node (node (node (lf 9731907719) (lf 1925283) (lf 9731907719) (lf 9731907719)) (lf 16040468655) (lf 1925325) (lf 69826572574767)) (node (node (lf 810733704834072708) (lf 139653278580836) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661720085) (lf 15101206673) (lf 2007269)) (node (lf 1335331) (lf 35738221912093) (lf 12839366271999406604316) (lf 3326211)) (node (lf 22542538801160) (lf 106115288670369) (lf 486444291670442020) (lf 3178845)))) (node (node (node (node (lf 873787397950718084) (lf 98965710602256) (lf 873787397950718084) (lf 873787397950718084)) (lf 483373) (lf 13758931077) (lf 128108608413863)) (node (node (lf 9961593105863934074886) (lf 123157382692916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 13758931085) (lf 1974385)) (node (lf 1543675913) (lf 531458844581478422) (lf 134155184259268) (lf 17114816699)) (node (lf 99517413531813) (lf 69823350956091) (lf 6376087639) (lf 3211559))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 14430036103) (lf 15638241449)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 14027448519) (lf 141303419117745)) (node (lf 33537051025429) (lf 105565532897448) (lf 122060220809414) (lf 572024230805094462)) (node (lf 56628003282983) (lf 140200686117051) (lf 1843297) (lf 3277107))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488437388) (lf 114362498449544) (lf 132507057823949)) (node (node (lf 1946329093) (lf 126458199326806) (lf 1946329093) (lf 1946329093)) (lf 3691405331) (lf 62128917192721) (lf 549504032302579762)) (node (lf 6375858199) (lf 16845856923) (lf 16846151899) (lf 141304291786976)) (node (lf 127005875364007) (lf 106115691421857) (lf 1153045214430625952) (lf 3342663))) (node (node (node (lf 11342585993) (lf 17046986878) (lf 11342585993) (lf 11342585993)) (lf 16040583343) (lf 1794243) (lf 13503521126143398363182)) (node (node (lf 5838659603) (lf 16108052592) (lf 5838659603) (lf 5838659603)) (lf 32988905898004) (lf 1728595) (lf 974951)) (node (lf 811043) (lf 4094074925) (lf 15101305037) (lf 3293449)) (node (lf 92919941079177) (lf 7121298999747529801888) (lf 128108474179749) (lf 3178861))))) (node (node (node (node (node (lf 286727) (lf 3244399) (lf 286727) (lf 286727)) (lf 101716705222821) (lf 9445602263833815416992) (lf 9003056068993060733092)) (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941189333009) (lf 6241787981) (lf 132507192058031)) (node (lf 5838659591) (lf 9002857885867424759956) (lf 1794259) (lf 8523800631)) (node (lf 1351717) (lf 106115557187741) (lf 1826911) (lf 3260687))) (node (node (node (lf 1409392645) (lf 123154966773776) (lf 1409392645) (lf 1409392645)) (lf 1417379) (lf 13758931077) (lf 1044962122311188646)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 1695823) (lf 62129789829168)) (node (lf 180232) (lf 855785096552530086) (lf 134155184144532) (lf 8255152189)) (node (lf 125905424130181) (lf 69823350956079) (lf 8523604047) (lf 3195179))) (node (node (node (lf 1543577607) (lf 126454307012636) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 127008023044231) (lf 1925347)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 16040714439) (lf 9445818464106941382832)) (node (lf 88521223397525) (lf 4094124059) (lf 1794139) (lf 140204578824383)) (node (lf 56628540137479) (lf 140200551833775) (lf 6510313552) (lf 3244351))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 647245) (lf 1080994218401956012)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 132506252353743) (lf 2056419)) (node (lf 51681207435278) (lf 4362575931) (lf 6510321755) (lf 3187075)) (node (lf 8486322024707295297670) (lf 106115691323553) (lf 8634112179769926238370) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 128105521225897) (lf 1859779) (lf 61029808365607)) (node (node (lf 95118293082253) (lf 15771959336) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 7315628109) (lf 140203773452495)) (node (lf 5838659591) (lf 1499191) (lf 14698569875) (lf 2056315)) (node (lf 55528894308389) (lf 106115557073053) (lf 53332690001999) (lf 3293467))) (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 56630687883271) (lf 15638257893)) (node (node (lf 360297316978098184) (lf 123157516910646) (lf 360297316978098184) (lf 360297316978098184)) (lf 132503030849705) (lf 5436465167) (lf 132507192107217)) (node (lf 6107144219) (lf 855784546461073558) (lf 531476438915366982) (lf 8188035132)) (node (lf 6641602578041397330052) (lf 8523341883) (lf 140202833862871) (lf 3326251))) (node (node (node (lf 4764852231) (lf 11274616867) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 13356277897) (lf 62129722662989)) (node (node (lf 12013723795) (lf 15302418532) (lf 12013723795) (lf 12013723795)) (lf 8855234388183685070992) (lf 8781650092566125265038) (lf 974899)) (node (lf 121508719763613) (lf 12819341499) (lf 8255168603) (lf 1153061709118423230)) (node (lf 100617059377319) (lf 1581121) (lf 123709890896033) (lf 3227973))) (node (node (node (lf 2751537157) (lf 15435874339) (lf 2751537157) (lf 2751537157)) (lf 7449600047) (lf 1695949) (lf 62129856897103)) (node (node (lf 10537312389) (lf 126459138850916) (lf 10537312389) (lf 10537312389)) (lf 6863008549520194945170) (lf 132506252353741) (lf 1859763)) (node (lf 123708011454609) (lf 35738221977645) (lf 53332555702301) (lf 3260675)) (node (lf 26940786663433) (lf 141300197728441) (lf 59380406698052) (lf 3293521)))) (node (node (node (node (lf 1597575) (lf 9663963152) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 178127595151364) (lf 531485236082262054)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605713) (lf 15906513101) (lf 8855513644349823500462)) (node (lf 118209782145159) (lf 531458844581576742) (lf 16443482309) (lf 8523833435)) (node (lf 88253503491431971867082756) (lf 1564735) (lf 6510338127) (lf 3227941))) (node (node (node (lf 10000375941) (lf 92369446043676) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430754) (lf 15503843527) (lf 15638257833)) (node (node (lf 7674638247921714299016) (lf 131953610063926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 7449862223) (lf 132507057660081)) (node (lf 119859250954395) (lf 106115288703145) (lf 531476438915268630) (lf 69827243532351)) (node (lf 8412526040113556504708) (lf 8523341871) (lf 1008928926708973774) (lf 3260721))) (node (node (node (lf 10134560903) (lf 12214255651) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 15638077637) (lf 7315693613)) (node (node (lf 1946329107) (lf 17047249022) (lf 1946329107) (lf 1946329107)) (lf 3959857203) (lf 62128917192781) (lf 811091)) (node (lf 8117414155484147122316) (lf 12819325083) (lf 14832853203) (lf 141304358904001)) (node (lf 127005875314855) (lf 4362584112) (lf 1153045214564941984) (lf 3211591))) (node (node (node (lf 11342520455) (lf 16107044899) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 1695939) (lf 62129856700463)) (node (node (lf 1237015) (lf 15772467302) (lf 1237015) (lf 1237015)) (lf 32988906012708) (lf 16174948497) (lf 16443547829)) (node (lf 303139) (lf 4362575917) (lf 15101305051) (lf 3350935)) (node (lf 26391030841352) (lf 141300197695665) (lf 59380406452260) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (lf 385059) (lf 1876165) (lf 131407143526599)) (node (node (lf 113811198713999) (lf 125356405981236) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 15906611405) (lf 62129856946257)) (node (lf 1476558856) (lf 105015777091735) (lf 120960373522580) (lf 16846119099)) (node (lf 95119098552453) (lf 35738356211759) (lf 8523604059) (lf 3227943))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 3288702989) (lf 15503777927) (lf 16175145129)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 14966989007) (lf 9445818464107210014928)) (node (lf 51129237020685) (lf 105565532881064) (lf 122060220809366) (lf 572024230804963390)) (node (lf 30239321546759) (lf 106115691372719) (lf 53332690051153) (lf 3309875))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 1044949476048404616) (lf 132507057823917)) (node (node (lf 3557007381) (lf 15772336214) (lf 3557007381) (lf 3557007381)) (lf 3959840787) (lf 12396644407632502292496) (lf 2056437)) (node (lf 34086605471758) (lf 9224227824150620029082) (lf 14967070875) (lf 141304291786944)) (node (lf 127005875298439) (lf 141300197744829) (lf 1859683) (lf 3162443))) (node (node (node (lf 756683911430455428) (lf 98967321215016) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452239) (lf 1925339) (lf 13503584177088541343790)) (node (node (lf 188423) (lf 17047576702) (lf 188423) (lf 188423)) (lf 99517816152213) (lf 6107619411) (lf 974935)) (node (lf 1351843) (lf 4094074909) (lf 15101304989) (lf 3195149)) (node (lf 128104447402149) (lf 9445602264933595545776) (lf 130307497435301) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba481c3a107a5 0xc32482c42d0b1e 0xca2181c3030dca 0x68c181430d85c6) (w 0x1c4439f490781da 0x242e38383b51213 0x2436129825502a1 0x243e1de83c3046d)) (q (w 0x244636686d30e7d 0x1772489c63708bd 0x1b3429849158eb2 0x14de2c985318a6e) (w 0xc6a48bc5b50a79 0x242a48cc6190db2 0x15b42e1491b8b32 0x127424c8156923b))) (q (q (w 0x1814370860a893b 0x182e37786248c0b 0x1cf248fc1090245 0x1ba43a549218cda) (w 0x5641a981389247 0x1b5418c415382a6 0x1b3c36d853286a7 0x149c371851e924b)) (q (w 0x149e16a83188a3f 0x1c4439749278222 0x1c3408885349253 0x16b421a85429257) (w 0x24be2108522925b 0x1ba436f893181e6 0x24d606f82f89267 0x185229bc1030a6d)))) (q (q (q (w 0x204c3f049378bc2 0x24ee0eb86269273 0x10ec313493d8876 0x250621d8540927f) (w 0xbea4a1c7110e75 0x1b4c39d494585aa 0x14724a4c52f128f 0x1c4439e494b8832)) (q (w 0x6944788236929b 0x150a4a7c17f033a 0x1dc43c34951887a 0x1e1e2d789508ee3) (w 0x8da4a8c6fb0e79 0xadc11b4953833a 0x8c010894492ab 0x256620c851e92af))) (q (q (w 0xc5a4adc39707ad 0x1fe43f3495d8372 0x257e111846d0f5a 0xc1a4b0c1d50655) (w 0x2596075896385ce 0x12e625a84b91291 0x1eba4a4c43d0039 0x1923d7c2230eee)) (q (w 0x1b642f9406583aa 0x160c074851e92cf 0xbac00e49698832 0x25b60eb862892d7) (w 0x8da4b7c1cf0659 0x102c4a44971878a 0x25ce2f085f29293 0x25d60bf8181042d))))) (q (q (q (q (w 0xcaa4bbc7170e7d 0x1eb411149798de2 0x25ee33687428f5b 0x8624bec55b0bad) (w 0x1a6a4bfc63703b2 0x126c35f4981898e 0x10fc4b5832a9307 0x4cc2b1496b83ae)) (q (w 0x19b430a49858a1e 0x67410d49878bc2 0x24442994989856e 0x60c19588589223) (w 0xb1410c498b8302 0xdfc397498d8c7e 0x26460c782fc931f 0x1bca4c9c64d0e65))) (q (q (w 0x160c4ac49958ab2 0x13440338464932f 0x266e2b2872e9333 0x181a4cec2a307b1) (w 0xdfc17b499f883e 0x11b449c88049343 0x7ca4d1c67d1273 0xea41eb49a5830e)) (q (w 0x26a6407876a934f 0x199a4d5c0090f52 0x26b6300860704ae 0x199c12882570435) (w 0x26c62b28524935f 0x11b400489a90fc5 0x26ce325872c9353 0xc224a9c9530611)))) (q (q (q (w 0xb5417b49b58352 0x26e640787e2936f 0x14ba4ddc6d10be1 0xc5a4dec7050b22) (w 0x63c2f949bf85aa 0x270e2cc85c49383 0x34a3bac7770ee9 0xba4379477785ce)) (q (w 0x258e0738962938b 0x8da4e3c18f03e5 0x1c4439549c985d2 0x27361dd84009397) (w 0x273e458864d116d 0x1b0425e86610901 0x1afa4e8c40b0d8e 0x249a4e9c6c704a2))) (q (q (w 0xa7c1eb49278e1a 0x1afc4e9866893ab 0x276638e823693af 0x1cb24edc37307b1) (w 0x40c09349dd8ca6 0x278607b812693bf 0x2e24f1c4dd0b89 0x13442e349e5814a)) (q (w 0x27a6325872a93cf 0x1dae3b6876b0011 0x1db613b827107fd 0x1b0436384970cd1) (w 0x27b6038812693d7 0x48a4f7c3730e5d 0x123439549f181ee 0x27d614183d693e7)))))) (q (q (q (q (q (w 0x8da4fbc2e30609 0x26ac11149f983a6 0xdcc36a82f89357 0xbb437949ef93de) (w 0x1ea411142ed8e3a 0x27ee1cb87528f53 0x11b24fec6d10bdd 0xe1411b47e38fc6)) (q (w 0xe441c4823693ff 0x1bac1aa89528713 0x19c09449538c92 0x280e12983069403) (w 0x281638381010639 0x22503c6d50e7d 0x28123b2c7670eca 0x3443794767876a))) (q (q (w 0xa0c1b083fc940b 0x282e1e0874c9413 0x2762506c0f70a61 0x161c2e149d98c92) (w 0x28460388824941f 0xd7a509c105024d 0x3540914a1585d2 0xc5250cc0f7142f)) (q (w 0x49a18ac31d0d9e 0x1b6c18d431d80ce 0x10a43034a1b8a6a 0x287e326872a943b) (w 0x27ea510c0e10251 0x1b543974a238e1e 0x147a513c2f9144b 0x3542924a298852)))) (q (q (q (w 0x16444494a2b85f2 0xbac3794a2d910e 0x141429f4a2f8a12 0xd741ad86f29463) (w 0x194c1be872c86b7 0x28ce14e83d886bb 0xc1c51ac38b13fd 0x94c1c94a3783ba)) (q (w 0x28ee33a873a9473 0x28f6303849b0c05 0x148a51fc4110a3d 0xde41ec4a418a0a) (w 0x16941d4873e9487 0x291e36c85f0948b 0x125c3604a4985f6 0x26d44ff4a4b8d8e))) (q (q (w 0x5408d49b5860e 0x1b5c30a49ff8032 0xac451a4a4d8a6a 0x243a527c4050802) (w 0x29462008407057a 0x257a529c66d0e75 0x1902096c12d025e 0x295622e846109e6)) (q (w 0x295e15f86ad04b9 0x2966006800b0235 0xb3a52dc691046d 0x10142008275049a) (w 0x29762d6853c84eb 0x24c09c838f02ad 0x16a429e40938452 0x14342a04a5f8a16))))) (q (q (q (q (w 0x1d3a531c11514c3 0x8da532c3c10b5e 0x185a533c387071e 0x18c1954a698bc2) (w 0x61c1814a6b80c2 0x29be263869894db 0x29c633c867b12bd 0x1862539c38d07f9)) (q (w 0x17943124a758dae 0xca413b81e494ef 0x29a253cc6f112f2 0x19b430b4a7b8cda) (w 0x29fe2d2890a94fb 0x299a540c2b30809 0x2a0e2028407077e 0xacc11b8a671399))) (q (q (w 0x18524e6ca83057e 0x13ac2ee4a858da2 0xe0432b8730950f 0x139c2d685da9513) (w 0x16a42bc85d69517 0x2a3e326872c951b 0x2a46335842b0c55 0xcaa549c64d0bed)) (q (w 0x147a30ec5410c3a 0xd3c51c4a958aca 0x101251cc309060e 0xaf42034a9784e2) (w 0x293c1e1890f146a 0xafc11b4a9982de 0x100420383bb077e 0x2a760ee83269537)))) (q (q (q (w 0x185254fc4fd0a69 0x29d429a4aa18cd6 0x2a8e1dd823694eb 0x1694552c6fb1211) (w 0x2aa61e08326954f 0x2aae01880330605 0x118a532c75914c9 0x17c0f04aad80fe)) (q (w 0x25ea557c277064a 0x354181497b8df6 0x2ace02d86269563 0x250a55ac5871549) (w 0x13cc3634ab78cda 0x1dd40044ab98c72 0x2aee1598a348eeb 0x2a5e1df8a97064d))) (q (q (w 0x2a9a55ec6df1415 0xefc51a4abf872e 0xf2a560c407080a 0x1a0c0f243cb869e) (w 0x2b0e3a683270d16 0xc224b8c3c712e1 0xc9a562c6f7035a 0x9dc1954ac784f6)) (q (w 0xf2c564c2e3061a 0x10fc23143cb861a 0x161c1cb8aa49597 0x280e5018308959b) (w 0xcb2567c5af0a7d 0x1a9a568c1b9072e 0xd845364ad38cda 0x2b56138832c94db))))))) (q (q (q (q (q (q (w 0x56256bc9710619 0x178430c4ad98072 0x1c143888a4495b7 0xb8c1e58306948b) (w 0x2b761e0830c8797 0x6ca56fc9d90e99 0x2b861848523083e 0x2b8e279863308c5)) (q (w 0x1802572c05f064d 0xe52573c65d0836 0x1d32574c225045e 0x17943114aeb8dd6) (w 0xefc56a840495db 0x2b8e21f8ae295ab 0x20ea577c42b08b9 0x1a2c4ec4af186f2))) (q (q (w 0x1d3a579c7510e9e 0x1b543878319072e 0x11b44dc87ce95eb 0x2b0455d8a9a9373) (w 0xe2c15f84069577 0xe412a81b29583 0x2abe0c08aae95ef 0x78a57bc17f15ed)) (q (w 0x60c17741e38302 0x1c86324872085df 0x1a5234dc6450d35 0x102c22446958c8a) (w 0x1a5e32286968893 0x7822f3c40f0bcd 0x6040f341e18302 0x7960c081e483cf)))) (q (q (q (w 0x199a34cc6450d31 0x190c33246678c86 0x19a632186688ccb 0x6ba0d9c17f0365) (w 0x5fc0da41af82fe 0x6de0bf81b6836b 0x26020d8c17f0361 0xcc456e49818c8a)) (q (w 0x29be3228a6e95bb 0x7320e4c1790391 0x5e40e541cd82f2 0xb860bd82e08397) (w 0x6620cbc177032d 0x5dc0cd419982ee 0x25fe03b897e8337 0x267a4c4c3371311))) (q (q (w 0x1bd450e499f8dea 0x24163848904943b 0x254a4e8c22b13a1 0x190c4d749538dbe) (w 0x2a663ac8a98935f 0x12e24b5c40b12d5 0x15c42e144b98b42 0x26d600789b495f3)) (q (w 0x2bd2049c4730125 0x1dcc0044af58d96 0x1da63b480088ee7 0x88a004c76f0011) (w 0x1e9c111476f8f4a 0x88e3d582228f4b 0xb823d3c7bb05c1 0x1efc17047ab8f7a))))) (q (q (q (q (w 0x1eee3ef846c85c3 0x11b23dec7e108d9 0x1f9c23647bf8fca 0x11b63f4846c8fbf) (w 0x178a281c7f30a05 0x20443c145e38ff6 0x1f5640887d48f07 0x1dba3f0c8111005)) (q (w 0x20443dd476f9022 0x1dfe409877e8f77 0x1f0a3cac8130f29 0x204c3b447c39026) (w 0x1e9640987a48ed3 0x1dea3dec8130f79 0x203c3cb477b901e 0x1e7e407879e8f2f))) (q (q (w 0x1f623e7c80f0f9d 0x203c3d347d9901e 0x178e40785e28f4f 0x1eda3c0c8090f01) (w 0x202400447b79012 0x88e40482228013 0x1df23dfc8090f7d 0x1fe43c7477d8ff2)) (q (w 0x1f463fc87d08f1f 0x1fba3edc7f90fb5 0x1fe43b947e58ff2 0x1f7e3fc87de8ee7) (w 0x1e423cdc7cb0f35 0x1f2c3d147918f96 0x1f163e587c48f47 0x723e5c8d30039)))) (q (q (q (w 0x103400e447788ee 0x1026204801c881b 0x723f3c85f0039 0x103c00e440b8816) (w 0x11c6238801c881f 0x7223ec47d0039 0x233c00e47e9910a 0x1fce45d801c8fdf)) (q (w 0x723fcc8d70039 0x232c00e47fb91aa 0x2026455801c9007 0x72407c8d10039) (w 0x226400e4811919a 0x208e411801c9027 0x120200ec83f0039 0x2184240401b8036))) (q (q (w 0x460088480907f 0x20fa00bc0170901 0x21d43e5448190ea 0x179e0c285e68f97) (w 0x103a3f3c1750fcd 0x5f42f1440f830a 0x1fa642887e88bc7 0x1fca3f7c86d0fdd)) (q (w 0x21f43fc47f390ba 0x1fee43c87fa8ff3 0x2022401c8651005 0x21c4407480990b2) (w 0x20464348810901f 0x208a409c8551025 0x20d400e48199032 0x208e3818a7a803b)))))) (q (q (q (q (q (w 0x24a25cc7050971 0x1b6417d4093801a 0x217e0c78a48907f 0xbda430c18f0bed) (w 0x26aa442c18f12ce 0x63444cc2d905ae 0x1192455c2fd05f2 0x22ee2798639083e)) (q (w 0x18e4279842308c9 0x233608883189197 0x16c400b48cf8742 0x92c0db48d18b56) (w 0x76431b897f042e 0x280c1c9830691a7 0xbe246ac6eb0e3a 0x25c419448d785aa))) (q (q (w 0x29261d483d292cf 0x29ee279863f08c5 0x257a57dc3711491 0x17c42f98241091a) (w 0x18d434186c095fb 0x168c2ce87de95ff 0x229433688a09603 0x2c1615183d69607)) (q (w 0x2352583c1a30611 0xde441c48d58dbe 0x7542064b0986e6 0x139c2e94b0b92f2) (w 0x10442f74b0d8b62 0x2c461bc8902961f 0x1892589c3711205 0x1c40fc4b1583ae)))) (q (q (q (w 0x63c17b4b178542 0xac415e8aa29633 0x1492551c4070802 0x1b5458c4b1b8822) (w 0xb4c18c4b1d951e 0x2c8607b8540963f 0xc12591c36107b1 0x1f3420a4b258076)) (q (w 0x2ca63dd8191164f 0x2cae2f886d10e55 0x26aa596c4d70b8d 0x1a9a597c1bd0386) (w 0x2c7a598c64b0cd6 0x6e40f94b1f8202 0x19c05d4b33830e 0x2cde07d876a966b))) (q (q (w 0xc6259cc5990b85 0x4040914b3b8202 0x2cfe21d862a967b 0x11b24bbc58b12ed) (w 0x154a5a0c4d309ae 0x7bc18a4b438e2e 0x4a25a3c125168b 0x7045344b4981ba)) (q (w 0x2d362c685c29697 0x2d3e093831303ed 0x7ac2f885df167d 0xb6c4d54b518372) (w 0x19ac3508b5096a7 0x2cd659a812696a3 0xf625aac29f134d 0x5dc0f94b57853e))))) (q (q (q (q (w 0x4143ba4b5982f2 0x2d76339846c96b7 0x3ec5afc2dd0631 0x2d8e07c812296c3) (w 0xcaa5b2c4b708d9 0x7cc0dc8b6793e2 0x27dc183818701aa 0x27da5b4c2e30662)) (q (w 0x1b6c18c4b6b8662 0x2dbe004878a96db 0x2d8401480e5020a 0x2d3c094812703f2) (w 0x2dc612581b2969f 0x10525b9c101024d 0x2dd62f785f10322 0xf5a0a1c0d70285))) (q (q (w 0x35c0914b778742 0x70430c4b7981f6 0x2df6078852096f7 0x148248bc435122d) (w 0x35c3b94b7f81e6 0x5c00d87f29703 0x6fc18d4b838022 0x4400b87f8970b)) (q (w 0x1e405d4b8791fe 0xcc41944b898116 0x2e361d7873e9717 0x49a5c7c7190b32) (w 0x23d25c8c06b01fe 0x17c44354b938be2 0x2cda5cac17702fa 0x3544d84b37820a)))) (q (q (q (w 0x2e5e21d88469363 0x49a590cb21024d 0x166439d4b45968a 0x2e6e08b87f89733) (w 0x2de409380dd16b5 0x19342f74b5b8252 0x2e7e3888a8e973b 0x1dbc5d0c7c10705)) (q (w 0x1ebc5a04ba38692 0x1cac2e387130692 0xf043ae4ba58e66 0x17125d3c40707fa) (w 0xf043a94ba98b2e 0x1aa425b85c49757 0x2dd25d6cb4108da 0x2ebe36887131372))) (q (q (w 0x24da5d8c5e10399 0x2e8c3954bb38dfa 0x4045a34ba38e66 0x141437c852101aa) (w 0x17844e18680968f 0x1ef43e6880516ea 0x171435284b70f76 0x2df25dac64d0512)) (q (w 0x14f25dbc5050df2 0xf0437983ff0e8a 0x21345cb82e30662 0x177c2f08bb71076) (w 0xd0c5ba8361154a 0x2ebc3d787cd151e 0x141437c8b410f76 0x193414a82890506)))))))) (q (q (q (q (q (q (q (w 0x1d163268b9509a6 0x141437c8b7d1079 0x2ed42df87449773 0x15c45dc85670ada) (w 0x19345ca8ba50aca 0x1d1614f8289052a 0xc5c5db8b51108d 0x2dd416d83430bc2)) (q (w 0x2ebc3e687ad151e 0x1a9425b87bb0fbe 0x15c42b3856d0b8a 0x19345ca8ba50aca) (w 0x2d463808289052a 0x1ebc5478343168d 0xa541448b41175e 0x1d145a884d30c9a))) (q (q (w 0x2e942b2856d0ace 0xa54144864d172a 0x2e9435185c68e8b 0x14840788844968f) (w 0x2d1c5a8c5650ae2 0xa2414a874510d6 0x10523a2c5050df2 0x7e42fb8bb580de)) (q (w 0x1ebc1a18aa49777 0xf5c1c14bbd8d02 0x62c5de822104de 0x20145ba85e11776) (w 0x1eec3de87c50f9a 0x159c2b885bf175a 0x135c5d78a8f0e56 0x193435586a709a6)))) (q (q (q (w 0xeac5b047c596b2 0x1bc03587af0eea 0x16343808b4f175a 0xbc41c68b691162) (w 0x135c2e186f916b2 0x2eb25a7c8450b8e 0xd9c5bac7af0b1a 0x2d645a788c107b2)) (q (w 0x2d3e2e384d70b86 0x4040dd83b10629 0xe2437c8b691162 0x2da643688f104be) (w 0x23045d6c3a507ad 0x2d3e4228b4f16d2 0xdb45b4c7150e5d 0x170c5ac8b74975f))) (q (q (w 0x2ebc2e3865309ae 0x66c3b9879896eb 0x7cc0fb806f00d6 0x2ef65ac8b790376) (w 0x1904033842108c9 0x45c21d81270fde 0x14fc29e80f7022a 0x2dd45a74bbf8a0a)) (q (w 0xbc43e28b59174a 0x23d4487875296eb 0xddc38787111182 0x1a9c399872b0cd6) (w 0x23c443682390ca6 0x2d3c5de8b74974b 0x13445df88b1174a 0x7a42e185c70b0e))))) (q (q (q (q (w 0xbc43a287c50d3a 0x14143a287c516a2 0x14823a2c2f10df2 0x2bdc1858b4f8de2) (w 0x3c41c6816902b2 0x15942b888410df2 0xa5441288bd168e 0x7a4150829f0512)) (q (w 0x1d1446d87c510c6 0x354291474585e2 0x24c637c89308f8b 0x2d1e33881bd0c2d) (w 0x2d4613182670e79 0x2dd613182670e85 0x4a24d4c0ff1351 0x1ef43f54ba581aa))) (q (q (w 0xc2c171833c977b 0x1440fa4bbf8606 0x13825e0c06b024e 0x19f439d4bc3977a) (w 0xaa43b787b0978b 0x2f2601585f6978f 0x2f0a5e5c43b0a79 0x1dd43e94bcd8b1a)) (q (w 0x2f460158bcf882a 0x2f4e1718331060d 0xc6a5eac15d07a5 0x4a25ebc12703de) (w 0x4045eb4bd98056 0xd2c3d387a897b7 0x2f7e33e873c97bb 0xf041ff838b15e5)))) (q (q (q (w 0x18625f0c7570662 0x16344d44be38db2 0x98c130831497cb 0x5e40bb81f497cf) (w 0x2fae11e873297d3 0xd9c5b44bed8cae 0x21c0a1838297df 0x1fac3bf87c30ed2)) (q (w 0x21e037806b09c2 0x50e2e384ab1799 0x195424289fd0e55 0x50e2e381430eff) (w 0x1dfc255858d12bd 0x3923e1cbef0b8e 0x2ec42f94b6f96de 0x26a43d0819103ea))) (q (q (w 0x3fc5e88be90fbe 0x2fa405f858d0202 0x1c41438129024e 0x171c255877f0286) (w 0x18620a1c5c30e8a 0x984534405380a6 0x17842f84bb184ce 0x12c425b861497e3)) (q (w 0x2fd63e9841497e7 0x14a5ecc06f17b1 0xac2f9405380a2 0x121420a4bf78322) (w 0x2fee1cb831697f3 0x17ba5fec6830d8d 0x4c40b24bff8bc2 0x2f260c88bc89803)))))) (q (q (q (q (q (w 0xee40b384af0139 0x1e143da82a9043a 0x8741dc47858f8e 0x1dc43d887c90552) (w 0x584257809d0f06 0x1e143b580c102c6 0x2e44093812300de 0x11ac23484e0813b)) (q (w 0xee61e083fe82c7 0x11a6245848f0bed 0x1ef41ce880517bd 0x17c45f886d112be) (w 0x2dba235c6fb08d2 0x1a0c3a8477181fe 0xb745e885f28f07 0x2f045eb81230db2))) (q (q (w 0x1f1e080878588d2 0x18cc3e4c43b0c45 0x17840294c038d06 0x14142924c058dfa) (w 0xf4c1a38164980f 0x2e443b587a90736 0x2e4627b845e868f 0xd1a56dc6fd15b5)) (q (w 0x13545e24c0981f2 0x22415480af0b7e 0x1e2c3f087810f6e 0x3940268c050f12) (w 0x49c09480bf16de 0x15b411d81f10322 0x1bec3888b510ae2 0x16541d78aa4809b)))) (q (q (q (w 0x7343ce87bd0f4a 0x2f242f982410bc2 0x4a405f8b6f17b2 0x1c445a881f5024e) (w 0x17da044cbc10df6 0x1f3415484150cae 0x12b439d45bf8f62 0x1cb23c0c5950b8a)) (q (w 0x1ede32b878b847a 0x2240e0831317bd 0xaa403881f5024e 0x1eec3de87b1100a) (w 0x15b4178804d0f02 0x1bec5a885710ace 0x1e22026c7110f6e 0x4a405f80e50f76))) (q (q (w 0x2260f88191024e 0x1ca4072c39d07a5 0x1e04044846b12be 0x159c2b682f1009a) (w 0x1edc37d8b510ae2 0x3c458d404d8e22 0x20cc2f986f90a0a 0x1b72044c17702fa)) (q (w 0x1cb2235c7230bd6 0xb8c5c545eb93fa 0x4a405f87708e47 0x15c404482f1024e) (w 0x1dc60c881f10aca 0x2dba3c4c1dd0711 0x12bc2e24b1b817e 0x1dd42368597068e))))) (q (q (q (q (w 0x2e2e01f8408868f 0x159c2b680f9068d 0x2f042b285710112 0x1e741cd87a4868f) (w 0x178439481cd07a6 0x2f640fa85f30bee 0x15c4044834700de 0xf4a1a3cbc10aca)) (q (w 0x5825e2c3670736 0x257c2cb85c5095e 0x2dbc0608bdf978a 0xd1c093812300de) (w 0x2242b3856d05e2 0xd1e5e085650ae2 0x7bc36c8399062d 0x1dcc09485f30f5a))) (q (q (w 0xa441428b1b179e 0x1ca41e94bcf81f6 0x2f640fa85f70626 0x1c043c28bcf00de) (w 0xa141488bc1068e 0x15c4044856d05e2 0xc4e0a187710aca 0x88413182651801)) (q (w 0x1e3423685bf0b2e 0x3e400487750eca 0x1e7c3da42218112 0x178412081cd0552) (w 0x7d42f985f704c2 0x886110806f17b2 0x1ef426a809b015d 0x17cc2f081cd0f3a)))) (q (q (q (w 0x2fc5b7802717b2 0x1c414381f50252 0x9e04482f10442 0x1eec2cb809d0b89) (w 0x49c038806f0b7e 0x98c132815e8137 0x2dbc060809b013b 0x9c093812300de)) (q (w 0x9e04482f11782 0x15942b880890f8d 0x195c4dd87b68137 0x9c380809a815f) (w 0x22402687710626 0x15942b685670ae2 0x2112013c7450286 0x9c2b8804d976e))) (q (q (w 0x77419740898aca 0x10f407587ee8137 0x14142a089310a42 0x48c06a85208287) (w 0x1ac50942218a0a 0x45449887ee84cb 0x28c4154c505022e 0xd1e01481f48627)) (q (w 0x1dca2dfc0f71461 0x2f5c09382dd00de 0x99443587ad0b7e 0x1dc416d8bda8ee3) (w 0xa1418988b10e02 0xc4e2e185870522 0x170c56e859911e9 0x1dc646088b10552))))))) (q (q (q (q (q (q (w 0x8fc11e815b0289 0x7bc5b78bc7062a 0xb6c16e806f00e2 0x2f9c5eb81270246) (w 0xbc413285c30202 0xc4c3b8870110d6 0x6c00b87ee828b 0x2240a2415b8022)) (q (w 0x2faa013c0270e8a 0x64460440898482 0x5742e284af1776 0x2d644af876f0f9a) (w 0xe941ec83d70686 0xe945ef414587ae 0x1bc0358b6f0182 0xbc40a281270246))) (q (q (w 0xf641bb83d716b2 0x15b42b385710e52 0x1bc0fc414587b2 0x14144a0423f8322) (w 0x1dc637e8a688627 0x2c6a0a2c0270289 0x7dc093812900a2 0x2edc41d405196b2)) (q (w 0x61c37c83088f6b 0x6e409181f301aa 0xb8c391832701ee 0x2edc42647b78662) (w 0x284e2cc8aa48f8f 0x1edc1cb83c10f8e 0x15942b88bb90f6a 0x18a20a2c145004e)))) (q (q (q (w 0x40411047b58d06 0x1f1e06a8b3c8f6f 0x51437c85650f6d 0x14140788524828b) (w 0x2e2e0bf8b8a8f6f 0x150a0aec15d0245 0x2e0a5dcc0f70b0e 0x16343f14b83918a)) (q (w 0x12ac1328b790ed6 0x243a5bcc5c70b86 0x24025e0c403011e 0x2f325e7c8310592) (w 0x170c255874500e2 0x2f360a285c70efe 0x49c09480bf17c9 0x170c255823f16b2))) (q (q (w 0x9c5e685c70efe 0x1c45e14145828a 0x2f5e080831a979b 0x2f6e29184990b09) (w 0x1be411080f70285 0x88600d840a8287 0x24c448b853d002e 0x2114282857b0b06)) (q (w 0x161c478886d1486 0x9c0a185650b86 0x23d25efc1451182 0x23041eb8bdf0752) (w 0x148a013c145004e 0xb24364853d089a 0x1c439588290c96 0x48c0938af501aa))))) (q (q (q (q (w 0x171c26887570202 0x141437c85c30b0e 0x22c41548adc97bf 0x50e0a1856517be) (w 0x134154c5711671 0x1f7c3ff865a809b 0x162c12384890fff 0x171c2e189290e56)) (q (w 0x1c443c0804d0aca 0x23cc0a188f50df6 0x50e406867c809b 0x9a5efc5651671) (w 0x9e3a28145009a 0x1492026c4d108c5 0x51637685df161e 0x1f3439683670edd))) (q (q (w 0x17dc2f884150da2 0xa44142806f03e2 0x2efc3c488ac961f 0x2f2458d8187020a) (w 0x2c3c093812903ea 0x192c0a286250372 0xbc431986830d86 0x218c43288df03d2)) (q (w 0xa0c42080f10df2 0x22f414e882509ee 0x2f440c885f28f13 0x4a402980bf1636) (w 0x26e2587c5e1024e 0x2b6c3b884150966 0x1bc0f881ef0be6 0x237437e85e1161e)))) (q (q (q (w 0x1e2643182f10f12 0x18cc587c6830c49 0x7cc46e81b91793 0x2efc0a2818717e2) (w 0x1e241ec83610e52 0x15b42b3884101e2 0x1be445e81e90ae2 0x1e2613783d6828b)) (q (w 0x170c14282910f85 0x9a44d28bbe97cb 0xddc42087c301e2 0xf641eb8a4306c2) (w 0x5142e187c397ca 0x22f443188e103d2 0xd9c07241458df2 0xa1414887ac81cb))) (q (q (w 0xddc1d3895e934b 0x3944d283d907ae 0x15b42b387810fbe 0x22f443186fb0e22) (w 0x2fae1d383d697cb 0x300634381dd0c49 0x5144718be51671 0x51601388db0e8a)) (q (w 0x170c43181e90f85 0x2d2a3e1c6f9117a 0x15943e14b4b8e02 0x51601388db028a) (w 0x40409381f10f09 0x2f040ac478590c6 0x1c441282c902d2 0x1c043c2823f00a2)))))) (q (q (q (q (q (w 0xe340788bd3115a 0x159437c85711082 0x1d5c43288df05e2 0x4045e6812680a3) (w 0x3c45e988ad0b1a 0x1dfc2e184ab071a 0x1be447080510b8e 0x1544043872e8f0b)) (q (w 0xf3c0388bcd0e26 0x58a043c77f0956 0x1dac3f887a9050e 0x26a4456826516b6) (w 0x3dc05f80dd15ba 0x2ebc04381270252 0x218c17887851082 0x171c3bf85c30956))) (q (q (w 0x236c470805117da 0x58e3c28840810f 0xf045f082bf15e5 0x2de40b145518eae) (w 0x8fc2e3877f10c6 0x170c2c38551115a 0x21c470886500a2 0x5c401405191b6)) (q (w 0x21e46f801b0022 0x3c45e9891b1159 0x15c442086f9071a 0x238c59c805111c6) (w 0x9c3a2814500a2 0x14605280b6804f 0x1a0c2a286ed0c45 0x1d4a0a2c6330876)))) (q (q (q (w 0x5143118aaf0dce 0x51621d86830f6a 0xb9c0758a0315c1 0x15020b1c9310df2) (w 0x11723a2c43d022e 0x14142a247858832 0x1d0c36587408f87 0x1d5c4878af28e83)) (q (w 0xacc4878ade8e87 0x2f4a4d4c757057e 0x2abe37c838d01e2 0x1caa0a2c6330289) (w 0x1a0c5254adf8caa 0x1d5c34189a90c66 0x2d6e2828bca95c3 0x118a5bcc39707fd))) (q (q (w 0x7925e0c6330876 0x5c5c54bcb822e 0x16542c587de979b 0x2f9639485c297c3) (w 0x2fb62ca858b0fc5 0x2e1e47f801b170d 0x2dea604c7070e79 0x27841954b7b8e16)) (q (w 0x302e2b285c293c3 0x8da26cc4d90b8d 0x23fa606c2bf0566 0xc12607c6490e96) (w 0x303a608c18302fe 0xe3441a4c0f8c8a 0x151437686269827 0x3c4079801c982b))))) (q (q (q (q (w 0x10d421e8220982f 0x6c00b87fa8443 0x3ac2054c1991fa 0x307628289309837) (w 0x1caa60fc41d08c9 0xddc1ec4c218e26 0x305e0758c169847 0x116a2f3c6470bcd)) (q (w 0x148a612c463006a 0x2c941834c2781d6 0x30a60e081f2964b 0x10f42268c270815) (w 0x1a5a615cc1d0a0a 0x15c22e4c2d84fa 0x30c62ac8720985f 0x30ce21e81170a85))) (q (q (w 0x275a61ac50d0819 0x1a2c3a64c378d12 0x30ee387872e9873 0x30f60788389060d) (w 0xffc1c58a0f0e85 0x31065f383d6987f 0x5ec18d4c438742 0x311e0808c4582f2)) (q (w 0x1712624cbb107ad 0x1542184bf397e6 0xe7c0e283169897 0x71c18d4c4d8e16) (w 0x1ea43b98b37189f 0x12a430a4c518f5a 0x2fce5f98c53895a 0x86262ac2d30db9)))) (q (q (q (w 0xf1c1934c578506 0xe946244c59839e 0x316e0e783269893 0x65a62ec5b30a79) (w 0x18cc3114c5f848a 0xe8418a4c618d06 0x1c2c6284c638202 0x1d4c335861698a3)) (q (w 0x1bf4397870f0da2 0x319e1b9872c98cb 0x170a634c0cd0271 0x1ff432d4c6b8b26) (w 0x31be20f81b298db 0xcb2638c3a307a5 0x138c2ed4c7381ee 0x2ade3818ab698eb))) (q (q (w 0x1a9a63bc4c50891 0x161c2974c798c9a 0x31f632685ea98f7 0x2aca63fc6831351) (w 0x19743644ab380b2 0x320e1b98c7c9903 0x18c13d862103c9 0x321626e86aa8c43)) (q (w 0x1002643c4dd0b8d 0xc1a644cac1121e 0x17f40d94c8b8dee 0x108463745fd807e) (w 0x323637f853298df 0x6ca647c4d108bd 0x1492648c3091406 0xe3c1fe4c938a0e))))))))) (q (q (q (q (q (q (q (q (w 0x325e2c985c4992b 0x242264cc5e50c05 0x9f45634c9b8e0a 0x32762828540958f) (w 0x1fa264fcc6f0a3d 0x1a5a650c0f301d6 0x17c0f24ca38992 0x329e339873a994b)) (q (w 0x294a25cc4b90975 0x141428e44bb8e06 0x32a620f851c94a7 0xcb4655c27103c9) (w 0x32be27986c8995b 0x170a658c1171939 0xf62659c5670b12 0x2542044c3770112))) (q (q (w 0x7145a949518e22 0x2d4e18a831916c2 0x138c2e983f90ba9 0x13cc2ed4cb58b5a) (w 0x5e40bd8316996f 0x19ac1cb894c862f 0x32e62f286f2929b 0xf628e803d0a41)) (q (w 0xc0c18382e71715 0x32f606f81229977 0x31aa65fc68b0ea1 0x13cc2e94cc18ae2) (w 0x3bc210851e9987 0x331e21b8622998b 0x1a0c3a54cc98d1e 0x33361b989029997)))) (q (q (q (w 0x333e2d684e30ba9 0x1d42668c1fb0c49 0x33563448cd38b62 0x18aa66bc257035d) (w 0x107c2914cd98d1e 0xcdc31f821299b7 0xe5c18c4cdd858a 0xdfc17c4cdf8202)) (q (w 0x17944cf4ce181be 0x339620f860499c7 0x1502673c4e90bb5 0x2cea674c53f098a) (w 0x12642914ceb85aa 0x2f6c2904ced8a42 0x33be055812697b7 0x33c638383b519d5))) (q (q (w 0x33ce29e80610a7d 0x17ba221c4430a85 0x17c2a04cf58e4a 0x1d2c616874e99ef) (w 0x33e620f8600985b 0x336a67dc109024d 0x1c041a94cdb8dea 0x33f60dc831486a7)) (q (w 0x148267fc4e508c9 0x17022b0c5610ab6 0x7643134d0189a2 0x2dda681c43f0bca) (w 0xde41e94d058546 0x25f62af897c9a0f 0x233a684c66d12a1 0x1c409448cf8e02))))) (q (q (q (q (w 0x343620f851e9a17 0x199a687c5090a41 0x142466d4d1184b6 0x34561d183d09a27) (w 0x345e2d5871b0ac5 0x346625f84c10ea1 0x277268dc5071a2d 0x142c67949dd86ee)) (q (w 0x347e1b982f69a3b 0x171a49ac2d51269 0x116a4ccc1291332 0x10d42728639083e) (w 0x2f042c38d009a43 0xe5c1e94d0196b6 0x294e20f8a529a47 0x1802692c50b0a7d))) (q (q (w 0x1b8c376860719ae 0x349e279846499af 0xf42694c1d7042d 0x9b433f4d2b872e) (w 0x34be0eb832a9a5b 0x34c61cb828307a1 0x34ce17186f70611 0x73269ac5af0e95)) (q (w 0x9540d74d378f3e 0x143c09980d29a73 0x34f619983069a77 0x34fe19981a51a65) (w 0x350631b807b042d 0x11726a1c37307a5 0x139c61b4d4580f2 0xc6a61bc75508de)))) (q (q (q (w 0x111c61a4d47924a 0xc1261ac5430a7e 0x25526a4c1a505ca 0xabc10c49558556) (w 0x16c22441d383a6 0x352e22d8465098e 0x3536247854908d9 0x353e1d683b312bd)) (q (w 0x185430c826d0391 0x354e2f2893a9aa3 0x355627184eb002d 0x355e38689250631) (w 0x4460c4d598212 0x160c2bd8c1991fa 0x226644c82f89ab7 0x3172529c6f514a5))) (q (q (w 0xdf43974c5d8a16 0x357e08185329abb 0x252a6a9c6311aa5 0x914399494b8afa) (w 0x9fc26686969ac3 0xdf46b082f684ff 0x35863758a96899b 0x44c18d80550a69)) (q (w 0x359625484329ac7 0x214c0bb817b1a3d 0x1be451b83269acf 0x21cc0ba833105c6) (w 0xc1c06387e6946f 0x28162f38a049ad3 0x2e5262dc3bf18b5 0x1b726b5c86b0c9a)))))) (q (q (q (q (q (w 0x29f44374d6d89fa 0x5e431c862f10ee 0x10c253ec6fb02fa 0x186433c87bb09fe) (w 0x18cc3ea886f0c2e 0x193420a88770f9a 0x21ac5ca85f30caa 0x5ec0bc8a7d0dba)) (q (w 0x5f40bb8007000a 0x2c1a53ec7110df6 0x2582583c6f901e6 0x25c41934d6f822e) (w 0x5d41848a0303fe 0x7fe19982e310e6 0x3ac3f381d516cd 0xb8c19981ff01aa))) (q (q (w 0x35c637c8a7d10f6 0xca442d83971a0d 0x20cc5b3805f15ba 0x2d9e17180d501e2) (w 0x280c56b897115c9 0xb8c439817516ce 0x30ec3794b678df2 0x6cc29285f90aca)) (q (w 0xc2450183610bfa 0x1f9c0758509060e 0x29f443d82e316ce 0x19fa2fccd710df2) (w 0x105421687cd0fc2 0x17cc32a8adb0ee2 0x18cc4358b9510de 0x2d6414f88770c72)))) (q (q (q (w 0x5f40bb800502f2 0x30ac53147e1843e 0x1d143f34b678df2 0x1f84431850516ce) (w 0x213c2fc833110b6 0x17e653e81751ae2 0xcc43f0c7e110b5 0x17e407981ff109e)) (q (w 0x2d9e53e887b0df2 0x2b1c32087570e99 0x2b140ff89b5146e 0x1be40798a0312e2) (w 0x1f84439817505c6 0x21ec0ff884f1266 0x218c5b386f914fa 0x7fe2fc80f3183a))) (q (q (w 0x9a2fcc757187d 0xa7c5ac47e18a52 0x26d60ea87e69267 0x2fe251bcb251ad1) (w 0x1c40fa49b99372 0x161c29f886296cf 0x2b7443d8aa5154e 0x20cc1cb8d0710b6)) (q (w 0xccc18680cb01ce 0x30ae58387e681cf 0xb8c19581d501ce 0x193459540e78666) (w 0x3544f880e6987f 0x1be4502811a81cf 0xca4193805f03ae 0xd844a983d3072e))))) (q (q (q (q (w 0x34fc19982e302ea 0x46a4a9c52901ce 0xc9c1af81d5019a 0x67456b8971046e) (w 0x254c18383030dbe 0xccc171887302ea 0x291443d852901ce 0xb8c522887b18b2)) (q (w 0x68c10949538666 0xc9c08a82730fce 0x35bc0ff81cf1592 0x30aa502c2e30666) (w 0xb8c1998d6f022a 0x20ca56bc95310c6 0x30ae1818d070712 0x39c43981750346))) (q (q (w 0x2b5c1868397140a 0x31664a988630666 0xd5c11b819d1855 0x31643f3850d01a6) (w 0x281456b830d072e 0x5d44a988631ade 0x39c19982e310e6 0xc9c06689b486af)) (q (w 0x8dc1dd835f061a 0xc0c36f81a3033a 0x21cc0ba8a35060e 0x216c073833305c6) (w 0xd5c42d8c5b06ae 0x1492073c2e30666 0x39c494856518de 0x117c2ff8af686af)))) (q (q (q (w 0x205c27b80b70d86 0xa74033842b10ee 0x2d640fa8619053e 0x213c0be817702f2) (w 0xd5e1b0835692a7 0xf1c43d85a51221 0x14ca488c6ff072e 0x1bfc3a989b58b0e)) (q (w 0x2b5e27b8464940b 0xa7c208881710ee 0x2d642f9806700e2 0x30ae0be8177024e) (w 0x193443b84f30d85 0x9c44378bf10c96 0x216c1df832703ba 0x2b1c0ff81771856))) (q (q (w 0x9c433886b01ee 0x45c08a87e7158a 0x213c1718ac910c6 0x77453b4c2b81ce) (w 0x2b1c4a9885a94ef 0x1bfc5ac828303fe 0xc24073884f1856 0x1a8443b495385c6)) (q (w 0x219c2b887330bf2 0xa0c43981751532 0x1c446b683568bf3 0xe3441985f910f6) (w 0xc1c184836112a6 0x2d64171822502f6 0x5dc0fa8071102e 0x39c427817d0c2e))))))) (q (q (q (q (q (q (w 0x9dc61586ff02f2 0xc9a1abc6f904f2 0xd5c43745f99222 0x3dc17185f903ba) (w 0x2b2450c8c2b1592 0x21ac32585f086af 0x1a1c27b8a770d86 0xa7c14e8877102e)) (q (w 0x5f40bb8b590506 0x216c073884f03fe 0x216a2fcc3570662 0x39c42783311266) (w 0x10c43ec88069223 0x186430b84b30cfe 0x5f400381790e6a 0x87e48886fd043e))) (q (q (w 0x10ac40b84f708c5 0x7d430c829d00ce 0x5f40bb817916b2 0x244443b885b0dfa) (w 0xd5c19885f910de 0xd5e0ff80e7109e 0x192c5f8841f10d5 0x205c27b86c308be)) (q (w 0x19c215866b10ee 0x185c141829f053a 0x5e45ac81f50c32 0x17e637f817d02ee) (w 0x2f4a488c59310cd 0x28d407b86f9142e 0x24ce0ba835710e6 0x21ea4a3c9470a65)))) (q (q (q (w 0x13dc3618683148a 0xa7c2fc887710de 0xa0c0ff893310b6 0x7d4038881716b2) (w 0x39c427817702f2 0x107c2f9886a8bf3 0x5f40bb84650822 0xa7c43b84f712a7)) (q (w 0x2d640ff8a9990b6 0x7d4038881700ce 0x39c427817702f2 0x254e27a89529593) (w 0xcc439f83970619 0x1c44615cadd10f6 0x21ec4a988670b22 0x7fc2fc8ac915ba))) (q (q (w 0x7d4038881700ce 0x39c427817702f2 0x323c2e245f98dfe 0x26f45b5842b0bfe) (w 0x30ac3698b950df2 0x21ec4a988670b22 0x5d451a893315ba 0x19c1ab81ff10e6)) (q (w 0x5e40fa8071102e 0x1bfc073884f02ee 0x7fc54c85f90c96 0x1c440b806716b2) (w 0x213c0bb817903ea 0x179460145f981ce 0xc345e583268bff 0x25c42ff886f043e))))) (q (q (q (q (w 0x5d4388865f10f6 0x39c1ab82e310e6 0x192c5ca85f910c6 0x1c8c08b87e6843f) (w 0x8dc37983bb0a1a 0x2dac59282570bf6 0xa7c42d8331146a 0x2e5437b821f10ee)) (q (w 0xb8c43981750e1e 0x39c4278b5906ae 0x87e32585f910c6 0xeec3918117146d) (w 0x2dac12b85fb846e 0x21cc51a833105c6 0x2e522ffc17506ae 0x2edc41949338dee))) (q (q (w 0x1cac396856506f2 0x87c49985ff10b6 0x87e2fc88630c96 0x17fe43786fd0c2d) (w 0x13dc361866b1782 0x5e442d829f10ee 0x17ea499c28302fa 0xcc451a8b6b0356)) (q (w 0x21cc0ba86f71266 0x39c42781ff05c6 0x13d4232435786ae 0x17cc43384110bf7) (w 0x87c1ab886b004e 0x1c440b85f910c6 0x5e45ac81f500ce 0x213c0ff817d02ee)))) (q (q (q (w 0x2b6c43740e781ce 0x118c0bc842b0876 0x87e378830883ff 0x4400b801b0fcd) (w 0x215c3808c4686af 0x42462240e781ce 0x24ce2828cda8bf3 0xc5a4a9c5e50f91)) (q (w 0x1efc2814a37876a 0x19ac2c387508a07 0x58e28481629533 0xcdc37b83851a91) (w 0x28d44878a809593 0x1052540cc891582 0x142f985f10caa 0x359a002c17d02ee))) (q (q (w 0x13f466d4ac181ce 0x160c2bd83569797 0x1eec253851f10e6 0x195400284110f9a) (w 0x2f2c4358b950be6 0x3540be86dd09fe 0x5ec17d80df1066 0xd5e073885302ee)) (q (w 0x2f2e37a841f0a49 0x189a615c56518d5 0x2442622c1d9087e 0x14cc2c3874f0eb2) (w 0x17e442b81030782 0x1c4443d86d30e1e 0xd5e1ab8ac110b6 0x18022fcc19f0435)))))) (q (q (q (q (q (w 0xba41934911892e 0x5dc0bd82fa988f 0xffa62cc0e710a6 0x35451f4c8986c2) (w 0x100c1b082f69a93 0x35a627985dc9acf 0x1e0425486d31379 0x35b626885c4937b)) (q (w 0x2a444a34d718b0e 0xc9c07b86ef0a62 0xd5a548c591065a 0x179449e43578dfe) (w 0x35ce380831a927b 0x1b0436484c10d35 0x35de27c85da9aeb 0x35e60b6857f1ad1))) (q (q (w 0xdfc4198ac110b6 0x214c0bd817705ee 0xc5c42b4d7b81ce 0x100c2038397066a) (w 0x35f6560885b058a 0x218c66d81ff10d5 0x205c53e84f706ae 0x13f45f4806700e2)) (q (w 0x1c4437d817d0dba 0xcd45bc41ff82f6 0x1d9c2cc88571212 0x5e40ff884f058a) (w 0xbdc1b08ac110b6 0x214c6bd886702ee 0x35437d817b01ce 0x2d6442741ff98b2)))) (q (q (q (w 0xd842018d7d0506 0x1c0418b82f7072e 0x39c429817702f6 0x359a18bcac110b6) (w 0x5d40bd871d181a 0x39c429817710e6 0x216c18b88570782 0x29f60ff887b1582)) (q (w 0x1d3433586830bfd 0x215c1e08a7d0bff 0x216c0be8179062e 0xc5e0ff887b1582) (w 0x21ec0be81790bfd 0x1c045eb45ff83fe 0x5ec0bc83c110ae 0xcd45b3884e94fb))) (q (q (w 0x215c17b836107fe 0x5dc0bd817917ae 0x21ba5acc0e710a6 0xd5c43186fd1806) (w 0x20cc0b4881716b2 0x1b9c38e8c0d1342 0x21ec18b8a7d0bfe 0x21cc0ba817b03fe)) (q (w 0x216c073885302ee 0x192c35f41759582 0x21dc66d8d6a83ff 0x218c2828175062f) (w 0x5ec17d80d506ae 0x5d6073885302ee 0x28da2ffcac110b5 0x1f543e648738df6))))) (q (q (q (q (w 0x2b6c00284b30862 0xd5c003817914d2 0x263403d87e6800b 0x21bc18981d7022a) (w 0x336c3a2886b000a 0xd5c4318505066a 0x1e37d8c5901aa 0x1d746b5857f1795)) (q (w 0x141439a800710ee 0x37c419835710c6 0x214c0ba8c5901aa 0x21cc42b400781ce) (w 0x218a003c5ff000e 0xc5a439c3570a0a 0x354560885b0eae 0x1c43d817518b2))) (q (q (w 0x1d642ff400790e6 0x13d45c4417582ea 0x205c41987e702d6 0x1c406f8117022a) (w 0x218c07b831b10ae 0x5ec17d8be906ae 0x214c0bc81f30506 0x5dc003884f01ce)) (q (w 0x186421d886e862f 0x5f40bc85410856 0x141418b835710c6 0x21ea0bcc35710c6) (w 0x5d60bc86fb02ea 0x2d6c5ca858717c9 0xd5c431850519b6 0x1bf4437817510ce)))) (q (q (q (w 0x5ec17d80d505ee 0x5e6073885302ee 0x1ca44378d0110ed 0x21ac5ca80050c9a) (w 0x19c06a850519b6 0x5ec5f482f705f6 0x213c1ab886302ee 0x219c0738853000e)) (q (w 0x3442002c17902ea 0x1d5458640078946 0x5d637c87b681cf 0x2dfa0bbc6f51951) (w 0x18d40e941798df2 0x5f6318893c82f7 0x30da0b1c01902c5 0xcc455d41d388f6))) (q (q (w 0xd5e00588d2862f 0x30f22ffc48715bd 0x1d5c54047b78df2 0x205e3848a4c8fcf) (w 0x2ba419c70d1ac5 0x1c346a340af8476 0x214e3828946909f 0x261a42bc6ff1521)) (q (w 0x1dc1ab485b8e06 0x218e23a8ae086af 0x29823bfc4870efd 0x262c5854867818e) (w 0x2702435ca630a82 0x3745c0486f8bc2 0x6c5e64873800a 0x2fc02989aa90ef)))))))) (q (q (q (q (q (q (q (w 0xbec17b82630686 0xb544df831b03e6 0x21ee00281c10e16 0x21ec0f9823d05ed) (w 0xbea43dc1c105aa 0x7d416a887b0042 0x234e0ca82fa90f7 0x24f60e1806b03e9)) (q (w 0x17724a3c1c10635 0x3f429a498789ea 0xd0c62849ab8a02 0x1c2c18d8319038a) (w 0x1dd45ae49bf800a 0x1b4c27f85010e76 0x42409249c1800a 0x56e478815a946f))) (q (q (w 0x2f42526c0490391 0x140948127017e 0x29f607e853294c3 0x1eec3b2858909fe) (w 0x2a0600284150f9a 0x306a548c75b1af1 0x2b062908abb81e6 0xc6a56fc50b0a89)) (q (w 0x213a570c10d05ba 0x164c4714b0b8212 0x1b5c2994b0d8b32 0x2d76348862896b3) (w 0x2de637f87011159 0x2a3a5bfc64d17e1 0x21024ddc64d1376 0x191452d4b8195f2)))) (q (q (q (w 0x6c40c4a5b8c56 0x2e5641680170022 0x986130826d0d51 0x1b3636986cd194d) (w 0x2f3619a81d71551 0x150a5f2c2e31a79 0x297a5f4c05f00c6 0x44418a4c1b8876)) (q (w 0x10846a24c37876a 0x1c5c2cd873a987b 0x40c2d2885298b3 0x40c2ce8532994f) (w 0x34061a9873c9953 0x257a688c7dd0865 0x34f6002859b0b42 0x351637086ed0a49))) (q (q (w 0x29c2096c0050259 0x144554a71800a 0x2cbe0028b2e9157 0x1d9257ec00515f9) (w 0x140044765800a 0x1da600287688013 0x1daa3bac0050ee9 0x143b9476b800a)) (q (w 0x1eb600287ac8ee7 0x1ea23d7c0050f5d 0x143b747a9800a 0x1e9600287a48edf) (w 0x2e8a111c0050445 0x144af4ba3800a 0x2f760028bdc92bf 0x2f1a4d2c0051349))))) (q (q (q (q (w 0x145e84bc7800a 0x2dbe0028b6e97a3 0x2cda58dc0051635 0x146284b37800a) (w 0x2d4e0028b5298a3 0x22626a3c0051a9d 0x15542db4005800a 0x353e07487e89133)) (q (w 0x72a367c6cf140d 0x2372503c7730f42 0x254a671c8db19c6 0x1dcc3d649538c5e) (w 0x201e3b588069ac7 0xa5e5e1829712bd 0x18926b3c10f0a65 0x35ae2f281d70c62))) (q (q (w 0x35e646d818f110d 0x35ee12b824b0d85 0x35f603987650ef1 0x35fe0cc87730f31) (w 0x36063d4879f0391 0x6c00880171021 0x1dd42364d8391d2 0xf641cc89a49b0b)) (q (w 0x5a42014d8787a6 0xc6c36c86169b13 0x143408a853e9b17 0x363e0c782fa9b1b) (w 0x364610c80330425 0x364e37d86fd11f5 0x15d24fcc18113f1 0x35fa6cac7bb0fea)))) (q (q (q (w 0x35fe17b82f90052 0x365e12c82510805 0x1b5438882f9114d 0x12ac3524d998e5e) (w 0x17da6cdc6730e76 0x40c0914d9d85ea 0x368607f876a9b3f 0x189a6d1c33313ed)) (q (w 0x1f8a6d2c1d9088e 0x19f26d3c58f0b12 0x73c4e4426784ce 0x1d4a4e4c32d12ce) (w 0xc422e4da992e2 0x2c1a6d5c4210a3e 0x16946af4dad8666 0x13cc35f4d5f8e0a))) (q (q (w 0x18aa6d7c6430c8a 0x18bc67c4db18372 0x33e632386430dea 0xf0447f8b0d1935) (w 0x22d26d9c529072e 0xe5c6d98db5924e 0x20b416488fc9b67 0xc6407b83129b6f)) (q (w 0x23fa6dcc2d50e02 0x360c1cb83c11426 0x284e23f847508f6 0x21c5098db91169) (w 0x11ec6c183971b66 0xf32509c47f08ea 0xc6407b83cd959e 0x8c445a82d50e02)))))) (q (q (q (q (q (w 0x36ce3718397046a 0x15fc07b8cbd1091 0x36e637185d70a7e 0x1bec6dc85871211) (w 0xe5c6d983c111fe 0xf0455388fe9b67 0x36d66da88df072e 0x36ce1cb8db311be)) (q (w 0x36d61cb85291b69 0x8c417780cf0799 0x2ad429f43cd846a 0xf341e0832311fe) (w 0x36d404385050de6 0x11ec23a86491b66 0xbc41cb864708fe 0xc8e1f483e71426))) (q (q (w 0x9b41e6c76f0f99 0x1aac353802517f2 0xdac4e381f90bee 0x63c3268b1d06fa) (w 0x36ce31686249427 0x27dc16988cd1169 0x82c66848cd860a 0x188a668c6470c8a)) (q (w 0x17f46dac62500c6 0xb9c2918b8b19a2 0x8ac18183070de2 0x17f637c86470c8a) (w 0x36d632386451b69 0x2576380839712b9 0x233622388cd11bd 0xbfc466895d0c55)))) (q (q (q (w 0xe5c323864505a6 0x18bc0d942ff8e02 0xc141158cd11b6a 0x3cc3e586f905fe) (w 0xf841ed85fd01d6 0x18aa17fc3231146 0x22d417181df14d6 0x3cc07587cb05fe)) (q (w 0xf8432386450bfa 0xbfe19188a307b6 0xc1c37980cb0f95 0xc8e3238649164a) (w 0x23363f187d90865 0x7da4aec70119bd 0x63c0ad4cd18382 0xb4c37282fb0c06))) (q (q (w 0x190c23f847b08ea 0x32dc47e4db98c8e 0x161c2cc866d11d2 0xc5265bc90912a2) (w 0x36da6ddc1c10202 0x1c444904dbd80e2 0x82c50b83029243 0x33ac6dd88a3111e)) (q (w 0x1bf41ed83e1072e 0x22d408082ff11ee 0x16646c1420b8782 0x23f42c386bb0bb6) (w 0xf9c1cb89211212 0x11d423d847f07d2 0x23fc17f88f70dfa 0x194c2f8420b8416))))) (q (q (q (q (w 0x85c5a98187129e 0x23f4093806700da 0x71c16182c5172a 0x228c36c888f0372) (w 0x33ac59d8dbb062a 0x8c41e088b50202 0x11fc1f08397046a 0x23dc37e847508f6)) (q (w 0x23fa105c20b05fe 0xf9c1cb820b196e 0xbfc47b86fd07d2 0x107c37a86008417) (w 0x29c217fc6470c86 0x18e417f46bb8b3e 0x30a661488b496a7 0x6e40e083271169))) (q (q (w 0x36fe37a88f0996f 0x61c6e0c41f0c11 0x191c32181f31b87 0x19b46534dc5911e) (w 0x37261718cb69b8f 0x70445a822b035e 0x2ef426f4dcb911e 0xb4c4d08848977b)) (q (w 0x228c6348cb702a2 0x372c01d81ad0072 0x22d4196847f046a 0x18240dc888f0382) (w 0x191c32181ed083e 0x370c0fc49a1911e 0xa0c6df8dc51342 0x23c410586470c86)))) (q (q (q (w 0xfec1fb83f3111e 0x19b43888b9887f7 0x190c6e049a18dfa 0x1d325ccc6f50c8e) (w 0x176a6dfc6450c92 0x1cec354858709a2 0x370e38888fd02de 0x19b46e189a11b05)) (q (w 0xa0c37e8dbf11fe 0x82c23f847b08ea 0x23f4118822b059e 0xfee1fd88f116a6) (w 0x2c2a4d0c65312bd 0x82c3a64b538382 0x16da6dfc6490c8a 0x1d646e1c7530a52))) (q (q (w 0x1914105847f08f6 0x228c0138dbf0c92 0x19342f48bf1031e 0x1d646c1875711fa) (w 0x36fc23f847508f6 0xc526dfc88f07f6 0x3645e84dc5876a 0x32dc3208db91b97)) (q (w 0x1234038882d0592 0x24f42f881f903e6 0x228c0d8886f031e 0x82c1158283004e) (w 0x223c2f085e90c1a 0x10ac42d4cb787f6 0x13d447e864108c6 0x19c038882d0592))))))) (q (q (q (q (q (q (w 0xfec2f4888f0c1a 0x22d26dccdbf11fe 0x63c4518dc919a2 0x23a46dc81f903ee) (w 0x223c1058283196e 0xcc44514cb787f6 0x33440fc88b5031e 0xfec44782831b72)) (q (w 0x1aa42158c8e9b73 0x23f4320866d10b6 0x19c038882d0592 0x63c437841103f2) (w 0x36e46c180271146 0x223c2f4860d0506 0x11ec23f8dbf11fe 0x323e65b83fb08ea))) (q (q (w 0x32de1938ca50651 0x7046dcc07103ed 0x7e43268dbc9b93 0x223c1fd828317e2) (w 0x1c8c65283269b7b 0x82c1188ca585c6 0x1ce418a4dcd8c1a 0x7045a981091696)) (q (w 0x23fc4478dcd116a 0x37361fd8c8f1b7e 0x2f4261bc1c1186d 0x249429982fb0a02) (w 0x70c19680f70b4a 0x2fc424681f30372 0x1c0c105828310de 0x63c6478dbf11fe)))) (q (q (q (w 0x3734451888f07f6 0x3734451818f1852 0x30a644783fb0506 0xfec447818f1b79) (w 0x7044118db6991f 0x228c19888b51b92 0x36fc47f8c29191e 0xfee141888f07f6)) (q (w 0x360a411c3ab124d 0x2e541418759190a 0x11d423f847b0586 0xfec16288fd0c9a) (w 0x1924322820b0e9a 0x30a631e82fe972b 0x16dc3a94c8f91e2 0x2e5464783fa9b6f))) (q (q (w 0x192428286f2972b 0x1be41718dbd8c8e 0x2b4c3268c8e9b7f 0xb145ca88ff11fa) (w 0x17721fdc28307f6 0x29fc45a4b9582de 0x23fc32387c911be 0x82c1fd88f70e9a)) (q (w 0x56a647c6490c8a 0x119467c8411173a 0x14bc0fb86d700ce 0x13d40b785db0b0e) (w 0x75c215888f059e 0x323c31286230372 0x8ac1418daf11fa 0x1f2446f86ff0462))))) (q (q (q (q (w 0xfec47b86450c8e 0x323e23a847b08fe 0x33e445189c702b5 0x223c29880f70e46) (w 0x188c0dc81d70856 0x11ec23a82830c4a 0x1d3447f859108fe 0x1f2446f86490416)) (q (w 0xfec47b86450c8e 0x372621586289b5f 0x42442785310372 0x360c2c88daf116a) (w 0x191c3e488df191e 0x23fc23a847b08fe 0x82c1fd88f70e9a 0x188a647c6490c8a))) (q (q (w 0x6e43b34daf8c8e 0x373e01388a29b9b 0x272a688c7751a21 0x29fc46f4dd18aca) (w 0x23dc3a688ff0876 0x1924322820b07f6 0x37343154dd3916a 0x1d3447f86470c8a)) (q (w 0x191410583fb11ee 0x37366e988b50c92 0x23dc3238645167d 0xd845cf4b3f87f6) (w 0x228c19889f71ba7 0x37560f989c7030e 0xcc46ebca131145 0xa0c6ea81b910ae)))) (q (q (q (w 0xfec47b874d11fe 0x215e32486450416 0x18ac197842b1419 0x271c37c88a2941b) (w 0x215c3728a0d0372 0x18bc44788fd02b6 0x11d414186370c66 0x1644323847f08f6)) (q (w 0xfec47b874d11fe 0x215e32486450416 0x56c01389c71145 0x6e4101888f0c5e) (w 0xa0c42b8087167e 0x23dc23f847b08ea 0x374c200485787f6 0x56c4e388a30662))) (q (q (w 0x18cc317816f11fa 0x223c0fb8071105a 0x11d414181b90406 0x1d3447f847f08f6) (w 0x191410583fb11ee 0x283642b88e90c92 0x41c4e0864f1ba1 0x8fc2c385310a5e)) (q (w 0x237c0ad85db0bba 0x11d421d862f08a2 0x1bec215847f08f6 0xa0c47e82cf02de) (w 0x215c47482310456 0x23fc3238a0d0c56 0x82c1fd88f70e9a 0x18cc44786490c8a)))))) (q (q (q (q (q (w 0x373464783fb11ee 0xfec47b8c8f0c6e 0xfec31b88f68c9f 0x63c3e282fa90af) (w 0x223c317844d02b6 0x1bc417188a310ae 0x18ac19382d30dca 0x82c1fb86470c8a)) (q (w 0x11d423d847f0c9e 0x27da105c3fb11ee 0x271c3e2c8a30df2 0x7cc0c3862f02b6) (w 0x82c0dc8203111e 0x23dc1fb83f30506 0x11ec23f864f07f6 0x6e45eb420b88ea))) (q (q (w 0x3cc3e5843f0c56 0x1be418282d30192 0x61c0c788a30606 0x56c38086470c8a) (w 0x215e23d847508fe 0x3cc3e5843f0c55 0x17f4323864501d6 0x56c44782831bae)) (q (w 0x11ec23a847f0c5e 0x18bc42b81f30372 0x23f41fb83f30506 0x82c45a83fb11ee) (w 0x18dc32786b9111e 0x1894105c3fb11ee 0xfec47b86450c8e 0x61c0c787c48bfb)))) (q (q (q (w 0x78467c815b03e6 0x223c2fe81b91b6a 0xfdc1f982310506 0xfec47b820b0c9e) (w 0xfce23a847b08fe 0x22d423ac1091435 0x188c0dc81d70856 0x1f2446f86ff0c4a)) (q (w 0xfcc2fec6450c8e 0x82e1fd88f70416 0x14ca1f9c5871215 0x17c0f043fb821a) (w 0x18cc31b82cc8c9f 0x1f1610582310456 0x13f43e4c6f90de5 0x23fa42bc6470c92))) (q (q (w 0x13e435f8755148a 0x231416686450c86 0x8c4115820b0596 0x283621d88de9383) (w 0x19146d749c19382 0x215a4e0c9c1167f 0x269a647c8a305c6 0x36be10588c50506)) (q (w 0x63c6474dcd91fe 0x14bc67c88f103e6 0x6e421586ff0b26 0x283432286470c4a) (w 0x2cfc3128db503c2 0x191c32289c111d2 0x1f14118888f0506 0x17662bf85d89383))))) (q (q (q (q (w 0x283610589f51189 0x8c4478894f0c05 0x253e3238643046a 0x2c5632386451629) (w 0x2cfe0848b6d1255 0x2dda5b6c75311fd 0x323e10588c50506 0x1f164e087c50bf9)) (q (w 0x35418382070615 0x81e1b081090246 0x23124e0c3a11169 0x1d4a6dac20b06e6) (w 0x374e32286490b5e 0x23141418db507b1 0x68c3e54db58416 0x11b408587749bab))) (q (q (w 0x122c2568a051ace 0x1a9c3698713005a 0x2a3c5f887330d56 0x1d5447e864d173a) (w 0x1d343a985870b6e 0x11fc23d86450c92 0x1bf42f088df0506 0xa0c69587c511ee)) (q (w 0x2312695c20b118a 0xc9a698c20b1a62 0x22d46b3c33305c6 0x34ac47f8d311a2a) (w 0x228c10588c50506 0x1bdc4a74d159b6a 0x2914462494f91e2 0x4445024d2b8416)))) (q (w 0x191432488b50792 0x23fc10582350462 0xccc4ad83269a63 0x1b9442b8d2b1a62) (w 0x228c10588c50506 0x10af 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,18135842856281024290144260),(3,16108069005),(4,220453289377796),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,1026920227353051177),(30,134155184259205),(38,127556637491281),(40,515045322516465967765447049350),(41,531481387455406087),(50,59848580340445931772117127),(67,981902380337037398),(68,6174548013),(73,66498484113164671900614789),(77,8523251546600273993878),(78,26941189210134),(87,6778396717),(114,8523358267),(115,1148550411231920335),(150,2878034374362090676251),(161,15053047628335000698926),(162,9408924972110560551080),(169,66498963579883003948712076),(173,1026940575633997924),(174,6375858196),(177,101167217836179),(186,990910128676315293),(187,15369732306),(188,120960373399685),(189,8892371076208741654664),(190,1040457422433869993),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(215,810742502202318980),(216,1026919682631073957),(217,1026915284316102788),(218,1026919682362613892),(219,1026919682631049348),(228,10846928735012546469894),(229,10847144907794660253702),(230,10847144912193109417990),(233,9408924972660719100111),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(243,1035927981531652230),(255,9445818464106941382765),(259,604169449632441256410144546871),(261,15772164273),(271,9002961468658854166676),(272,70730204196258027511496836),(273,220455974060076),(287,55528558764037),(304,62127776063527),(306,3691323399),(307,13503521126143398363185),(314,5192891141994123632034088530215056),(319,131957436235919),(331,2271852729299684337512623165022254),(340,8523620381),(368,14905230450026009223186),(374,9408938480159858057363),(375,837769598330101906),(383,15772483813),(385,846777897163456660),(390,855785096552554646),(393,15503909014),(394,34088551759894),(395,633898146528692003997742284960),(398,1122326),(401,73753145812984920309907590),(419,184668476852469765),(425,67624126308374),(427,8523422683936004055175),(429,1099002567986733211),(430,67077793030189),(452,8633927506343123763357),(476,77380661164111953577566384),(485,628947291516348159281778049172),(486,178674532204588),(505,14966317111),(509,4353854987594686193683),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(545,999917328668999815),(548,1035945575865442438),(564,55531578957860),(565,35667333523754324494532645),(566,224306412503116),(568,923326993851793540),(570,531472589483597862),(571,932334193106534532),(574,986377388634980484),(576,119860593524899),(590,7564052382712138514580),(604,38387453479846891496267846),(605,572024230469492830),(614,50581092057133),(620,53332488593425),(641,3320801288470640820242),(655,14765555860),(659,531458844581601302),(664,51682885550102),(667,6510272582),(680,77077913330981370322133154),(688,134155116699796),(735,14899929111),(748,9445746397715199426717),(753,218259904036963),(755,15436906723),(757,59380406452284),(764,70124486732196270763475077),(765,1044958821762605192),(766,129208187412649),(767,67076987953229),(770,1062977070777794724),(773,1071984270166614182),(782,576949881706115761722038304918),(784,131404995559591),(807,819750800968704151),(818,131957302001836),(819,131957301805228),(820,130307430383788),(842,1144046262788341966),(843,1080995317645164718),(844,1144046262788145326),(845,1144045712428351662),(861,38387490413871833339609132),(870,572019281391935567),(871,69825297104947),(912,139654822838458),(913,869299193969549462),(928,69826371108926),(929,77077913385040509440196770),(930,118211594346631),(946,213856219611140),(947,8523276326),(948,216055242866692),(949,218254266122244),(950,9445602263833815408807),(951,213858904293420),(952,60480052568102),(953,222652312633348),(954,224851335888900),(955,7748447747163028619411),(957,3252489),(958,3318025),(959,6778658893),(960,572024230804987983),(961,9445881516150925017278),(962,114362968227976),(963,1148541614467235975),(964,61027257810991),(965,67077457453101),(967,3318043),(968,3350811),(970,3219749),(971,3252517),(973,3350821),(975,3252519),(977,3350823),(978,216057927548972),(979,14646976032994075500562),(980,217707194990636),(981,14757656497436332810258),(982,222105241501740),(983,224854020571180),(986,9408924972660920205478),(987,70728949664524332602507421),(989,213861052039244),(990,216060075294796),(991,220458121805900),(993,122060220711062),(994,15772475569),(995,1220663),(996,1126024165750907058),(997,129202415255684),(999,3252549),(1000,3318085),(1002,3187015),(1004,3252551),(1005,3318087),(1007,222657145061452),(1008,1026938924687958057),(1009,217709342736460),(1010,3318097),(1011,631422266450121243997699850400),(1012,756685010740740136),(1015,1026900988382969956),(1017,864771401797632064),(1020,1143994578694602878),(1021,1080944183911415920),(1023,33853944789827131569438764),(1025,963850593599782998),(1027,201761591705604),(1028,819735405523927094),(1031,1035908187637710950),(1032,1008886589873487968),(1033,810728206269186100),(1035,495452589698629654),(1036,657604719426961424),(1041,47832715681845),(1049,391858251249369095),(1055,54429382639636),(1063,423386197419933718),(1065,572017632124526614),(1067,74055377218340734357921844),(1069,572019281996062790),(1071,486444288650321940),(1072,486444289657053225),(1073,9408924972109419520162),(1075,118210788761747),(1077,532374065510010513126495125558),(1079,463926291520200745),(1081,222653050953734),(1083,8634058124478226407589),(1085,31133455664642267636088868),(1090,454900949786730537),(1100,1008928926910300366),(1109,18135842856281025699545094),(1117,132506520920200),(1125,1085493419378278533),(1126,3763541157889266212870),(1127,47833118335026),(1128,9408893443614701092999),(1129,454892702778163205),(1130,77078282130749907755303060),(1131,32989040254996),(1153,4362567735),(1154,463924093772251215),(1155,6936804533563372576901),(1156,69826907979838),(1157,8523595831),(1158,6383316631413488566420),(1159,9408893426020367302818),(1160,73753035317191154398240964),(1161,8523332619641111781512),(1162,9408852908468268966048),(1163,140202162667727),(1164,4353895510643671613462),(1165,8523620407),(1166,6510329933),(1167,5838921748),(1168,572022031446237246),(1169,1153061708313116883),(1170,51682885394454),(1171,47832917008437),(1172,8523579452),(1173,47834259308599),(1174,123709488226454),(1175,134154512662661),(1176,14094344325),(1177,15369691284),(1178,32989040255005),(1179,531485236082286662),(1180,201766424133708),(1181,8560329705973257527465),(1182,56627600588807),(1183,1044962122311327910),(1184,127008023134358),(1185,69826908110942),(1186,30240126828564),(1187,4353895502396998885398),(1188,968383332164452484),(1189,134155519803597),(1190,131404458352758),(1191,1058473467928977508),(1192,8523726910),(1193,130857387729111),(1194,8633945523490613698722),(1195,30240126607365),(1196,14765629588),(1197,12818325552),(1198,12818243634),(1199,3320765255823988736044),(1200,6789226075724801294471),(1201,9002857885867424587923),(1202,1098981675520925843),(1203,631420148985217471730276384918),(1204,13758603411),(1205,571988448998597585581366231172),(1206,8781695141206178586793),(1207,7010591510958125162646),(1208,9408893424920318804130),(1209,56631627382820),(1210,1044936279962443912),(1211,572022030372397118),(1212,950360688727212182),(1213,572019281996005438),(1214,1153045214363123867),(1215,1040432680804884615),(1216,1144045712428294318),(1217,77380144857964063808397509),(1218,9224371956933029240979),(1219,1153045214430232721),(1220,8560158544446727987336),(1221,101166009729078),(1222,8892199939422498898056),(1223,67076383744029),(1224,454896551270359060),(1225,62129185718332),(1226,9003029042996780351666),(1227,13758603412),(1228,1044942872199790612),(1229,14832058428),(1230,62126769537041),(1231,127558718603428),(1232,34156176199688195385278510),(1233,33854018585810625662386222),(1234,1819489987478298665),(1235,8523358256),(1236,77077913403061505019486370),(1237,64877025083411),(1238,604187283354563639420124758212),(1239,72544293978515964895240328),(1240,1098993770953416725),(1241,15905800252),(1242,1004367593928802326),(1243,32989040255012),(1244,3320778767723590623236),(1245,62129185456164),(1246,4686004472810408910927),(1247,255034086240904512004285415428),(1248,129204830609471),(1249,8523620432),(1250,9224471039422762541239),(1251,454892702644117542),(1252,5172593862300327173842513933123734),(1253,8523710556),(1254,5192893616363044901254203937390749),(1255,1080989267109191734),(1256,633898146676441616215547707565),(1257,9445818464106941382829),(1258,62126769553449),(1259,633898146676450631113330262220),(1260,1148555905367113890),(1261,4362510384),(1262,67077793128493),(1263,712712),(1264,828762948696850440),(1265,62128917299217),(1266,515045322516465976012119801990),(1267,14026547292),(1268,15905800284),(1269,633898146676450631113330000044),(1270,2751643665),(1271,50581897388052),(1272,1237012),(1273,67076383940677),(1274,11878801470),(1275,9002857885867559002276),(1276,8634116660276118233255),(1277,1148555359906676799),(1278,67627213692996),(1279,14362632343),(1280,1122324),(1281,9002839869819446468756),(1282,77078245444430635421286422),(1283,30829305680793252013326340),(1284,7121298997546894991409),(1285,9445881521099196866743),(1286,15772033086),(1287,14966071388),(1288,963849490866184201),(1289,508962286787231785),(1290,9224227824150620070042),(1291,1220630),(1292,1237141),(1293,4353823453049633685526),(1294,1044961022799282309),(1295,67077793423452),(1296,3556835333),(1297,1148548761762357311),(1298,6174507059),(1299,50581561843732),(1300,125908846542981),(1301,73752592509748489774080050),(1302,9371909852130196578344),(1303,1126034062429315219),(1304,14899929238),(1305,35738154770449),(1306,8633945525140149616802),(1307,47832446959624),(1308,604172774658092074357392375956),(1309,4686022498755535421487),(1310,9003056068993060806820),(1311,14765162565),(1312,134154848600212),(1313,4362469405),(1314,8523538497),(1315,59380406312996),(1316,8523358268),(1317,9445818464106941358256),(1318,10846928735012546469897),(1319,5192876272810894574414864539975825),(1320,5192928278684144909916849378164881),(1321,15369732311),(1322,69521647356557570065367176),(1323,596759340850327303037004316812),(1324,14362534021),(1325,631419243840446821342454792354),(1326,1013428127752904902),(1327,123709756727494),(1328,41786072432646),(1329,118210789040275),(1330,9408965501208202059959),(1331,8633945525139679756445),(1332,531485236082286630),(1333,896317493198864519),(1334,828761847171096613),(1335,1144046262788087982),(1336,38387490413869084560539692),(1337,58337681387915716360143005),(1338,4353895519990527082518),(1339,8781695141208258961583),(1340,569516195697485668369336287366),(1341,1085491218543353992),(1342,531476438915366931),(1343,8523538487),(1344,292183168932560191016149237764),(1345,5192876272810673208979631618916509),(1346,554007632735428678),(1347,1153045214430601376),(1348,549494686050787357),(1349,9445818456958974943392),(1350,9445746396066401747101),(1351,67077793423420),(1352,132506252222621),(1353,62129185521700),(1354,13154549853),(1355,77378373727311667765043360),(1356,1153061705090981983),(1357,5192893616363044919269153611989152),(1358,8523251547150365376687),(1359,950324398400258070),(1360,1076425189040603206),(1361,5192876272810820787439669213397137),(1362,8523595838),(1363,8523538494),(1364,9408708773487305965734),(1365,846777897163235461),(1366,70125372274988250167296132),(1367,106115154485405),(1368,846777897163456533),(1369,1044962122310688903),(1370,14966317118),(1371,69826572509278),(1372,9445818464106740195504),(1373,896315842521899142),(1374,9445881518350417797303),(1375,12818833495),(1376,73752592509750147162587270),(1377,348491517940605776222563223910101816721542),(1378,8449437547608159715461),(1379,1076461478293684399),(1380,1031430430090764457),(1381,1044962121102721159),(1382,14966841471),(1383,1148541614467727510),(1384,828762946816958503),(1385,572019282331623472),(1386,77378373727311667563593878),(1387,1085495066699636872),(1388,66497856797758229383905413),(1389,56631627399206),(1390,1148524020133961878),(1391,999919528229519510),(1392,531472588476825619),(1393,1085494518889906311),(1394,7010591510958326341767),(1395,9003096603039176081613),(1396,103915929854108),(1397,1153061708312854707),(1398,1071984270167023814),(1399,114362363740231),(1400,819740898450972726),(1401,77380661380303427791585442),(1402,9445881505698315427862),(1403,125355601207437),(1404,6510329885),(1405,69823350874141),(1406,250093509938992619872183500836),(1407,77380661380311127124476073),(1408,222657480679500),(1409,8855473082259450224692),(1410,62126769553425),(1411,828761849185247365),(1412,98966516015165),(1413,51682885427238),(1414,139652338819167),(1415,9408924972660920434854),(1416,4362526749),(1417,35737819324445),(1418,1058473471284535465),(1419,62125158727697),(1420,454896551270432809),(1421,1918587497101152796676),(1422,508962287257034793),(1423,98414210039863),(1424,118211594469384),(1425,12684107824),(1426,9002857885867424759941),(1427,213310356627460),(1428,30528697710525211388223525),(1429,59380406648868),(1430,62128917282893),(1431,31131979875570177766735876),(1432,131407545245744),(1433,91820294275113),(1434,7674638256168252833814),(1435,218256749289476),(1436,8523620444),(1437,64875347238962),(1438,450580),(1439,531472589483655223),(1440,1837530776884428881),(1441,4685896383670841393178),(1442,279253416755404822),(1443,4353940564784772931625),(1444,1946222597),(1445,495452590638030889),(1446,6510313563),(1447,134155184005268),(1448,572024230804594735),(1449,463922444504588329),(1450,69826572197929),(1451,62126769537065),(1452,531479188164239382),(1453,15503966423),(1454,9408884439712303276198),(1455,531458844581347347),(1456,64875347238931),(1457,163859),(1458,1837529677238583372),(1459,22542538801169),(1460,6174507067),(1461,9002880406064719110308),(1462,9224444022773605974142),(1463,1918587496001439842308),(1464,1026918033095172228),(1465,450568),(1466,572022030170726447),(1467,4362526768),(1468,14362787959),(1469,463924642386993193),(1470,1098999269451800733),(1471,62129320009764),(1472,963856088674582614),(1473,981897982156210240),(1474,4353679326865501896711),(1475,1144034165945630846),(1476,7674638256169058181253),(1477,108312969494662),(1478,572024230804963387),(1479,69826908004411),(1480,8892375587506359509128),(1481,9371972879435973804068),(1482,9445746396615688069265),(1483,968383331761438748),(1484,15772459172),(1485,76774722469722402436710526),(1486,62129185767492),(1487,69826572492860),(1488,117268165960611931365933084),(1489,32644391618763516815966236),(1490,1220616),(1491,594278925824170941534547869856),(1492,6510215247),(1493,9408965508355497402551),(1494,4362469423),(1495,6174498845),(1496,531481387656945711),(1497,60480052568134),(1498,1459208065340743689),(1499,120960708944029),(1500,118210788319255),(1501,97926976340410231442186276),(1502,3542180230654153293840),(1503,73751559392992931148497044),(1504,1085494518219407496),(1505,4132476041012858945552),(1506,532539),(1507,33852284393686771224117264),(1508,1148550411634622630),(1509,125908847050900),(1510,9408879915220948369577),(1511,9371815281487770419216),(1512,342311506240749574),(1513,9002880406064719110292),(1514,52231164887063),(1515,64874877435942),(1516,4630847493),(1517,9003020034147653746836),(1518,19042574141505591390339090),(1519,14832099425),(1520,1824027674583752780),(1521,531481385576587302),(1522,9002857885317668872340),(1523,30239858483222),(1524,122060220457095),(1525,69823350833199),(1526,1783495277937418316),(1527,6174548027),(1528,59380540940324),(1529,531481387456012367),(1530,224305472905220),(1531,454917441185816581),(1532,178126320082948),(1533,860252403705200678),(1534,77380661380308928101482672),(1535,59380540940356),(1536,8892375605650314944687),(1537,1148550411634622679),(1538,56631627014151),(1539,1098999269787467924),(1540,572024230267830327),(1541,14831853662),(1542,8892384591956164354210),(1543,140753260757118),(1544,1098981675520925859),(1545,869298644079370268),(1546,70126220933327874010955926),(1547,99515802632220),(1548,1080983771162443888),(1549,127008694296791),(1550,14429888645),(1551,1044949476517675141),(1552,7248511067),(1553,4362469421),(1554,127557309087877),(1555,1098993770954137747),(1556,15772459177),(1557,14831853655),(1558,77380661420845722727334094),(1559,936857587298787463),(1560,139654822863034),(1561,122060220588167),(1562,8523395679379461947524),(1563,572013783363805225),(1564,9445881521099398168751),(1565,16845078588),(1566,114362498031749),(1567,62129185718308),(1568,292768064330915862),(1569,35737819275286),(1570,1044962122310951047),(1571,855786745887121574),(1572,531481387657076783),(1573,1468220762757849127),(1574,463906499438460975),(1575,4353895502396998729735),(1576,255033179546539802133392408580),(1577,531481387455881295),(1578,806211411428261970),(1579,8560118005452541853745),(1580,572022031244812375),(1581,7121271975400583848105),(1582,140202431144134),(1583,10773389459995748507652),(1584,1148550411634622662),(1585,4362526758),(1586,77077212210541897152167974),(1587,67077457584181),(1588,119859250946199),(1589,6510313559),(1590,14315177864286972772396),(1591,108313439436965),(1592,69823350931511),(1593,855785096552431639),(1594,1153045214564835488),(1595,1035950524204638342),(1596,62129789771824),(1597,1004367593928802374),(1598,62129185521724),(1599,77077913385045457242562722),(1600,77380144830940816776732848),(1601,508962287794004021),(1602,508966138030718993),(1603,62128917282833),(1604,9445602264933327044669),(1605,8449455563656138211476),(1606,51682885648406),(1607,15772033079),(1608,604183654732200676539210301572),(1609,1098999270055903380),(1610,58337681387912967379746973),(1611,6510272592),(1612,9003074085041173471396),(1613,69825297309758),(1614,14430027926),(1615,990886487297138836),(1616,815243901531111464),(1617,1080995317645303982),(1618,569510755752662843269804572840),(1619,8523726935),(1620,64877293658194),(1621,1035925232349929606),(1622,569509848836932696514374058118),(1623,9445818463007429894320),(1624,118210789040263),(1625,6510305367),(1626,8302025743298712838329),(1627,69520245219352135872135336),(1628,9224471042172816867506),(1629,73751743860435318383739014),(1630,3557007382),(1631,9445881516150320775343),(1632,6510272541),(1633,1153054010859307228),(1634,14765236357),(1635,1071984270166999247),(1636,1148545463832297679),(1637,9445881521099398504670),(1638,4362526773),(1639,1013430876867518624),(1640,463901001410486280),(1641,9445881514501254799550),(1642,9445881516150522241214),(1643,70126147096801536703266948),(1644,9408879933364501004454),(1645,15369650324),(1646,8892199937773231456420),(1647,105011279749170),(1648,3557179421),(1649,8560253110688288637014),(1650,129757943210148),(1651,9445746397715132317841),(1652,118211594543254),(1653,64875347238965),(1654,134154513129620),(1655,44531697459215),(1656,8523276341),(1657,122060220809351),(1658,553998286080999485),(1659,968389381894496391),(1660,15772475621),(1661,5838921736),(1662,91813382119446),(1663,1085495067438252168),(1664,4686004479955556556822),(1665,1044962122512277639),(1666,62126769496081),(1667,4362584093),(1668,69826572509246),(1669,2751627281),(1670,15369732244),(1671,134155183751315),(1672,3763487110841554223108),(1673,15369142419),(1674,71032287906053065620103228),(1675,9408852908469007302810),(1676,1153061706366836926),(1677,1148541614803345562),(1678,122060489285767),(1679,35737685082148),(1680,132506520838351),(1681,12818325564),(1682,122060489285782),(1683,1085495068646211720),(1684,70126220762173494038659208),(1686,13503584177088541343783),(1687,8523224525002509721750),(1689,8449437548707872800916),(1690,9445881521099197128919),(1691,14647174191377277050886),(1692,810740302977540228),(1693,8080475631340185878675),(1694,38386900045993434027507756),(1695,1031424932129874068),(1696,8523224517305122979973),(1697,4362584117),(1698,124809335308436),(1699,38386715538020300621275180),(1700,14764515349),(1701,8818588628804915822788),(1702,1837528577726980174),(1703,6198813155830516449320),(1704,727944410211952903635519995910),(1705,1040457421293019305),(1706,1053966022494265479),(1707,423386197889835030),(1708,51682885484599),(1709,1080985420429500528),(1710,67076383744045),(1711,8523538514),(1712,77380513590157164810723488),(1713,2140029502323630850052),(1714,1468229559052197894),(1715,855784546662424742),(1716,1153054010859290784),(1717,1071983720276615337),(1718,14026547294),(1719,7932928714643804070023),(1720,14966988897),(1721,30239925518358),(1722,633902075796053850299794063534),(1723,9445818456959444320401),(1724,8412679160296561352741),(1725,8892402627796626940069),(1726,1475820599486753849348),(1727,247606143699950350403966746630),(1728,17531416839961858464342022),(1729,1008926177124515936),(1730,3320765255821304053764),(1731,1819489987612565545),(1732,77378373754336014173970577),(1733,4353927053983005065238),(1734,122060220588179),(1735,454892702778335252),(1736,8560118009301034123397),(1737,17047535735),(1738,3542193746400837730332),(1739,9445800424966601416864),(1740,1144013267573112852),(1741,4686022498755535536207),(1742,3984951620871116988437),(1743,712724),(1744,218254601764868),(1745,9002857885317668872356),(1746,8560329705974398263431),(1747,1783478785128718412),(1748,631424986680973997978596769954),(1749,120960239321221),(1750,824258249557876869),(1751,15772033151),(1752,1071983720075411495),(1753,8892402627248280846502),(1754,15772033077),(1755,631424986680928959785380462782),(1756,26391030841361),(1757,56629010030633),(1758,134156190933170),(1759,129207046168757),(1760,1099008066820260004),(1761,631424986680928959784843460695),(1762,69822679662614),(1763,69826572509271),(1764,1071984270166507591),(1765,342311508388257798),(1766,17047576753),(1767,8670996588690615468073),(1768,14832099436),(1769,1148547112696996030),(1770,8670784959095850025094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742106,get4 s2742106 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742106 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x824535851508c1 0x2f944fb83230de6 0x191c324833305c6 0x34ae01481968647) (w 0x22d410382d3119d 0x34541b088570646 0x253c10588c511be 0x17c2103cdb51146)) (q (w 0x85a191c243048e 0xccc1718d6f1baa 0xccc171832b022a 0x36d44518c8f116a) (w 0xb8c4f04207840e 0x215c5bb88b490af 0x228c1038067041a 0x82c46282831b6a))) (q (q (w 0x19143248d34840f 0x215e3728326841b 0x253e16b82d9165d 0x1f724f0c3a91549) (w 0x257a647c4310eea 0xa0c4ad4d1586ee 0x1afa4adc20b118a 0x190c32284f90eaa)) (q (w 0x10bc0898a749a63 0x314c2f088f094eb 0x24742b38bc305fe 0x23dc37e85c50b86) (w 0x1d4c2c38d358f8a 0x29c322864912b6 0x23fc69888e90d3a 0x81c16582cd1b5e)))) (q (q (q (w 0x81e118822b0416 0x1914324895b0e99 0xb8c4ed88a29a63 0xe5c4628283064e) (w 0x8c4166820f141a 0x81c69886b90456 0x283446289c10416 0x1e5c3d442078416)) (q (w 0xe5c3a6420f832e 0x81e1038dcc9383 0x792506c39718e5 0x32c2100c0590402) (w 0x78e0f281e300c6 0x180a639c06319ed 0x191c321820303f6 0x237a67bc6f5040e))) (q (q (w 0x8c40f18daf948a 0x1f1410588c5040e 0x1d3435c8d349b6b 0x1914324859312b6) (w 0x1d54698495b8d3a 0x82c118822b059a 0x34c44ad88e89a63 0x29c1668db511fe)) (q (w 0x237c115820b0596 0x8c43e2820703c6 0xb2e3d7880c83c7 0xd0c191826f0cfe) (w 0xb4434e83d907ae 0x178414182310456 0x2b6c37e8a690966 0x33dc478820b118a))))) (q (q (q (q (w 0x6e43e288f703c6 0x10445ce42cd840e 0x10ac118820108c2 0x81c0dc820315b6) (w 0x178416682c711fa 0x23dc0f18cf711e2 0xd9c1ea42cd8f8a 0x1524247873914e2)) (q (w 0x17bc2e385c5048a 0x118c20884d10be6 0x8c4100828308c2 0x29a456d842b0bc2) (w 0x80c37e820b118a 0x33dc47882070372 0x78c3e288f7059a 0x80c53d88e88407))) (q (q (w 0x2b6c336842b11fa 0x33dc47882cd14d2 0x81c10081b903c6 0x1f1447b86fd0462) (w 0x8060c382f683c7 0x1cb2101c67112bd 0xb454042078e22 0xb362088a948417)) (q (w 0xbec4308b2b01aa 0x1b02168c18f0c9a 0x190c32287570c66 0x18fc36047c583c6) (w 0x1d5c0f186430c8a 0x19143248a0a92b7 0x63c0848dce9417 0x20b403881f5024e)))) (q (q (q (w 0x29ee31c84f711e2 0x1b12540c3971b75 0x19140f186c114f6 0x256c44781c10c86) (w 0x23dc3ab8a0b116a 0x13cc47447c58f8a 0x19143ab86c50f8a 0x31423e2c1e30c86)) (q (w 0x237a4adc0e101b2 0x3dc2c385910a86 0x20b403881270b8a 0x18fc22884f7111e) (w 0x191436284d10d82 0x23a2228c1e30c86 0x1f1447f84d11386 0x78c32186450d8a))) (q (q (w 0x1b1427988fd118a 0x23f40f186430c8a 0x29ee07d81228d83 0x78c36184d11385) (w 0x1f1447f86430c8a 0x23f4462875b11d2 0x32961988ca499ef 0x34c62f98c5f0bdd)) (q (w 0xbda69ac6f51b79 0x19e439d4db585ae 0x38420a45958b2a 0x2d445e34dbd85f6) (w 0x37560378a209b9b 0x1f3c6de82d90ed6 0x159c2e14dbd831e 0x36f45f687e31baf)))))) (q (q (q (q (q (w 0x21bc5f8893d0caa 0x1bec3888595031e 0x23f446287c511fe 0x22d41cb8ca497db) (w 0x9c2c88b53154a 0x223c47b8bed1146 0x18e431f863311e2 0x1b043ad88e919ee)) (q (w 0x8c446287c511fe 0xac58d46c191fa 0x228c4ef80268f8b 0x2fb61b98a489637) (w 0x2d8433d80af1ac5 0x3941d1895107ae 0x1dbc3fe4cf78df6 0x62c14881f89b7b))) (q (q (w 0x376e1cb8d429bb3 0x19245db87531146 0x4246a84ddd8c8a 0x178437e8c050a5a) (w 0x17bc06c8c5e9bbf 0x1a420a87750be6 0x377c09381230042 0x1e843e78ddd11be)) (q (w 0x1f7c23687e30f32 0xbfc47885e117e6 0x15b42b885871092 0x171c2e285650ace) (w 0x17f447b42ff8dfa 0x23a43b0882d05fe 0x1b0c26884f309ee 0x190c32281e90c7e)))) (q (q (q (w 0x237a17fc3cf03c6 0x161c4248ddd192e 0x171c2e285650ae2 0x3014530886e98bf) (w 0x2c6e4788b1b024e 0x1cbc2c483731b9d 0x2f0c38985670b86 0x1dfc5f98b1b00e2)) (q (w 0x1b0c31c88f10bc2 0x191437e8c5f09a2 0x2c6e47e81e30c86 0x237c6e7c4d1192d) (w 0x23dc3198c030d86 0x19142de87611636 0xf3c0f186470c86 0x2c6e47e82ff111e))) (q (q (w 0x1dcc59789a503ed 0x376460280bf17ee 0x2cbe2f081270252 0x30cc0b58b890f95) (w 0x341c2c388491b1a 0x20b40f183a9154a 0x1bc67b88b500e2 0x223c0728b2f00d6)) (q (w 0x2b6a597cdaf11ee 0x23a25fbc1c3085e 0x18e431988f1165e 0x13cc3aa86c311fe) (w 0x191417f8b1b11d2 0x1b0447e81e30c86 0x317c22888fe85ff 0x1b1426884f311d2))))) (q (q (q (q (w 0xbfc0f186430c8a 0x23c217fc6c111fa 0x6e4193445197fe 0xbfc5aa888e8c87) (w 0xbfc509888e8d83 0x1dc40f58bf091fb 0x2c6e1d7895e83d7 0x19142d0895311bd)) (q (w 0x317e03884de965f 0x33de25586730d51 0x193467cccf911e1 0x23f41c14daf85fe) (w 0x257c3b7856b0f82 0x1044078851e91fb 0xe042fb88a31092 0x223c47e818b06fa))) (q (q (w 0x37441a1848719f2 0x36bc395872d0d56 0x1cec47b86750ce6 0x1bec3888aa50976) (w 0x36bc47b48fd85fe 0x376617f866d1b5f 0x7e401480df0335 0x1e6c3f58c5f0252)) (q (w 0x15246a687bd1b2a 0x37762cf895e98bf 0x9a40f981871731 0x317c49483431bba) (w 0x23c46ec89510d52 0x33dc32686530ca2 0xbfc44786c111fa 0xdb41c0895e9733)))) (q (q (q (w 0x152433a84871b2a 0x1cac39686a70d56 0x1c4447e8cf71732 0x2c6a47ec2ff0d82) (w 0xa5414489290a92 0x1a8439d89510ca2 0x223c37d871111fa 0xd0c6ee4b1b85fe)) (q (w 0x194414a82891636 0x1a844a887110e76 0x223c17f86fb11fa 0x336c0f78ba49637) (w 0x237c47b85050c36 0x2c6c2d084b1165e 0x193435088f10e76 0x23f417f86fb0e22))) (q (q (w 0xbcc1684b1b911e 0x315469a42d190be 0x237c16888f10bc6 0x152c2b583831952) (w 0x1dbc3e087a90e56 0x1bec388872d0686 0x33e2168c88f05fe 0x15cc245838310c2)) (q (w 0x1dbc3e082d10fbe 0x12ec1a188f70f5a 0x366c14a8289154a 0x1bec388872d0e56) (w 0x1752168c88f05fe 0xb442c382f389ea 0x20b40b78b1b1ba2 0x1b0446288fd0542))))))) (q (q (q (q (q (q (w 0xb4647482ff111e 0x6fe3d481bf0ed5 0x1c4417f84bb1b5d 0x5a441643838b32) (w 0x90c4628b170806 0xe5c1a1895f06ee 0x1d740f18aa51476 0x366c34e85bd0e6a)) (q (w 0xd842b685670df6 0x1cac2b888490e5a 0x166438882ff0706 0x1daa168c88f05a2) (w 0x1ac3d48a050a02 0x277c5e2810300de 0xe5c3228649074a 0xe0c6e988de8707))) (q (q (w 0x27046ac4383872e 0xe0a2f1c6450c92 0x223c16888ff1846 0x178c45a438391d2) (w 0x1d641068a0b11be 0x178c1c188c48bc7 0xf5c16888ff11d2 0x23fc47485e3118a)) (q (w 0x178c462829f05a2 0x23a416888ff111e 0x19244fd438385fe 0x161c16888ff0c8a) (w 0x1caa360c3830bc7 0xf5a3e0c7130a92 0x1d643a546c18d82 0x192436088fd918a)))) (q (q (q (w 0x161c16888ff0c8a 0x23f2360c8e90706 0xe0c2c386c1053e 0xbfc322864911d2) (w 0xe0e16888ff111e 0x170c2e285671681 0x19143248dc28d83 0xb4447f847f08f6)) (q (w 0x23f61cb83830b7a 0x294c4518a1311e1 0x15942b88849176e 0x223c47e88df0b86) (w 0x33aa47ec2ff0706 0x1dd24e0c8b50e02 0x36da4fdc0fd020e 0x14a46ac88b50782))) (q (q (w 0x11fc23d86450c92 0x23142de82d111fe 0x281647e838307ae 0x15945098a5311e1) (w 0xbfc6df88a30b86 0x281446f888f0706 0x1f263e488a29427 0x141459d8ceb05a6)) (q (w 0x28ee38086470c92 0x22d258dc06f0ed5 0x237c5098b2f9476 0x178c47ec8fd140a) (w 0x35464580268bc7 0x40409182d31146 0x22d43808b3b19d6 0x303c1e083e507be))))) (q (q (q (q (w 0xf5c46285930ea6 0x192447e85870bc6 0x223c16888ff0c8a 0xd0c39645e38706) (w 0x134c351895f069a 0x170c2e2891d0ace 0x178c14a82890706 0x228a47ec2ff111e)) (q (w 0x1c54557872d06d6 0x134c351895f1092 0x171448e85670ae2 0xe0c6ac88b50b86) (w 0x231447e82950512 0xbfc44785e3053e 0x1c541b5872c940b 0x134c351895f1427))) (q (q (w 0x170c2e2891d0ace 0xa241c18dbf1146 0xbfc44785e3052a 0x237c5978a0511be) (w 0x2d121c1c8fd140a 0xe5c1e088b50202 0x23141c185870ea6 0xb4447f85e3053e)) (q (w 0xbfc3228649111e 0xe0e11e895e85a3 0x14042f1c02116dd 0x48c1b983790096) (w 0x40c1ec85310a66 0x1daa351c6ff13be 0x48c02585010042 0x40c3d485310a66)))) (q (q (q (w 0xa6437f89df178a 0x1a8e35182ff051a 0x282a447c6371629 0x2adc47f88fd8eb2) (w 0x23a4168888f11ee 0x1a8e35188c505fe 0x12ec47b86370c51 0x6e416882ff0c8a)) (q (w 0xb44df4a058da6 0x2e742f886a7047a 0x184c478864d151e 0x23fc52d88f71852) (w 0x1b4c36b8501140a 0x14cc49281b90856 0x22d4084884f0a62 0x8d443a822b0d46))) (q (q (w 0x1bfc17f82d10c8e 0x12ec44788f68d47 0x23fc38882ff05a2 0x237c47483971ba6) (w 0x36343e549bf8d46 0xccc17189071ade 0xdcc1bc88a31092 0x299446283d306c2)) (q (w 0x192455288ff0b5e 0x1a8c46f88e905a2 0x242c45a49bf937e 0xe5c6e988ff137e) (w 0x282e35188df11d2 0x1f222fec6370bf9 0x3dc18c82d305aa 0x191c32485051462)))))) (q (q (q (q (q (w 0xa641e847c98e02 0x1d641e44b1586ee 0x242447f820d1ba6 0x237c47482350462) (w 0x26fc45a87010d46 0x223c16846a39416 0x26fe2fe82d0911f 0x2d0435482410d49)) (q (w 0x1546c081c90f46 0x1c6430b861504d2 0x12ec33686d10e2e 0x7a437d89bf11ee) (w 0xbfc351830f05a2 0x185402a820a8393 0x2fc42f08a690bde 0x11ec2db420b8dfa))) (q (q (w 0x23fc1cb875308fe 0x1a8c2de86450c92 0x5a43a289e488ff 0x1374424882d00fa) (w 0x1c5e2e28af909a2 0x1d343b1847f0a0a 0x19241cb81c911fe 0x78c23d82310c8a)) (q (w 0x1a8c2de82d10d3a 0x159c4dc41c985fe 0x170c2e2891d17e6 0x17845f88b9d005a) (w 0x23dc61488f10c9a 0xb4446f86ff111e 0x231223fc2ff0d46 0x36fc4518d430e2e)))) (q (q (q (w 0x8c40e4847f0a0a 0x1a8c16881e308f6 0x15b410541c985fe 0x10b4478864d0e56) (w 0x296c47b8c290c26 0x10ac3698a0511fe 0x213c29885330372 0x8d443a822b0212)) (q (w 0xbfc35182d10c8e 0x82e0e488b50e02 0x294c5fc845111ed 0x843e786530bfa) (w 0x159c26987e312be 0x247409181270aca 0x4041d585c30b8a 0xbfc35182d10762))) (q (q (w 0x82c46f81c9116a 0x114616a895c8457 0x82c46f822b1475 0x1a920e4c1c9116a) (w 0x34f4105c487091e 0xe9c1ce83d90532 0x8ae0e482ff0e72 0x257a23dc5a511fd)) (q (w 0x12450d447f851a 0x191e08485fd8096 0xd8447881871375 0xb8c5f28d3f0612) (w 0x1a8e17f82d10666 0xcb238bc7a50f39 0x3dc1bc81d51a46 0x3ac09188490f96))))) (q (q (q (q (w 0x1a8c6d680d501e2 0x1be4168833305c6 0x2d841bc8b6e8d47 0x8432383a107a6) (w 0x22d40848123024e 0x1a8e45186ff0d46 0x7223d1c0d51b3d 0x1d6460747cb8b4a)) (q (w 0x1a8c46287cb11fe 0x237c47481c90b0e 0x11ee47e847a8d47 0x194439584870d49) (w 0x1f2c1ae8d468f97 0x1c442d0859b0e72 0x20b649382ff0392 0xe5c5b6822b1251))) (q (q (w 0x1914324837307a6 0x1a8c46f81c90b0e 0x8ac23d88c48457 0x8ae46f88e90392) (w 0xce41b982010421 0x19c3a88759118a 0x49c1cb88ff0372 0x424493882d0636)) (q (w 0xbc411588b505aa 0x191446f86ff0d46 0x7242c382d103c6 0xed43e441e391d2) (w 0x7242c38dbf116a 0x36fc0f1420183c6 0x8346e987590792 0x8d4118820111fe)))) (q (q (q (w 0x72a100c1e311d2 0x1f2c4af422b8e2e 0xbfc39c83b7075e 0x7242cf85a70e22) (w 0x24845ad88f68463 0xbfc0e485870462 0xbfc388835d0df6 0x8c610088a303c6)) (q (w 0x1d641cb8d431189 0x8c447f820d1ba6 0x23a40f182011146 0x8062cc81c883c7) (w 0x1be4183420d83c6 0x48c16980d50463 0x22d438081011676 0xf7c1cb83e50782))) (q (q (w 0x23fc3a587530ec6 0x1a743228649041a 0x78c2de81c90b0e 0xe743d6423585fe) (w 0x8045b642d1874e 0x161c3228649072e 0x2eaa0f1c1e30392 0x23fc4e086450c92)) (q (w 0x78c6a188c5041a 0x7242c382351146 0x78e32b895e8393 0x1812100c0ef1451) (w 0x1b12106c455089e 0x1b4430b423589f2 0x257a17fc66d0976 0x249446743a7895a)))))))) (q (q (q (q (q (q (q (w 0x11ee2c983c98222 0x29d226cc56d09b1 0x9bc30b4645838e 0x134422e464984d2) (w 0x63c2f0887a8d47 0x1f7c0c587ac8e2f 0x1ac08381248f93 0x12c02a81f6905b)) (q (w 0x12ac35448498866 0xb40fc4875896e 0x1dd4217853490f7 0x1eac36e488f93f6) (w 0x2b6c259867e8f57 0x22d61a583d29147 0x250a2a6c54d0db9 0x23162d0852f0966))) (q (q (w 0x233e29a84b11091 0x1dac46fc06b13bd 0x23c632b872c91d3 0x48a47bc4b11a21) (w 0x1540fa48fd81fa 0x23fe083806b0a6a 0x1cb2490c6ff18b1 0x184c18a495d8e2a)) (q (w 0x26fe15186aa9373 0xbf2170c77305c1 0x23c24e0c36f0326 0x13cc22d48f186ee) (w 0x7ca502c63313cb 0xd9c4ae4a0b8336 0x28ee2f286269453 0x18343204a5b8c5e)))) (q (q (q (w 0x2cbe69b87a894eb 0x23e243dc02510f5 0x25ea52dc8f314b6 0x189a4bdc2ff15a2) (w 0x60411b4ad183be 0xca419583bb077e 0x841a34b458392 0x8401481f8868f)) (q (w 0x1ed631987b496db 0x2e6625484b30d49 0x2e32143c2870f51 0xd0c39f4b8d8e32) (w 0x1a0c57647198e32 0x21744b84bab8c5a 0x1ea2607c1c90782 0xa1a614c2950512))) (q (q (w 0xdac6da42878526 0xe6c1d287a898ab 0x317e1cf87a898b3 0x1caa645c34d0db9) (w 0x2c344764cf78daa 0x34d601c8d3899f3 0x6041934d378c12 0xdec17e4d398306)) (q (w 0x1a0c3a64d3f8312 0x36be538861a9a8f 0x36ce2f286831b65 0x186a6dac3c10e9d) (w 0x9140fc4db78382 0x370e31686009b7f 0x2292086c10d16bd 0x227c45388a11b66))))) (q (q (q (q (w 0x36ce14f86aa96bf 0x370a6e9c1c10865 0x7244874dc38bca 0x8de0e48236921f) (w 0xe224f5c1c913d5 0x7244d643898392 0x28d60e48a34935b 0x275a533c1c914cd)) (q (w 0x72454149d78392 0xc5e0e483169507 0x2a6a4b8c1c912e1 0x7245274a9b8392) (w 0x259e0e48966949f 0x2a8a008c1c90021 0x7245284aa38392 0x5e0e4801694a3))) (q (q (w 0x234200dc1c90035 0x7244d448d18392 0x1d0e0e487429353 0x30323dbc1c90f6d) (w 0x7243f34c0d8392 0x31fe0e48c7e8fcf 0x8824e6c1c91399 0x7244aa42218392)) (q (w 0x35560e48d5492ab 0x36a243bc1c910ed 0x7244fc4da98392 0x7260e489c893f3) (w 0x66a188c3110db9 0xa2435549c9848a 0x32da6ecc6a50d02 0x2a5e17183c1152e)))) (q (q (q (w 0x22bc421838d17a5 0x377e3ad83169bbb 0x1eb26f0c0111025 0x29b43994de3873e) (w 0x2542536c64d1656 0x2e826f2c26d04d2 0x1b543964ba18ede 0x4400d88089bcf)) (q (w 0x6c00b880e9bd3 0x18dc22d4deb8022 0x1d643ab88ea9bdb 0x35de0b78d769bdf) (w 0x37826f8c38b121d 0x243a6f9c01b002e 0x37d62008407056e 0x37de0d0865f0c05))) (q (q (w 0x12426fccc0f15e5 0x6c3f44dfb8106 0x25542024dfd8022 0xeec4aa4dff921e) (w 0x1cca700c4070802 0x1b5417b4e0386e6 0x381e1bc88369c0b 0xc22704ce050e5d)) (q (w 0x32ba705c18302fe 0xd9c1e94e0d8c7e 0x38462ef8b9c9c1f 0x27fe0c089ff0655) (w 0x37d41c3838f1bfd 0x1a40934df58eb2 0xabc15d82369bff 0x32f2709c63f042a)))))) (q (q (q (q (q (w 0x6946d14e158206 0xadc64a4da38dee 0x19c3514c958392 0x385e09485c50d47) (w 0x1b120e4c9710391 0x5c00e4e198d16 0xf5270dc0110036 0x1c4c2a943d59762)) (q (w 0x387631e889e8aa7 0x387e279863f0d8d 0x37a26fec0171bf9 0xeec11b4de9802e) (w 0x388e33886a89c43 0x38961cf828d07ad 0x18dc69786ef1275 0x72e13481ca9277))) (q (q (w 0x204a697c1d7064d 0x352c70f4e27818e 0x86a714c2c50c7e 0x694564863d12aa) (w 0x38861df8e209c57 0x1cf2716c23b07b1 0x91417b4e2f8cea 0x1cf413383d09c63)) (q (w 0x27363ad89cc84cf 0x24ea719c6750d4d 0x30c6cf493b92d6 0x2a0c1558a6692d7) (w 0x29bc3124e359c02 0x181400380409c6f 0x13ac20e845c9c73 0x280c5a283ca9c77)))) (q (q (q (w 0x316c51a4e3d85c6 0x390655f83269c7f 0x38fa721ce2112dd 0x1a1c3124e3f85c6) (w 0x2a163368a849c8b 0x287a723c16907f9 0x104423249fd93fa 0x392e5a88e329c93)) (q (w 0x8da726c6d50e79 0xc1c18182e5033a 0x14c21c4c3891c9f 0x71430b4e51885a) (w 0x19444d04e538ce2 0x15e42c0801a9343 0x1aac25686a69cab 0x39660248a069caf))) (q (q (w 0x181272dc16d1c69 0x27aa72ec65d0836 0x397e533838f0d16 0x1122730c06713bd) (w 0x398e2308465097a 0x3942732c66b0c51 0x108c3024e518b42 0x102a733c63d034e)) (q (w 0x9c40f34e6994d6 0x39b60dc831a9cd7 0x1aa2694c6311a51 0x36f432d4e6f8506) (w 0x25541f48c469b7b 0x39c63b58c5887d3 0x1b22739c4ef0bb9 0xcd472d4e7589da))))) (q (q (q (q (w 0x37d60b68df49cb7 0x36d455e81cf1945 0x328e37286df1552 0x39de0bf81810425) (w 0x39e6217842d1b09 0x340a732c42b1cc9 0xab411b4d038c7a 0xa8c64242ad8572)) (q (w 0x378e1cc8de2990b 0x25ea73dc02305f9 0x25ee382853301ee 0x32da73ec76b1851) (w 0x22aa73fc3270eda 0x1a143144e819a7e 0x3a1634286c69d07 0x3a1e21181ad0c0d))) (q (q (w 0x25d64ba89550431 0x189a744c6910c49 0x10dc7414e379c6e 0x8dc4fc8e889d07) (w 0x3a162728e8493f3 0x3a263418685170d 0x3992663c685198d 0x18b464c4e658372)) (q (w 0x3a2e3488a769933 0xbda101c66f0405 0x157c09c4e8d8312 0x2b7e2d98ade9d1f) (w 0x39726d6c2e31b59 0x18cc7414e5d8c72 0x3a462458bd09d07 0x250a570c70d15c1)))) (q (q (q (w 0x1c340864e938df6 0x3a1e37b8e86821b 0x32a2663c633198d 0x1c2c6db4ca989fe) (w 0x165638185949b6f 0x38fa4ffc18313fd 0xcdc7154e3f866e 0x380619a8e009c57)) (q (w 0x38d24e6c16d1399 0x1c2c7294e35866a 0xe2670583889ca7 0x2b02727cc111c9d) (w 0xc3c4354ac18df2 0x2cfe3868b3e90d7 0x2a5a322c70d0c89 0xcd46514a978662))) (q (q (w 0xfa61fb83e89947 0x191a17fc70305fd 0x1bec68046478e1a 0x223e384888e9a03) (w 0x1b1a72fc7571cbd 0xcba74ac4e50d1a 0x19c22f4e978dd6 0x191c0934e99824e)) (q (w 0x234400d8de09d37 0x37862d888d18b56 0x3a7614c828d0f5d 0x21f274fc3a90e81) (w 0x2c3e0c08185161e 0x3a8637782e913f1 0x3a8e0eb8971064e 0x2f0a752c5ab1831))))))) (q (q (q (q (q (q (w 0x6540024ea78952 0x7324e0c9c105fa 0x10645c141cd8092 0x3aae0b48a829d53) (w 0x2874756c03b0a3d 0xd8c4d24eaf8852 0x60c0c0832a9d63 0x3ad642f88449d67)) (q (w 0xcba75bc85f11e9 0xa145f54eb985a6 0x22c07781589d77 0x1794317899e8117) (w 0x3afe07a85209d7b 0x3b06122823b0d55 0x84c6c88257036d 0x3b0e13982369b23))) (q (q (w 0x3b162f281a71439 0xd961b283750f59 0xdd62cd84ff1685 0xda61b4837b0f59) (w 0xcba1bdc0250be5 0xb5c17c4b4385d2 0x19ac6e48b3e9d8f 0x42467e81091a02)) (q (w 0x90c1a1822a99fb 0x28dc46b82690c8e 0xb544a289270636 0x214a115c1090e1a) (w 0x3a44094a379cca 0xdbc71682fc9b93 0xc6c02a85309c5b 0x22fa732c70d0226)))) (q (q (q (w 0x6c2044ec9948a 0x10a42128481002e 0x10a646f8872884b 0x2a7a765ca45112d) (w 0x24747534a9f8856 0x39b616a8e6c9d4f 0x3b3623784730b6d 0x14ca767c11b065d)) (q (w 0x3b4e2cd8ed189fe 0x206a1fdc50107f5 0x5a76ac29f0546 0x2e12249c4930982) (w 0x35428f41138226 0x22146a482fc970b 0x1ebc0a14d49831e 0xbf416c8bd08287))) (q (q (w 0x3b6670a884a9daf 0x251a76dc19318a1 0x1bc41934edd85aa 0xb1419b83fe9dbf) (w 0x3b8e08489ec9dc3 0x2182772c0df0251 0x16ac66548618822 0x1d442c38b529dcf)) (q (w 0x3bae1e18cd29dd3 0x3baa23ac1c108e9 0x138c2e946938d26 0x3bb634b87509dd7) (w 0x174a777c0c701e9 0x1c2423a4ef189d6 0x3bce34d86c488eb 0xee277ac4810819))))) (q (q (q (q (w 0x70438b43b9866a 0x3bde2088d308e2f 0x361a77cc3971531 0x15bc2e34d8786ca) (w 0xe7c14283d68adf 0x17845f94d879b0e 0x26f637f89bc9df7 0x360a742c6331d09)) (q (w 0xad411b4efd8832 0x7e40e681f2856b 0x2b4c33681ea839b 0x3c065818ca69dff) (w 0x25ee25d86d312f5 0xbfa608cc1110a9 0xa646f142ff8372 0x15ba781c3d907a6))) (q (q (w 0x3b5c442456f89ae 0x2d7276bc18f1632 0x1bc4fd4b5d83ba 0x2d260378b489e0b) (w 0x3c1e337842d126d 0x32a24dec9bd0b89 0x16444de4f098dfe 0x3c2e33586c2937b)) (q (w 0x19f639d826f0cf9 0x35c035888f1a21 0x27ec29a8123024e 0x14b474c473b9692) (w 0x77c31449fb8856 0x170c2b48b409d33 0xedc3a04f0d8b8a 0x3c0e1b28f028e83)))) (q (q (q (w 0x3c3e07080d90ee9 0x1e82056c0ad07b1 0x107c22f4f118fb6 0x1ec3fd4f138c7a) (w 0x6541bd4f1580ee 0x18f44cf437b9442 0x3c6601685ee9e2f 0x3c6e01180250bed)) (q (w 0x4a278ec0110819 0xeec6234e7b9cf6 0x23f43b94f1f92ea 0xf641ce89a510e6) (w 0x37c740439d87a6 0x2c1658284de9d03 0x3c86232805b08b5 0xc4668087370621))) (q (q (w 0x1cde27284ed0021 0x3406083842f0a61 0x3c0a53ec50114f9 0xc1a781c12310e6) (w 0x5ac1794f238f46 0x3c962d2897a85e7 0x2cfc40b87390a61 0x16c47524f278212)) (q (w 0x3ca648188b29d4b 0x21ca50ac3bb1429 0x3cae0918d8704ca 0xf641eb826906c9) (w 0x31121b2c12310e6 0x359a622c6ed0c6e 0x16bc29e4d6783ae 0x188c4e882369e5b)))))) (q (q (q (q (q (w 0x1b9c38d871d1802 0x1d5c3418c7f0e9a 0x1ba479649d18782 0x18dc3134c0194ca) (w 0x1d243144f2f8876 0x16bc5ad4749982a 0x3cc60798ac4982b 0x492799c5050a79)) (q (w 0x1a145764f3581ee 0x3cde371853c95db 0x14ba0ddc1bb037d 0x6fe62984ab0dae) (w 0x1894311806303c1 0x3ce659e88ac83c3 0x11b407c80ff0ee9 0x25ba79eca211e77))) (q (q (w 0x614379496f866a 0x18c1974f3f8306 0x388404d82369e83 0x3d0e06f8d0a8137) (w 0x14f27a2c5ab1b69 0x1c408f4f47886a 0x3d2e2d68eea9e93 0x10327a3c5ad1e8d)) (q (w 0x3d1c6198d8d184a 0x30ce2d684e3086a 0x2812717c3b71c5d 0x30646f584090442) (w 0x37ae00b801b0022 0x3d3629e86ed0c55 0x251e16a870b128d 0x339a6b9c2d51ae5)))) (q (q (q (w 0xed42934ce78b5a 0x1a3c22086229e9f 0x45c08a84089ea3 0x24d61bf89349ea7) (w 0x35fe329864d1afd 0x3d5609380210245 0x3d5e0448bef0f51 0x3d6620f863913f5)) (q (w 0x3d6e27b82c10175 0x16127aec16f0171 0x1be428f85230aae 0x10942be851c8aaf) (w 0x3a361be8e8c9ebf 0x3d8637286f119d9 0x7cc243824312bd 0xa7c5d04f638d56))) (q (q (w 0x3d8c14a895f0ae6 0x14dc7538c969ec7 0x3a9e37f85931952 0x49c024804b0c31) (w 0xa345e14c05980a 0x454069428b8516 0x358a7b2c50d05d6 0x3d5409382db0092)) (q (w 0x2d846208319062a 0x103429e4f678e02 0x5d400e4f698816 0x30327b5c5650ae2) (w 0x32dc2028f6d85d2 0x1c5438989a09edf 0x3dce0cf82109ee3 0x3dd60b68a670801))))) (q (q (q (q (w 0x393a7bbc0c70235 0x189a7bcc337146a 0x219421d8181030a 0x16d42d98df29ef7) (w 0x39de1628e769efb 0x8ec21887d90f51 0x3dfe5f88ad31732 0x62c5f8824103e5)) (q (w 0x6140c0862a9f03 0x3e1637c830a9f07 0x3e0a7c3c29f18f1 0x15943994f838876) (w 0x3e2620885ed0a3e 0x3e2e2d985b50901 0x6140bf8639133d 0x15f427184809f1b))) (q (q (w 0x3e3e2eb85db0aee 0x1204543c57d150d 0x1d647c785b10b56 0x342450688169f1f) (w 0x164c6ab4a0d8cda 0x89c60788090206 0x3c00c8015072e 0x215460b8f849f23)) (q (w 0xf4c6a18d0706c2 0x5fc00a81831f22 0x5fc51e4f91872e 0x28f63018667030a) (w 0xc227c9cbe105a1 0x5fc00a8183182e 0x5fc1138a3c9f2b 0x305c1854a3d830a)))) (q (q (q (w 0x257c5098f9790aa 0x1cac1b085710ada 0x5fc00a81830e5a 0x185c62586149f33) (w 0x15c4609830a9897 0x5fc0c187330df2 0x1ebc5fa4c1381aa 0xac399895d0ada)) (q (w 0xf642f582630532 0x3c60987f307a6 0x2fd632680150032 0x21545fa83611f09) (w 0x2fd606a817f0306 0xb3659582cd0bed 0xb3417a8f890bd5 0xb3606a864d17ea))) (q (q (w 0x11b45fac5671841 0x2f2c27e8905111e 0x192c3338483093e 0x107c432880f0c12) (w 0x3644998ebd0dea 0x3c00c822701c2 0x3540c2817f002a 0x3e443b1874c920b)) (q (w 0x1a5c41a887d071a 0x11bc2b8870f0e22 0x192c33387330e5a 0x24cc20f88650c12) (w 0x16f41168185044e 0xc2c1b08a3d0c5e 0x304e0bf81830dee 0xb34436890510aa))))))))) (q (q (q (q (q (q (q (q (w 0x2192166c69d01aa 0x294c2698b410e76 0x127c2e386d30e26 0x192c33385710e56) (w 0x107c6098609182e 0x18f440787e90dfa 0x1a7437b8a3d0c5e 0x3c0c2817f044e)) (q (w 0xbe239dc0150032 0x3e62482c6d50e4e 0x1a9435384d30512 0x159c482835d0406) (w 0x294c509886518d6 0x192c3338483093e 0x107c40787e90c12 0x1a7475e86f51e2e))) (q (q (w 0xb340c2817f044e 0x64007873b1026 0x9a39dc86d002a 0x1fa442f88551b3e) (w 0xb3439d864d0bd2 0x28f600a8019001e 0x6440483331315 0x204a609c015001e)) (q (w 0x2024609832f1bb6 0x3c6c6428d7d01f6 0x48c09480f7008e 0x1cec32681810306) (w 0x5400c800f059a 0x1eb2609ca3d03d2 0x17840c9836b1ca6 0x2024407894511ae)))) (q (q (q (w 0xcdc19a86371026 0xb0c3be8211042a 0x6040bf881900e6 0x64007873b059a) (w 0x217451e81e9002a 0x2d8a3bec0671826 0x159c5b24a3d859a 0x136464385c50d4a)) (q (w 0x11c3ba877d09ba 0x1cec3268a3d0246 0x1df61668129059a 0x19343be8f1b0251) (w 0x234a166c2cd0e76 0x147a39dc195148e 0x16bc518477d8afe 0x28f62bf80f491a7))) (q (q (w 0x304418480f10725 0x8cc0bf8183044e 0xde47cb4a4790aa 0x540c1836106e6) (w 0x294c4364b6382fe 0x2d963978565151e 0x21f440483311551 0x60c00c86fb0e02)) (q (w 0x304e0c08015001e 0x141479f870f16c9 0x30861b08b658df2 0x21f4642c58715e9) (w 0x376e36987110a66 0x1cb4436864b1b81 0x20240848ddb151e 0x6140bf83ef0662))))) (q (q (q (q (w 0x1be4610886506c2 0x89c11983931826 0xe4e00a8019001e 0x60c1c987a30611) (w 0x1be4610886502fe 0xe4c3d1830a8727 0xe4e0bf81830df2 0x5fc0c180d51f09)) (q (w 0xbc437c8c1087df 0xcc459e88089823 0x200c61083ef1822 0x5400c800f0726) (w 0x30462088c7c87df 0xfbc3f9837916c9 0x5400e83931006 0xcba1c9c00f0032))) (q (q (w 0xf4c40480f7072e 0x6040c189030246 0xfbe00a8019001e 0x20225b2c57f176d) (w 0xe343f98c139206 0x1be4078830b06c2 0x3c00c817f0306 0x1fa2610c393002a)) (q (w 0x1fcc610833316ae 0xd8409d8f95071a 0x60c37c80f10616 0x54007801902fe) (w 0xdcc60943938726 0x304e0078019002a 0x304c0c18d231d9d 0xe4c40987f306e6)))) (q (q (q (w 0x14a400c8181001e 0x2afc7674c13802a 0x21f429481810306 0x202255fc0150032) (w 0x5443e8abf14fe 0x3e3a55fc00f0032 0x21a46098abf02da 0x15dc2404abf859a)) (q (w 0x385400e4c138afa 0x3c1c98813157e 0xbca55fc0150032 0x206406f88350afe) (w 0x21a42d7899d07de 0x200c3f98373059a 0x541c98813157e 0x1d42179c019001e))) (q (q (w 0x3d1c34b81190782 0x8b400a801916b6 0x1d642d78a310a0a 0x3c55f88030d3a) (w 0x21a417980150032 0x15dc0bb42f3859a 0x1bd479f872107df 0x21a417982330a0a)) (q (w 0x5455f8803059a 0x3dfa119c00f0032 0x216c53483b700aa 0x3e0c407866d1a12) (w 0x284c1168ccf0d32 0x5b450f85650c9a 0x1fbc547837f106a 0x2afc40186fb0466)))))) (q (q (q (q (q (w 0x1a74179887d0e22 0x5400783931026 0x8ce16688690032 0xbcc43e8bed0fe5) (w 0x3c11983931026 0x3cb2119c0150032 0xb36119840d0816 0xbce29e8d7108b9)) (q (w 0x147a1c9c6510e55 0x2afe2b2885b942e 0x3dc11984090b86 0x102c29e85410b0e) (w 0x3d9a610cd83081a 0x2022667c2990202 0x9ec34c4dc1876a 0x2c6a6edc6270c46))) (q (q (w 0xb6416b8c2900d6 0x63c6c789c703ea 0x15ac0ba8e1a9637 0x2a3c6cd85651ec6) (w 0xedc388864d143e 0x11f42048813075e 0x75c3f481b908e2 0x376c31787ef1b82)) (q (w 0x8cc20584770e6a 0x5d637d869d081e 0x147c22e85c90b71 0x7d406a806716b6) (w 0x11f40ba818f1636 0x376c31787ef0812 0x8cc20584770e6a 0x1fa40dc869d081e)))) (q (q (q (w 0x3a4a0bacdc103ae 0x19ac206853d0b0e 0x8cc20581750c56 0x3dc18e4175881e) (w 0x2c6e3888a1e8b93 0x102c74985871e65 0x5d4407866d0466 0x370637c851c82eb)) (q (w 0x102c55285870a79 0x5d60ba8233081a 0x3dc093806705e5 0x1fe42d78c209d9f) (w 0x11c423b847d02ea 0x3b3c2a041758466 0x102c0ba853c9843 0x2a520bac233081a))) (q (q (w 0x3d466d4a9581aa 0x8cc20681770afe 0x217c06a877c9d9f 0xdfc70d864d0812) (w 0xbc476787ef163a 0x8cc23b847d08e2 0x3b3e326885e8efb 0x147c37a80d50fde)) (q (w 0x8cc20684090a3a 0x360c0ba80871856 0x11f423884770efa 0x280422f477d8466) (w 0x373c22f4a0189f6 0x102434e8a0100fa 0x21c6c187e90816 0x11f4238847702ea))))) (q (q (q (q (w 0x3f46be4a018466 0x1bfc0948123180a 0x203c39d80a70bc2 0x1df43f48a010c6e) (w 0x11dc0ba80870c9a 0x1cee119847d08e2 0xa3c14d858f12bd 0x136435585c50ace)) (q (w 0x3812147c4dd190e 0xa6e1ae837d0326 0x360c147873b1031 0x5d4043864d1426) (w 0x8cc23e847108ee 0x5d46cf8086851f 0x8cc23e847108ee 0x1d64651473b81aa))) (q (q (w 0x102439d851e9403 0xdfc399473b8466 0x30ae2b2857f003a 0x2cac39982f5051d) (w 0x1bd43f7864d1856 0x13ea615c73b0aca 0x13ee22d846100fa 0x13ec31e828f0fdd)) (q (w 0x11dc20584090d3a 0x1df43f4823308e2 0x10242918a3d01aa 0x30ac39d82f1081a) (w 0x305c292428f8466 0x13ee37c85650ae2 0x103420487a30a45 0x11c423b8175010e)))) (q (q (q (w 0x1bca0bac23308fa 0x1be40ba473b85c6 0x289a0bac28f1026 0x257a147c37f01be) (w 0x15ac1b683811c96 0x1f04297477d8ae6 0x16b46794a3d89fe 0x328e2d48cf29857)) (q (w 0x373e36586d30a69 0x1f1609387c50251 0x117a488c9111359 0x95c24b81af0066) (w 0x1cb278bc9ad0c02 0x3c6e3d789a10702 0x2e563ad84f91729 0xe041498dbf0e59))) (q (q (w 0x2b7402f8aa88527 0x2a3a6dfc2e30662 0x1c444e58d9b0efa 0x3643b4477d8c9a) (w 0x178432483d49e7f 0x4344938b6e87ab 0x7c411d820e821b 0xf641e9834d15fa)) (q (w 0xd362f0800307aa 0x7b46d9867f14d1 0x20343c9877f032e 0x1dbc4af87250e22) (w 0xe1a480030f5e 0x312400187250be1 0x1b742a7834d0646 0x49c09180d90186))))))) (q (q (q (q (q (q (w 0x289458c40038bc2 0xd265868af88187 0x2bb21a6c56d0b8d 0x13946bd454f8882) (w 0x35d2392c8771d12 0x2bb6112824b04ae 0x335a57ec03f1d59 0x130c0594d75883e)) (q (w 0x299a261c1690176 0x35d466d42b18562 0x3a2636a8a8e9aeb 0x347a756c0d9140d) (w 0xba411b4f6385aa 0x37c4a24f7f968a 0x24044dd88f49f07 0x3e3e2be89ac9f0b))) (q (q (w 0x252c2bb8f47170d 0x2ee40914f918a0a 0xdfc4264bb99c2e 0x22e43a287f901d2) (w 0x35428282fd128a 0x1fe421e8bb89c2f 0x23b470b88a701d6 0x107c37a81871f22)) (q (w 0x24cc01d80d514a6 0x155426284249773 0x385e2828c350a82 0x3e4631184c90a79) (w 0x149c18d826918a1 0x2e6e08a8b9a9f2b 0x42736c7011cd9 0x302a7cbc5830af6)))) (q (q (q (w 0x14f457e8c0b8b0e 0x9c0da843b0a0a 0x29727ccc8930a52 0x15dc0084a5d8882) (w 0x3e7657e857d1f37 0x3dc2828a1719d9 0x306c5c34f9f8df2 0x29747ce81b51f3e)) (q (w 0x3e662828f9911da 0x285c291841112e5 0x14140c381b50df2 0x3e6447d80f711ea) (w 0x3e647a38f9c9f33 0x130c4184f998a0a 0x160c2bd8b8713da 0xdfc1b9884d1192))) (q (q (w 0x92c2b280f71c12 0x224c0c388a70362 0x1f8457e803315ee 0x6c67cc88ed1126) (w 0x6c4261c0270369 0x224c2948f9911da 0x2bde4b988fa8363 0x2ee444985290985)) (q (w 0x21341bf8e088987 0x15542628b870b06 0x2bf42b285410a7e 0x1f844538505030e) (w 0x2ee40d888930986 0x3e742d6853e8987 0x16b422147e18a0a 0x15dc0758b870ff2))))) (q (q (q (q (w 0x1be46e085230afa 0x110e28287e1036a 0x1f8643e8c3515ed 0x16b42d4894b10ed) (w 0x23d428281870fc2 0xfc0da86f90822 0x6c426188ed0886 0x155429f41b19772)) (q (w 0x61c4a08af68887 0x130e20888f50a0a 0x11bc23985b90a7d 0x55c7c1884c8b73) (w 0x22e40c38c690fc3 0x30d601f887d1ea6 0x3342af8cf30ff1 0x94c12a8c350fc2))) (q (q (w 0x145c45381b70452 0x3d4c45c81870df2 0x1f86282803f10fa 0x23d42aa8b5b15ed) (w 0x23d40c38af6986b 0x118c0fe86289f07 0x2d6c31b84bf0992 0x30d411088771f06)) (q (w 0x130c20c87e10a42 0x1044282818710fa 0x2ee4261403f807e 0x130e57b88f483fb) (w 0x7f407b8a17007d 0x147a01fc1b11772 0x4a407b80d50886 0x13942768b87024e)))) (q (q (q (w 0x35ea0fec50508b6 0x309a221c2251302 0x110c0db87e18df2 0x1fe40fe843b08a6) (w 0x1414033803300ee 0x3a442e341fd8c7e 0xcd445c8945038e 0x92c57682190ec2)) (q (w 0x2f43f088a7036e 0x23b447d81870ff2 0xda442644438372 0x15942bd87d11c12) (w 0x68c57e8415114e 0x12341368443003e 0x17cc2f88619126e 0x23ec6c98b870bc2))) (q (q (w 0x10ec21e84d109da 0x1194693842b086a 0x61c31f81fd08c2 0x6c401f88f50a0a) (w 0x159461f41fd9772 0xda6480818715fa 0x1fe437088670a45 0x118425f80771bb6)) (q (w 0x10ec5ad86371bda 0x2dfc48044438a0a 0xda422188fb08a7 0xfc47a818703fa) (w 0x39ca01fcbb90362 0x9041ec41b18afa 0xe5c29341fd848e 0x25940ea87f886d3)))))) (q (q (q (q (q (w 0x1be443e8e3f064e 0x6740d18e2105c6 0x3242221c33110fa 0x296425fcd9f01aa) (w 0x110c19882e30df2 0x1fe2221c03f11c6 0x367c06a8d1315ca 0x110c0d581ad1c42)) (q (w 0x238c19882e310fa 0x31ac4764443807e 0x34bc06787f890ef 0xcd46a98e2100c2) (w 0x542572c87d0342 0x2ca0a8c0c7019a 0x5443fc805700ba 0x92c12a883102d2))) (q (q (w 0x2b9444981af13da 0x229c07b8e15109a 0x37c1bf82fc8167 0xff40fd83e895db) (w 0x7ee19a8e211c6a 0x20c426c8e790a6d 0x7ec0b6816911da 0x6dc0d780b311f6)) (q (w 0x61c576884d10fa 0x2ce37f88a71952 0x1dac2e284a90fc5 0x1a458684d90a6e) (w 0x5a409388ed1062 0x238c37f8ca902da 0x5642ad813887d3 0x9541f4890d02a2)))) (q (q (q (w 0x213407b80b30452 0x3540c388e315da 0x229c4f880e101b2 0x10bc74840b394b2) (w 0x34bc47d84c31c12 0xb4c17e81a7066a 0x4e60c382f705b2 0x5467048d4d0e59)) (q (w 0x4e444988ff0eea 0xb6449285350962 0x61c17b86d50db6 0x229c07b88e30dfe) (w 0x2cc1298e2106c2 0xfc00f887d0886 0x223c25881508273 0xb6449280e10a6a))) (q (q (w 0xbdc17e86d50db6 0x2b9447d81518dfe 0x94c09c81b7035e 0x110c45380b306c2) (w 0xfc471818701ee 0x171467781668167 0x2c341cb88310206 0xb1447183ff1d56)) (q (w 0xcd443e89cd11da 0x3d5473c88fa8273 0x14dc53e891d03ae 0x2c3419681031952) (w 0xfa619a88e307d6 0x59c25480ab1785 0x14dc09385c5123a 0xe5c0818ca90b26))))) (q (q (q (q (w 0x23b409c83e907fa 0x21f434e82c5139a 0x20c2055c33511c6 0x38d40b48b0d13c6) (w 0x240443e85bd0eba 0x56412a81fa8273 0x1fe4169896083f7 0x35401d80e905f6)) (q (w 0x23b42bf816d03f6 0x213443e80ab0272 0x238c45386ff15da 0x299a055c335030e) (w 0xcd405582531c86 0x229c576884d10fa 0x4740a840ab830e 0x26c0dc88fb03ea))) (q (q (w 0xbf471082d3065e 0xd84129838705ee 0x229c576884d10fa 0x27b204dc893030e) (w 0x5a4418811d8206 0x15942bf88768273 0x6bc01d81fb82b2 0x4e40fd43879a6a)) (q (w 0x7ee0c38aed109a 0x2ea1f4cd0b1125 0x2c3403388ed09ea 0x20c40818925024a) (w 0x7ec06a82fb07d2 0x26c09c83870496 0x213405588931a6a 0x238c0c388a715da)))) (q (q (q (w 0x48c06a8e3c8137 0x238c19886f90206 0x26e01f80b30136 0xcdc0e88a171c9d) (w 0x2ce67c8a7c8157 0x1bfc4268b6f02da 0x114a09cc03f11c6 0x4e406b8a07131a)) (q (w 0xff40938f5500ce 0xb4c12f82ab0636 0x48c06a83071c9e 0x42437f81870156) (w 0x26c45c803f11c6 0x69447a82f103d2 0x1be44b287f90086 0x3c8a055c1a3066e))) (q (q (w 0x42437f831905a6 0x238c05583970df2 0xcdc04d88b9007e 0x4e62468bd08157) (w 0x5ec47d84c317e2 0x49c06b80670c8e 0x23d408481870246 0xcdc7c2803f11c6)) (q (w 0x28d41c6884d06c2 0x22e40d280ab10fa 0x1f82055c1870136 0x3a6c50341fb8a12) (w 0x3841be836b18a2 0x25144db826901b2 0x229c16a89270636 0x1bfc0c381e90156)))))))) (q (q (q (q (q (q (w 0x22e401f88e30212 0xdac0dd40ab8136 0x26dc74680d901c2 0x92e16a831b128a) (w 0x42437f8187114e 0x1d422f43879126 0x3ac6894075887e 0x1bc403867e87d3)) (q (w 0x7cc0fa8d8b17ce 0x11d40e0842d15c2 0x1d21f5c1090dfe 0x27b4418407589ee) (w 0xfac47d807580ea 0x107c1f487f90086 0x4240c381ad0c72 0x1d21f4c69d11c6))) (q (q (w 0x12c446640758c66 0x114e29985350887 0x1c9436b86550a8e 0x104420c85f30bee) (w 0x2c02181b300ea 0x183447a8893030e 0x44c22940758c66 0x1b6436b86550a8e)) (q (w 0x10642f985f70e4a 0x18340c3841118de 0x7ec3fc41138c66 0x2b5c41841a98352) (w 0x6a40d9803313da 0x1bfc31980750226 0xe1c1f488f50212 0xfaa03ac89311c6)))) (q (q (q (w 0x23d403a88fb17ee 0xe1c449818707d2 0x1cca03ac69d11c6 0x137a0d4c3810ca6) (w 0x1a9c35486511b4e 0x1f6440587ed0d02 0x7bc25888490fb6 0x2b8413485350382)) (q (w 0x2dbc0868a7d0a02 0xfa6037806b0212 0x336c20885f311e9 0x114e27e86d70a46) (w 0x118c688841f14e9 0x14d421584b108ba 0x156e27a84530a66 0x35c2ad8cc111d9))) (q (q (w 0x1bc09180d507d2 0x20c467d806700d6 0x1be403a8901162e 0x2ac449838705e2) (w 0x61c04d88b90212 0x1d601f88e30dfe 0x238c03a847b1191 0x44c47a409b807e)) (q (w 0xfac47d8a05083e 0x42437f81870d3a 0xd941f440ab83d2 0x2c5c14f81f903e6) (w 0x23fc21580ab1202 0x26c47684530a6a 0x1d4464824b01aa 0x1be40c386ff0212))))) (q (q (q (q (w 0xfc47181e9070e 0xfc47181090246 0x1b440d28b928157 0x61c4db872d114e) (w 0x1e7474d81ca8227 0xe7c1cc831b0f4a 0xd9637f81090632 0x1f7c4af8de31881)) (q (w 0x17d43e0848b06ee 0x69447a8cf70e5a 0x224c0c38f63114e 0xb6c36c86d50156) (w 0x249436d85350962 0xfc47186ff0212 0x1b0a1c3c0751192 0x10446938d4b0412))) (q (q (w 0x18fc279860d0986 0x193432b890106ca 0x229c0d288f50c96 0x238c03a88c91ec6) (w 0x2ac4498187007e 0xd92104c09b11da 0x8240898bf106ee 0x3d8c45381a511ea)) (q (w 0xfc47180751192 0x44e0558893030e 0x10ac480863f13c9 0x17cc29a864d0822) (w 0x44c36c86db070e 0x69447a809b11da 0x2ac4498f63114e 0x238c37f81870212)))) (q (q (q (w 0x26e03a88c9007e 0x2aec3fc85090a45 0x13cc693845b00ee 0x2ae31f86f910fa) (w 0xf643db83791099 0x44e43e8283055e 0x1b242688b0d0b89 0x2ac47687610226)) (q (w 0x229c19988c90c7e 0xb4c2f980ab8822 0x61c45381a30db2 0x41c6ff82a68227) (w 0x1eb43d287730f66 0x8261ec83d304c6 0xb6416b82fd01c2 0x61c449811306e6))) (q (q (w 0x44e48088c911c6 0xf32157c3731dad 0x8fc20a82690696 0x1d921b2c1f307a2) (w 0x10543e6876f05be 0x1bfc47f8bd905bf 0x1b6c0c3803f11c6 0x1b642f98365050a)) (q (w 0xd960c380751192 0x26943e287d11769 0x29f43ea88ce870f 0xb843e681bd01fa) (w 0x7cc11f841505be 0xd941b38379070e 0x44c2f988ff055e 0x61c32686570caa)))))) (q (q (q (q (q (w 0x232401f88e30dfe 0x1b6404d88b900ea 0x1dca089c64b0db6 0xd2c13487ad12d6) (w 0x7e40f9806f07ae 0x6f636d818711fe 0x1ff43b783671169 0x44c03a88c90cb6)) (q (w 0x29f44fd8534855f 0x107c27b863901fa 0x1cbc3d483730f4e 0x2404157848f17de) (w 0xa7414f82851062 0xfc47186ff037a 0x1b5404d80751192 0x7f408988f50db6))) (q (q (w 0x2492157c0751192 0x1eb43b981071602 0x7f41ec83d304c6 0xbf470480e1091e) (w 0x229c1b982d905ae 0x23d41578893034a 0xfc47181870226 0x1e9a083c0751192)) (q (w 0x6f414287a912d6 0x1be40788be51126 0xd9c1bc88a7109a 0x1cb4633836106ee) (w 0x238c37f86d5020e 0x22e403a88c9007e 0x6ac64f41078136 0xde442680f117ca)))) (q (q (q (w 0x229c37c88b906c2 0x1dba089c1871a3e 0x10541eb87cd04d2 0x8fc23481f30bee) (w 0x1cac2b2811311ea 0x2f94449836706ee 0xd841bc884d01e2 0x229c37c809b1172)) (q (w 0x23240c381071a3e 0x15fc686411380ea 0x2e4c63588ed037b 0x3c408986d10e4e) (w 0x347c4538379109a 0x1d44648187020e 0x23241ec803f11c6 0x2c8c5f2411380ea))) (q (q (w 0x2ca157c6f90f46 0x1eb47ad877302d6 0x1ac03882691062 0x7e40f9890100ce) (w 0x95447a864d047e 0x224c47186ff0356 0x15fc64f40b3830e 0x23b43948c6a85bf)) (q (w 0x22e415782df07b2 0xf641b380b285c3 0xabc1eb82e103fa 0x238c521884d1172) (w 0x44c521884d01e2 0x41c68f88a70136 0xfc03a88c9030e 0x170c25584e08167))))) (q (q (q (q (w 0x5ac0ac41138b8e 0x195408988ed0afe 0x3c40d5825511ea 0x122408942af9062) (w 0xabc16f88ed0b8e 0xa7c4d287e501e2 0x1ca45f28893053a 0x26c45c836106ce)) (q (w 0x347c45380f10df2 0x1d44648187020e 0x32a446642af8166 0x12c447a80030caa) (w 0x29f428085351eb2 0x1bc081812316de 0x240427b89df00d6 0x347c14e829f1062))) (q (q (w 0x1bfc0598187020e 0x1d4464803f11c6 0x2ac26140038276 0x6940d18d671f0a) (w 0xf4c1cb80031126 0x41c68f88a705c6 0xfc03a88c9030e 0xabc325809b1172)) (q (w 0x15fc0b585d48007 0x13dc47685870157 0x1bc5b78ea714fa 0x24044ef8d9f00d6) (w 0x224c14e829f1062 0x23240c381071a3e 0xfc47186ff00ea 0x5ea157c13b0166)))) (q (q (q (w 0x3e144ef88fb00ce 0x23d43db836117e2 0xabc0d2833317ca 0x1be443e80f10006) (w 0x41c68f88a705c6 0x238c03a88c9030e 0xe04d88b9007e 0x3e1434e80af0411)) (q (w 0x61c0f481a511ea 0x1ac43989a48137 0x3d5406b809b1126 0x40c4ef8bc51b3e) (w 0x2cc001884d06f2 0x23240838d1f114e 0xfc471818700ea 0xfe1bc8a328007))) (q (q (w 0x84a03ac5a91a49 0x281204dc337058a 0x15ec29040b38876 0x5ee3688cf4820f) (w 0x399c23284eb135d 0x3ac29042af8846 0x102a16fc6f90a12 0x2ff2170c03b0192)) (q (w 0x198473a434b8eaa 0x197431d86c886cb 0xf363d1851e870f 0x3d21f4c57d0832) (w 0x15f46d5851f10ce 0x19c5d243eb8832 0x8a7 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17047003262),(2,18135842856281024290144260),(3,16108069005),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,1026920227353051177),(30,134155184259205),(31,35736879603729),(38,127556637491281),(40,515045322516465967765447049350),(41,531481387455406087),(50,59848580340445931772117127),(58,123709756727446),(67,981902380337037398),(68,6174548013),(69,8117414157133615865989),(73,66498484113164671900614789),(77,72846340790325854235574436),(78,26941189210134),(85,1013431975908974737),(86,364827307971584009),(87,6778396717),(89,1085494518890553540),(97,454914143926263849),(114,8523358267),(115,1148550411231920335),(131,1098998719695790228),(134,26296424220596698611761156),(137,12396716474023572766736),(142,5838807057),(150,2878034374362090676251),(156,490930293943975942),(161,33854018585804027250196524),(162,9408924972110560551080),(168,3800421125340654764054),(169,66498963579883003948712076),(173,1026940575633997924),(174,6375858196),(177,101167217836179),(186,80273342496881),(187,15369732306),(188,120960373399685),(189,67626743660605),(190,1040457422433869993),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(212,62128581353501),(215,810742502202318980),(216,1153054010859167904),(217,1026915284316102788),(218,1026919682362613892),(219,1026919682631049348),(221,17531453724441157293981700),(222,125909182161044),(223,4353895519991265615942),(228,77075810226505036154028182),(229,10847144917140509089798),(230,88859811120687052333850660),(233,9408924972660719100111),(240,71939646596776408078729384),(241,32946955232168386857746478),(242,1035923583082487942),(243,1035927981531652230),(245,4058770141607484596265),(253,13154820243),(254,7315398701),(255,9445818464106941382765),(256,125908846616709),(257,34156250045217882449068076),(259,8523710524),(260,2271845296823081182909464154619908),(261,62129789706317),(262,1062975419496824969),(263,17531343052985563626119172),(271,9002961468658854166676),(272,8043748802220791185540),(273,220455974060076),(277,3763527634444456624148),(280,846777897163571348),(281,1335409),(282,77380144857966263972266129),(283,102266259734690),(287,55528558764037),(293,4353679328514769453078),(304,62127776063527),(306,3691323399),(307,60814756975272601977334515503026651196),(314,5192891141994123632034088530215056),(319,131957436235919),(323,1783457341564592145),(325,27203819665191654117482543),(327,6174449693),(329,4501208238510296932360),(331,2271852729299684337512623165022254),(333,62129185398829),(340,8523620381),(342,837766848812695697),(343,594281345004142377285257855109),(344,7121294490099111927953),(346,8892168410377017901201),(357,201764276387884),(358,77077323003619972412899441),(360,1819524072808636460),(367,14765432979),(368,7342610376390283010182),(374,9408938480159858057363),(375,837769598330101906),(377,7933045816481660600417),(383,752170964343382110),(385,846777897163456660),(390,855785096552554646),(392,2576158206762109522713974751420438),(393,15503909014),(394,34088551759894),(395,77380144655275140729553056),(398,1122326),(401,55531914371117),(419,22542538678277),(420,139652338819101),(421,77077913376038260135559344),(422,6510215245),(425,67624126308374),(427,8523422683936004055175),(429,1099002567986733211),(430,67077793030189),(434,9445818460806594298029),(436,860252403705225238),(442,572007736318550042),(445,55531914305541),(449,27203708975711765798461486),(451,77380144817418472820965545),(452,73751264213558706180432020),(457,67077793349709),(462,314463066513410176110745927684),(467,33551012273072582468943916),(476,77380661164111953510400169),(484,51682885509175),(485,628947291516348159281778049172),(486,14765555799),(490,4353895527686773112879),(500,15101173847),(501,68010010390136021908357276),(503,125909182669010),(505,14966317111),(509,531476438915145747),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(530,125908712800453),(532,1824005680592560149),(545,3763563682484472832006),(548,1035945575865442438),(552,12818243637),(553,1220745),(564,55531578957860),(565,35667333523754324494532645),(566,224306412503116),(568,923326993851793540),(570,463918595073040425),(571,932334193106534532),(573,53332152950839),(574,986377388634980484),(575,279801652587471656092023791660),(576,119860593524899),(585,1076480171736342663),(590,7564052382712138514580),(604,38387453479846891496267846),(605,572024230469492830),(607,604183654732200676539210170455),(614,50581092057133),(620,6510190609),(637,7748515315999771992157),(641,3320801288470640820242),(655,14765555860),(659,531458844581601302),(664,51682885550102),(667,6510272582),(678,4353873005292334759986),(679,8892375605650516533455),(680,77077913330981370322133154),(681,423388948615282714),(683,8265060187110150209684),(688,134155116699796),(695,62128917159965),(714,572024229798355023),(732,9371954913972577738902),(735,14899929111),(740,1237129),(748,9445746397715199426717),(753,1918587496001439866886),(755,15436906723),(757,59380406452284),(764,70124486732196270763475077),(765,1044958821762605192),(766,4353823444801081647111),(767,67076987953229),(770,1062977070777794724),(773,1071984270166614182),(782,576949881706115761722038304918),(784,131404995559591),(801,855785096552529959),(802,56630687752199),(803,47832446869511),(804,531481387455733807),(807,819750800968704151),(818,131957302001836),(819,131957301805228),(820,130307430383788),(830,7423676388583081296061343298338879),(841,9445881507353221144751),(842,1144046262788341966),(843,1080995317645164718),(844,1144046262788145326),(845,1144045712428351662),(849,108864805150729),(861,38387490413871833339609132),(864,224307956162654),(870,572019281391935567),(871,69825297104947),(907,463926290647785513),(908,572022030170824763),(912,139654822838458),(913,869299193969549462),(923,132505782591621),(925,9224471039422762508469),(928,69826371108911),(929,9408924967160811716770),(930,118211594346631),(932,631419546256445733528854118550),(946,213856219611140),(947,8523276326),(948,216055242866692),(949,218254266122244),(950,9445602263833815408807),(951,213858904293420),(952,60480052568102),(953,222652312633348),(954,224851335888900),(955,7748447747163028619411),(957,3252489),(958,572022031446220829),(959,6778658893),(960,572024230804987983),(961,9445881516150925017278),(962,114362968227976),(963,1148541614467235975),(964,61027257810991),(965,67077457453101),(967,3318043),(968,3350811),(970,3219749),(971,3252517),(973,3350821),(975,3252519),(977,1220695),(978,216057927548972),(980,217707194990636),(981,8113265934497181412163042532556818),(982,222105241501740),(983,224854020571180),(986,1148550411634393254),(987,6789217068525882196125),(989,213861052039244),(990,216060075294796),(991,220458121805900),(992,7248535643),(993,122060220711062),(995,1220663),(996,250091091644622525645348741157),(997,67077793497165),(999,3252549),(1000,3318085),(1004,3252551),(1005,3318087),(1007,222657145061452),(1009,217709342736460),(1011,77077913200372033191690400),(1012,756685010740740136),(1015,1026900988382969956),(1017,864771401797632064),(1020,1143994578694602878),(1021,1080944183911415920),(1023,33853944789827131569438764),(1025,963850593599782998),(1028,819735405523927094),(1031,1035908187637710950),(1032,1008886589873487968),(1033,810728206269186100),(1035,495452589698629654),(1036,657604719426961424),(1041,47832715681845),(1046,47831507435527),(1049,391858251249369095),(1055,54429382639636),(1060,12027736546106338050089),(1063,423386197419933718),(1065,572017632124526614),(1067,1103486374659940518),(1069,14765555734),(1071,486444288650321940),(1072,887268506998317097),(1073,9408924972109419520162),(1075,118210788761747),(1077,64987068543702455215636612),(1079,463926291520200745),(1081,222653050953734),(1082,62128782958640),(1085,37936372719621),(1090,454900949786730537),(1100,1008928926910300366),(1105,906210194052786850746367066150),(1109,18135842856281025699545094),(1117,132506520920200),(1122,572022029701234767),(1125,1085493419378278533),(1126,3763541157889266212870),(1128,77077323039681759478710324),(1129,140202833797270),(1130,77078282130749907755303060),(1131,32989040254996),(1135,5838807047),(1140,1787976883573506052),(1144,67076987822125),(1147,3763563672035219521540),(1150,5838635027),(1151,4353823459645763911687),(1153,4362567735),(1154,67626206666772),(1155,6936804533563372576901),(1156,69826907979838),(1157,8523595831),(1159,1148524020670759074),(1160,73753330478608783041503428),(1161,8523332619641111781512),(1162,9408852908468268966048),(1163,140202162667727),(1164,4353895510643671613462),(1165,8523620407),(1166,6510329933),(1167,5838921748),(1168,69826371084375),(1169,1153061708313116883),(1170,51682885394454),(1171,47832917008437),(1172,8523579452),(1173,47834259308599),(1174,123709488226454),(1175,134154512662661),(1176,14094344325),(1177,15369691284),(1178,3691421725),(1179,531485236082286662),(1180,201766424133708),(1181,69822255308815611368489092),(1182,56627600588807),(1183,1044962122311327910),(1184,127008023134358),(1185,69826908110942),(1186,30240126828564),(1187,463901001746030614),(1188,968383332164452484),(1189,134155519803597),(1190,131404458352758),(1191,31131795439656287464644612),(1192,8523726910),(1193,130857387729111),(1194,869296994543542434),(1195,30240126607365),(1196,14765629588),(1197,255033179546553315131432206357),(1198,7248248891),(1199,3320765255823988736044),(1201,9002857885867424587923),(1202,1098981675520925843),(1203,77075810226508334890238102),(1204,13758603411),(1206,8781695141206178586793),(1207,7121298996998146695318),(1208,1148522920622260386),(1209,56631627382820),(1210,70124818818631641123307656),(1211,572022030372397118),(1212,950360688727212182),(1213,55617339782623201728381015),(1214,1153045214363123867),(1215,1040432680804884615),(1216,1144045712428294318),(1217,77380144857964063808397509),(1218,9224371956933029240979),(1219,1153045214430232721),(1220,8560158544446727987336),(1221,101166009729078),(1222,8892199939422498898056),(1223,67076383744029),(1224,454896551270359060),(1225,62129185718332),(1226,9003029042996780351666),(1227,13758603412),(1228,1044942872199790612),(1229,14832058428),(1230,62126769537041),(1231,127558718603428),(1232,4169455102501000265774),(1233,33854018585810625662386222),(1234,1819489987478298665),(1235,8523358256),(1236,9408924975956904779938),(1237,64877025083411),(1238,73753330478608783041462468),(1240,1098993770953416725),(1241,15905800252),(1242,1004367593928802326),(1243,32989040255012),(1244,4095641094161963606038),(1245,62129185456164),(1246,69825498636367),(1247,508966136890007569),(1248,30527775292244086690578438),(1249,8523620432),(1250,9224471039422762541239),(1251,454892702644117542),(1252,10773389486384832880644),(1253,8523710556),(1254,72846082535910472508784797),(1255,1080989267109191734),(1256,77077913376038257987870882),(1257,9445818464106941382829),(1258,62126769553449),(1259,77380144857964065150599372),(1260,1148555905367113890),(1261,4362510384),(1262,67077793128493),(1263,712712),(1264,8523595841),(1266,1085495068646228164),(1267,14026547292),(1268,15905800284),(1269,77380144857964065150337196),(1270,2751643665),(1271,50581897388052),(1272,1237012),(1273,67076383940677),(1274,11878801470),(1275,9002857885867559002276),(1276,631419546256495266526410383522),(1278,508966138299514948),(1279,117660093702307),(1280,631423475597468443238395732137),(1281,9002839869819446468756),(1282,1085494518890414276),(1283,30829305680793252013326340),(1284,7121298997546894991409),(1285,722987208006830026910370938884),(1286,455617248938158362201187606598),(1287,14966071388),(1288,963849490866184201),(1289,7248240693),(1290,9224241334949502181530),(1291,1220630),(1292,1237141),(1293,4353823453049633685526),(1294,1044961022799282309),(1295,67077793423452),(1296,3556835333),(1297,1148548761762357311),(1298,6174507059),(1299,50581561843732),(1300,7248289851),(1301,73752592509748489774080050),(1302,9371909852130196578344),(1303,1126034062429315219),(1304,14899929238),(1306,869298644079460514),(1307,574473998380395573308752715798),(1308,604172774658092074357392375956),(1309,1044962122512515238),(1310,531484135765237830),(1311,14765162565),(1312,134154848600212),(1313,4362469405),(1314,8523538497),(1315,1098983874544033844),(1316,8523358268),(1317,9445818464106941358256),(1318,10846928735012546469897),(1319,633883637795502616463772221585),(1320,633902376256405123706014400657),(1321,15369732311),(1322,69521647356557570065367176),(1323,596759340850327303037004316812),(1324,14362534021),(1325,8855328959373786267748),(1326,1040455223410835663),(1327,123709756727494),(1328,41786072432646),(1329,118210789040275),(1330,9408965501208202059959),(1331,869298643609600157),(1332,531485236082286630),(1333,896317493198864519),(1334,6789217052029113639004),(1335,1144046262788087982),(1336,38387490413869084560539692),(1337,58337681387915716360143005),(1339,8781695141208258961583),(1340,569516195697485668369336287366),(1341,3691151379),(1342,64877494984723),(1343,8523538487),(1344,105010273116201),(1345,633883637574137181230851162269),(1346,4686027002355162865734),(1347,140752589529248),(1348,549494686050787357),(1349,9445818456958974943392),(1350,9445746396066401747101),(1351,67077793423420),(1352,132506252222621),(1353,62129185521700),(1354,13154099221),(1355,633902377621486702610177392800),(1356,1153061705090981983),(1357,633898145016036472505312231584),(1358,8523251547150365376687),(1359,950368930701697046),(1360,1076425189040603206),(1361,633883637721715641268445642897),(1362,8523595838),(1363,8523538494),(1364,9408708773487305965734),(1365,846777897163235461),(1366,70125372274988250167296132),(1367,106115154485405),(1368,846777897163456533),(1369,1044962122310688903),(1370,14966317118),(1371,69826572509278),(1372,9445818464106740195504),(1373,896315842521899142),(1374,9445881518350417797303),(1375,13154099222),(1376,8117513257767505510534),(1377,348491517940605776222563223910101816721542),(1378,8449437547608159715461),(1379,1076461478293684399),(1380,1031430430090764457),(1381,1044962121102721159),(1382,14966841471),(1383,1148541614467727510),(1384,8560329705973257527431),(1385,572019282331623472),(1386,77378373727311667563593878),(1388,66497856797758229383905413),(1389,56631627399206),(1390,1148524020133961878),(1391,1148538315932745878),(1392,47832447107091),(1393,1085494518889906311),(1395,9003096603039176081613),(1396,103915929854108),(1397,1153061708312854707),(1398,3557064733),(1399,114362363740231),(1400,819740898450972726),(1401,77380661380303427791585442),(1402,9445881505698315427862),(1404,6510329885),(1405,69823350874141),(1406,14765301893),(1407,77380661380311127124476073),(1409,8855473082259450224692),(1410,831929862096319354614502137918),(1411,828761849185247365),(1412,98966516015165),(1413,51682885427238),(1414,139652338819167),(1415,1085495069048594558),(1416,4362526749),(1417,35737819324445),(1418,62126769553453),(1419,62125158727697),(1420,454896551270432809),(1421,69826572492892),(1422,508962287257034793),(1423,98414210039863),(1424,118211594469384),(1426,9002857885867424759941),(1427,213310356627460),(1428,30528697710525211388223525),(1429,59380406648868),(1430,62128917282893),(1431,30829748465705265861550086),(1432,131407545245744),(1433,91820294275113),(1434,7674638256168252833814),(1435,218256749289476),(1436,8523620444),(1437,64875347238962),(1438,450580),(1439,47833453936695),(1440,1837530776884428881),(1441,855786745819873430),(1442,7121271975400583823510),(1443,4353940564784772931625),(1444,2751700997),(1445,495452590638030889),(1446,6510313563),(1447,134155184005268),(1448,572024230804594735),(1449,463922444504588329),(1450,69826572197929),(1451,62126769537065),(1452,531479188164239382),(1453,15503966423),(1454,9408884439712303341743),(1455,54407786769205916978675764),(1456,64875347238931),(1457,134151357866045),(1458,123709488013469),(1459,22542538801169),(1460,6174507067),(1461,9002880406064719110308),(1462,26391030702085),(1463,1918587496001439842308),(1464,1026918033095172228),(1465,450568),(1466,572022030170726447),(1467,4362526768),(1468,14362787959),(1469,463924642386993193),(1470,1098999269451800733),(1472,963856088674582614),(1473,981897982156210240),(1474,14765555733),(1475,1144034165945630846),(1476,7674638256169058181253),(1477,108312969494662),(1478,69826907979835),(1479,69826908004411),(1480,8892375587506359509128),(1482,1085491220019945617),(1483,968383331761438748),(1484,62129655373895),(1485,9371914363979785339006),(1486,62129185767492),(1487,69826572492860),(1488,19345063877848428137775132),(1489,32644391618763516815966236),(1490,1220616),(1491,594278925824170941534547869856),(1492,6510215247),(1493,1148550411634647238),(1494,4362469423),(1495,6174498845),(1496,531481387656945711),(1497,60480052568134),(1499,120960708944029),(1501,97926976340410231442186276),(1502,3542180230654153293840),(1503,73751559392992931148497044),(1504,1085494518219407496),(1505,4132476041012858945552),(1506,532539),(1507,33852284393686771224117264),(1508,1148550411634622630),(1509,125908847050900),(1510,9408879915220948369577),(1511,9371815281487770419216),(1512,342311506240749574),(1513,9002880406064719110292),(1514,52231164887063),(1515,64874877435942),(1517,9003020034147653746836),(1518,19042574141505591390339090),(1519,14832099425),(1520,1824027674583752780),(1521,531481385576587302),(1524,122060220457095),(1525,69823350833199),(1526,8523358261),(1527,6174548027),(1528,59380540940324),(1529,531481387456012367),(1530,7248552027),(1532,178126320082948),(1533,860252403705200678),(1534,77380661380308928101482672),(1535,59380540940356),(1536,9408852905718818807991),(1537,1148550411634622679),(1538,531481387657347079),(1539,1098999269787467924),(1540,572024230267830327),(1541,14967087201),(1542,1085473625552068770),(1543,1148522920622260288),(1544,108309479465020),(1545,123709890871459),(1546,140203236532439),(1547,99515802632220),(1548,1080983771162443888),(1549,127008694296791),(1550,14429888645),(1551,1044949476517675141),(1552,968389381894733921),(1553,4362469421),(1554,127557309087877),(1556,1783487578738401321),(1557,1013428127752904839),(1558,77380661420845722727334094),(1559,936857587298787463),(1560,139654822863034),(1561,8560302678328783331490),(1563,572013783363805225),(1564,9445881521099398168751),(1565,16845078588),(1566,114362498031749),(1569,35737819275286),(1570,127007754363015),(1571,855786745887121574),(1572,531481387657076783),(1573,98531808225646263629693006),(1574,463906499438460975),(1575,4353895502396998729735),(1576,255033179546539802133392408580),(1577,531481387455881295),(1578,3959857188),(1579,8560118005452541853745),(1580,217707664891948),(1581,7121271975400583848105),(1582,140202431144134),(1583,14610114074992253001772),(1584,1148550411634622662),(1585,4362526758),(1586,77077212210541897152167974),(1587,67077457584181),(1588,119859250946199),(1589,6510313559),(1590,14315177864286972772396),(1592,69823350931511),(1593,118211594215559),(1594,1153045214564835488),(1595,1035950524204638342),(1596,62129789771824),(1597,1004367593928802374),(1598,62129185521724),(1599,9408924972108614082722),(1600,77380144830940816776732848),(1601,508962287794004021),(1602,9445881451270610804758),(1603,62128917282833),(1604,9445602264933327044669),(1605,4353872999243141570610),(1606,51682885648406),(1607,3173191300482848571396),(1608,604183654732200676539210301572),(1609,1098999270055903380),(1610,42373057341170530489616977655539933334),(1611,6510272592),(1612,9003096605238333579428),(1613,69825297309758),(1614,14430027926),(1616,815243901531111464),(1617,1013430327111729287),(1618,69520355926838176094994600),(1619,8523726935),(1620,7919591511),(1621,1035925232349929606),(1622,569509848836932696514374058118),(1623,9445818463007429894320),(1624,118210789040263),(1625,6510305367),(1626,8302025743298712838329),(1627,69520245219352135872135336),(1628,9224471042172816867506),(1629,73751743860435318383739014),(1630,3557007382),(1631,9445881516150320775343),(1632,6510272541),(1633,1153054010859307228),(1634,14765236357),(1635,132506655146191),(1636,1148545463832297679),(1637,9445881521099398504670),(1638,4362526773),(1639,508942496181968945),(1640,463901001410486280),(1641,9445881514501254799550),(1642,9445881516150522241214),(1643,70126147096801536703266948),(1644,9408879933364501004454),(1645,15369650324),(1646,8892199937773231456420),(1647,105011279749170),(1648,3557179421),(1649,8560253110688288637014),(1650,129757943210148),(1651,9445746393866841620625),(1652,118211594543254),(1653,64875347238965),(1654,134154513129620),(1656,8523276341),(1657,122060220809351),(1659,7248511027),(1661,5838921736),(1662,8560329651539981877303),(1663,1085495067438252168),(1664,56631157776391),(1665,127008962322567),(1666,62126769496081),(1667,4362584093),(1668,69826572509246),(1669,2751627281),(1670,15369732244),(1671,134155183751315),(1672,3763487110841554223108),(1673,15369142419),(1674,27203708975713965023117358),(1675,9408852908469007302810),(1676,1153061706366836926),(1677,1148541614803345562),(1678,122060489285767),(1679,35737685082148),(1680,132506520838351),(1681,12818325564),(1682,122060489285782),(1683,1085495068646211720),(1684,69823915520293541906776200),(1685,10773132750418941878293),(1686,13503584177088541343783),(1687,8523251547150365376681),(1688,88255311515560969450618884),(1689,8449437548707872800916),(1691,604186074244249544311061151885),(1692,104465954168995),(1693,8080475631340185878675),(1694,38386900045993434027507756),(1695,238715522013962260),(1696,8523224517305122979973),(1697,4362584117),(1698,124809335308436),(1699,9445881521099398504638),(1700,990847447385677865),(1701,8818588628804915822788),(1703,6198813155830516449320),(1704,727944410211952903635519995910),(1705,1040457421293019305),(1706,123709689569415),(1707,423386197889835030),(1708,51682885484599),(1709,1080985420429500528),(1710,67076383744045),(1711,8523538514),(1712,77380513590157164810723488),(1713,2140029502323630850052),(1714,1468229559052197894),(1716,1153054010859290784),(1717,1071983720276615337),(1718,14026547294),(1719,7932928714643804070023),(1720,14966988897),(1721,30240126844950),(1722,8560320673483221794948),(1723,9445818456959444590737),(1724,8412679160296561352741),(1726,1475820599486753849348),(1727,279807394320928447888084844550),(1728,17531416839961858464342022),(1729,1008926177124515936),(1730,3320765255821304053764),(1731,1819489987276906525),(1732,77378373754336014173970577),(1733,4353927053983005065238),(1734,122060220588179),(1735,454892702778335252),(1736,586853704731351957705168593062),(1737,17047535735),(1738,3542193746400837730332),(1739,9445800424966601416864),(1740,1144013267573112852),(1741,4686022498755535536207),(1742,3984951620871116988437),(1743,712724),(1744,218254601764868),(1745,1031427681043259561),(1746,8560329705974398263431),(1747,1783478785128718412),(1748,77078245444448234050519202),(1749,120960239321221),(1750,100617462030469),(1751,2576158204646194104908204554420262),(1752,1071983720075411495),(1753,508966136890007593),(1754,9445881521098123124919),(1755,495452588557656105),(1756,26391030841361),(1757,56629010030633),(1758,33853944789819433645621292),(1759,1148524020133961863),(1760,120960373522613),(1761,9003096605238333579460),(1762,69822679662614),(1763,69826572509271),(1764,6641535013599545688116),(1765,342311508388257798),(1766,2576168112700791814194713170640912),(1767,67625804152854),(1768,14832099436),(1769,98530332310453589293457414),(1770,3557105669),(1771,6510329947),(1772,906210194089666827543739220009),(1774,604182446138422438739300499484),(1775,72846082535909922618753184),(1776,9408852910117267865652),(1778,8523210791),(1779,7248248883),(1780,981897982156128310),(1781,557138912068617926374031491174),(1783,1157565304919687264),(1784,9408708777335999340706),(1785,981897982156111924),(1786,77077322904561673680732317),(1787,73753367372096930460311721),(1788,633902378027445676620377243712),(1789,32644391690834856225513489),(1790,981897982156013608),(1791,1476534279),(1792,77378373745326065670439072),(1793,59379802447925),(1794,67623992074276),(1795,756690503667785768),(1796,50581561843748),(1797,1098979476296196244),(1798,9445818463006959730857),(1799,4362584123),(1800,124802153881668),(1801,72844643581776435227148424),(1802,5838905373),(1803,571997517307447887335921991812),(1804,77380661380311125580972207),(1805,981897982155915292),(1806,1049437680566042676),(1807,9445818464106471358633),(1808,869299743725289634),(1809,508963388110798895),(1810,62126769496111),(1811,6641507992001781465140),(1812,5192893615155299808382027172421801),(1813,8449478080004202184840),(1814,35737685041172),(1815,572024230805119023),(1816,490925348289396781),(1817,572019282331172911),(1818,77378373722800370482413725),(1819,76775645027646455489609894),(1820,594281345004011761899538546821),(1821,1013422629388877957),(1823,7121294493398921978018),(1824,6789226075724599779415),(1826,8892375605650314879142),(1827,58337681405931764137042065),(1828,127557308579909),(1829,4686022498755535536175),(1830,572022031244574771),(1832,572013783364001814),(1833,508963389318815791),(1834,1013431426018943123),(1835,62129655373872),(1836,30829305680793252013350916),(1837,77379554359464781218594973),(1838,132506520756388),(1839,5172611206156221633643797888123037),(1840,1122391),(1841,8560325195776425787526),(1842,423386197420032007),(1843,129757741392005),(1844,60150848751903525773131908),(1845,1035927981732978822),(1846,91812912341014),(1847,97314363261008),(1848,2398360480549229871108),(1851,8892375584756775329955),(1852,31133160660864922755940356),(1853,32988905766917),(1854,34154294447124747430969348),(1855,5192866369290580309388714533339304),(1856,2213848004916915970054),(1857,132506654990502),(1858,1153054011261837488),(1859,1044961022799421573),(1860,62129185456179),(1861,9408884439714383716527),(1862,29140413947945),(1863,122608030015634),(1864,418872699906048006),(1865,8523726942),(1866,9445818460806728515759),(1867,1130507972356915350),(1868,8781695141206178586759),(1869,47832446976007),(1870,1842034374364053553),(1871,69826371108929),(1872,631419546256301607894142754978),(1873,631419546256306113692793381026),(1874,9408920465212465315952),(1876,981897981686448192),(1877,633883637574137181230851137681),(1878,252555787978608090124245843972),(1879,1044961022799741061),(1880,14905261979071758606377),(1881,101167352012950),(1882,68914527588602759904198676),(1883,76775201828339494383067156),(1884,855784545655636019),(1885,69823350825001),(1886,15504023716),(1887,73752592509739700124270724),(1888,62127776047141),(1889,860289795288826018),(1890,1044962122512277637),(1891,32989308690452),(1892,1008911878170869847),(1893,864790093025173556),(1894,123160269340877),(1895,508962286787174420),(1896,531476439183843350),(1897,572022029969711126),(1898,756683909819277361),(1899,3726584609449915523078),(1900,1080949679992791093),(1901,17115859112718429925053224698771554308),(1902,4353895502397200211990),(1903,950363987329343654),(1904,77380144655278989490167977),(1905,47832447131665),(1906,3557007368),(1907,77380661420846272550281435),(1908,633902377916621053003873837097),(1909,1153045214564942031),(1910,633902377990588238712735776942),(1911,810733704968315012),(1912,1153045214564942029),(1913,5192925804921273132636621099106478),(1914,65894242622850078675615876),(1915,88258853303950413241057284),(1916,1153061699789250623),(1917,531481387657338959),(1918,1008926177124458592),(1919,4685981960860659916841),(1920,8855473082259450028084),(1921,34154552728566126646312966),(1922,1842020079101992969),(1923,4353940564784974585935),(1924,745559),(1925,8892393620597372223599),(1926,1837530776884461597),(1927,224853684822022),(1928,2679079),(1929,1031438677166071944),(1930,1080956829100482672),(1931,40546322224218208094877389559461904549),(1932,486444291670188037),(1933,1012671828542308838566980337693),(1934,65894242622850079749456006),(1935,70124818809623892112752776),(1936,127557309071495),(1938,6789226047683496304727),(1939,572013783363928119),(1940,1035927976698978364),(1941,292764215100547094),(1942,1148541614467727558),(1943,1040455773166313638),(1944,1031425481885761669),(1945,14899929286),(1946,10133602312),(1947,134705074331846),(1948,117659958689812),(1949,405366852517289988),(1950,3320765255823653003272),(1951,1769943792024076292),(1952,7342659925882862485639),(1953,29139809837073),(1954,77380661420837475651690679),(1955,123709488251087),(1956,22541464928273),(1957,1153045214430683343),(1958,8781690632659889864870),(1959,572022027553513494),(1960,9408884439714182652111),(1961,7932987261437885997188),(1962,180229),(1963,217709476847662),(1966,68009752068149049088393352),(1967,73752924618707915652055245),(1968,13758783636),(1969,35737819324452),(1970,968374535534575763),(1971,292768064330891286),(1972,8191322731717166416004),(1973,532373460936253588940776022109),(1974,8892199938873414262946),(1975,348489191385846118302980837260211961217184),(1976,554004883889045550),(1977,55617081735402543207481477),(1978,633893309312767021187264168093),(1979,117657878831238),(1980,73751596254952032952402068),(1981,127558852304982),(1982,9408843898519966613556),(1983,58337460022479383659036822),(1984,463926289976598566),(1987,508967237810921513),(1988,666588274819039269),(1989,1148540514956050595),(1990,16175112355),(1991,604187283280763150677070028996),(1992,70126220951342273326080198),(1993,38386973868998526354579500),(1994,19608202169634354490088709730781511684),(1995,121509860581509),(1997,1013431426019328133),(1998,123708883902597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742106 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130e23784790b09 0x42270c07d1039 0x37ca110c221086a 0x13a46f9455b8aee) (w 0x9d43a644f189e2 0x17d600580f484eb 0x1c9627384ef1be5 0x1c9e08b81151025)) (q (w 0x175c2ee85a909e1 0x339c2c08df28ec3 0x1d860b587610af2 0x175c2ee85a90e49) (w 0x1f1621589368f4f 0x1f560b7811d1039 0x20723f0c64d1dfd 0x15dc35484f10542))) (q (q (w 0x161c2ed85d709a2 0x22844528b03156e 0x3a4c2c385da8fcb 0x35a23fec6bf0cd6) (w 0x1ff432589cb0aca 0x21fc3ea87e509e6 0x14ac30883108fcb 0x42479388531b16)) (q (w 0xc463818335112a 0xc4453f897b1129 0x169445088a51606 0x387c3358e928623) (w 0x1f942d28311058a 0xc443ad8f008623 0x26842ba872a8623 0x1fdc1db83af1e36)))) (q (q (q (w 0x1c44295c46d0f7e 0x257c3c58ad28e07 0xebc2cf85a71342 0x25443e58ab7076e) (w 0x229458188a10e22 0x1efe0e087668f17 0x1e9c54581b10ab5 0x1afc159869a8f4f)) (q (w 0x22541748e7e8d7f 0xfc41fa807119a2 0xa0c43f88a107ce 0x1fde16d81ba8fcb) (w 0x37ca3fecf6d07fd 0x201e2aa857d0b62 0x1b22429c2a11b71 0x7b42f946bf8d7e))) (q (q (w 0xe3c34389ea90ef 0xac4551468794ce 0x1ba43a742b19506 0x22d62768c80911f) (w 0x37ca467c3bb1685 0x1bca486c6f51ebe 0x31c064853f0aba 0x385c06786f28193)) (q (w 0x32429085230ab2 0x3262f286f50a0a 0x20e2067c65d1b85 0x15942b8852501d2) (w 0x180432587110e56 0xbb44fc49618dea 0x148401e8e2685db 0x24342bb80751946))))) (q (q (q (q (w 0x25ae37a850514ba 0xbba006c00d0191 0x32c43798699045e 0x111c2ae8f7d0c56) (w 0x11cc2828c7319e6 0xf42aa8b5a85df 0x215400682ef1026 0x362f286f50a0a)) (q (w 0x147424f862f0c01 0x14140068df3084a 0x3e42006c5e50dea 0x141400684410c5e) (w 0x10944b0400d8bca 0x153c4b580c9113a 0x204c28282ed114e 0x18b46fb8da51d8a))) (q (q (w 0x21542f2800d0dea 0x179460188a68193 0x159401d852485db 0x192c32f89cb035e) (w 0x179437a8dc30c0e 0xbb4282841f0c5a 0x147a006c00d0192 0x15944f340c988b2)) (q (w 0x138c60d8df285db 0x111e3ab8cca85df 0x25422a7cb091205 0x25424b0c3b51606) (w 0x138c2ad496b876a 0x156e24a82ed113a 0x370a4bdc3a31811 0x19344df49af8cbe)))) (q (q (q (w 0x26fe27a889f103a 0x278e2ad84d102ee 0x229a4f3c5e11739 0x313a4fdc587156e) (w 0x166474f405380a6 0x29d648d88949467 0x2a0e2b28b391139 0x189a551c45308b9)) (q (w 0x10ec2f2862f04f6 0xcfa34ac6950d32 0xe8444a4205840a 0x2b960dc8ada95af) (w 0x1cfa57bc2c91b11 0x1c942e9467d8cfa 0x2c8e53f88949603 0x2d0e2ed855b0bad))) (q (q (w 0x1b0c36487570d35 0xbac08a832a96ff 0x1dc21c8f129727 0x14240748524976b) (w 0x8d25dcc6f5083e 0x150211ac2c90eb6 0x22525ecc505087a 0x33cc2c387451216)) (q (w 0x156c42d4be58a0a 0x229c7be841908ba 0x3dc02b8cf317ca 0x2f66282843d17b2) (w 0x37225f2c54f112d 0x15f46f94be781de 0x302c44e85ad17ef 0x10646f94c098aaa)))))) (q (q (q (q (q (w 0x302428f85a90b5a 0x90e12185f69817 0x159c4af86570e5a 0xebc2e1891d0f02) (w 0x2274552894304de 0x104444f87111816 0x3024290851f0dea 0x17de37d85050b0e)) (q (w 0x246c44a84211ea5 0x141442a851f0a7e 0x302644e8a830bee 0x29c44af86490e79) (w 0x24cc44f85e10caa 0x3032324c6fb0e22 0x207436282c50fca 0x2c0c11a875b0f4e))) (q (q (w 0x19242cf89430cd6 0xe0444b89cb0c96 0x21544948b0906da 0x228425388390df6) (w 0x15dc6f9850514ba 0x30242b2855b0afe 0x158c066847c8c93 0x1e9e28282210842)) (q (w 0x1b7c79b853f19e6 0x215432485210a3e 0x25642fbc5f70a0a 0x19242be8a828c93) (w 0x14142dc45f78bee 0x2b9419745b98e6a 0xe5c1da88950c93 0x10ac29f8587154a)))) (q (q (q (w 0x13ac1f586e51142 0x243444f894b1282 0x11cc282846f0b72 0x2f645f343eb8276) (w 0x17dc1f588390b73 0x1f961bc8a4887d7 0xfae2fb8a1907d5 0x17d22dcc5b90bed)) (q (w 0x16fc09145f58026 0x2be22dfc5f701aa 0x20e42df85f78b0e 0x16b46f945b98b72) (w 0x16e444e85bf0b52 0x67c02043eb87d6 0x31c411e83d68b73 0x22522dfc3a31ece))) (q (q (w 0x16e411b4a198202 0x2a0e2b888388b73 0x37cc604c71b1859 0x13ac17784f31817) (w 0x1d6479985d3097a 0x12f61f588a70b5e 0x147c36f84190f4d 0x2f6429e8be70a42)) (q (w 0x309e28288551462 0x48c2f1c5e3024d 0x1e0e3ab8782986b 0x2f6420c8be70a3d) (w 0x2a0c6138f7d187f 0xfac45384bd113a 0x8f47b34c418aca 0x313e08083d307ae))))) (q (q (q (q (w 0x30fc5414c6f8742 0x22747be85651507 0x31c61f588a70b5e 0xf5c1ec83a51a29) (w 0x2a0c44e4c73978a 0xb32640c5651507 0x33cc01e8521018e 0x22946408505159e)) (q (w 0x159463883eb114e 0x229c3aa8b00859b 0x2c06638856507d6 0x159423982cd1506) (w 0x2a0e208885a859b 0x3dc452864d0bd6 0x15c444e8acf1602 0x229c28288391612))) (q (q (w 0x225c2b2847307d6 0xb3437a889f1882 0x309a166c565187e 0x31ca580c56518e2) (w 0x15c444e447f88fe 0x216a580cb011072 0x1594110871b0f4e 0x33cc79982cd10aa)) (q (w 0x229c56780f718e2 0xb36580850507d6 0x1cbc1e9866b1445 0x309c44f8b09126e) (w 0xb341f588a714a6 0x1e9e5ad88a10dfa 0x1a62511c57717ed 0x3d4c189469984fa)))) (q (q (q (w 0x30146b14b018842 0x2fde37e85e11762 0x28265698a09040d 0x35fa569c0e11e7d) (w 0x1cbc39986d100a6 0xb5438088d701b6 0x12a40df4c2786fe 0xd3c1268ec2837f)) (q (w 0x30fe2868118869f 0x2f22638c4550a81 0x255c5104bc98dc2 0x288669b84a492af) (w 0x226c640c0df1081 0x1c6413782ca993f 0x166c4908c9b0cfa 0x105238cc7050e22))) (q (q (w 0x2342524025804a 0x3fc738408d884e 0x3e46d04cb181f2 0xe941cd876e99cf) (w 0x5ac2bf898699df 0x261e21f8ad082d7 0x1dda287c50f1329 0xc8617183070642)) (q (w 0x77453b827d065d 0x199c663801a84fb 0x1dde30386030936 0x131c5378ae70035) (w 0x276438f86270c4a 0x179417185090de6 0x8a411780190dee 0xc341808776932b))))))) (q (q (q (q (q (q (w 0xd644ca8321018e 0x1bcc1ad83550e3e 0xb8c2f282290a12 0x3ac185430d8dee) (w 0x6ac30182590643 0xb8c2f281dd046e 0x77618680190dee 0x1d1c301865f0d31)) (q (w 0xcac37982370602 0x31c065827d065e 0xc3400c86f705c6 0x7743128627098e) (w 0x96418543558bca 0xd6637b81ab0c06 0x2c34749853111c5 0x22fc52288d886b7))) (q (q (w 0x112c2e9835b11da 0x30c4239855d135a 0x344379875f0e42 0x9f419880f7022a) (w 0x8dc7458e45158e 0x10ac335835506b2 0xc340ee86270c4a 0x1bdc17185e50032)) (q (w 0x8cc7c6887883bb 0x181c50e8408861b 0x77c20581ad06ab 0x1bdc2f286250c46) (w 0x1fea1adc30d03ba 0xd540d6860382ea 0x145430343558dee 0x25c437981ab06b2)))) (q (q (q (w 0x9f41978a6f0e8e 0xd540ef862700c2 0x77437b82e30bca 0x116a13ec35b061a) (w 0x107c20586010d5e 0xd6c13e89871d0e 0x77437b85e5061a 0x9f6119887883bb)) (q (w 0x2daa0eec62f03b9 0x1bdc7108a350356 0x280c4b383ca86b3 0x1bec4a6435b85c6) (w 0x77c2228cd88797 0x14742bd85f4888b 0x1c8228ac5070a46 0x37f234cca6f045e))) (q (q (w 0x26ba38fc5770afa 0x1192390c6f5083e 0x257a3a3c41909da 0xf4c39982630912) (w 0x1dde0448bef07b2 0x72a2fec70d0bf9 0x22923fdc4331e22 0x1fea4a6c89f173a)) (q (w 0xc6418d85350962 0x23a23fdc6d90dae 0x123c49c48e99692 0x1bec494872d04ce) (w 0x1c4439785490e22 0x99e4a88aa5096e 0x2656373871d13f1 0x6b418382e702e9))))) (q (q (q (q (w 0x21424d7c3030dee 0x149c6dd885519ba 0x8cc43c818102fe 0x300c438810113f3) (w 0x1c041198879030a 0x40438089f894df 0x18ac2158b3e93f3 0x6044fc88710d06)) (q (w 0x21941198879030a 0x243c42c839714de 0x1be442a41858782 0x21e6691885c8467) (w 0x8ce5b183730465 0x24da43cc85d10f2 0x27e637e8adb1a5a 0xc547aa80550219))) (q (q (w 0x4360848b3f123e 0xd2c665827313b1 0x29be37a8cb884e7 0x3bb2568c33518b5) (w 0xf045e687590b5e 0x2a843a94ae795a2 0x226a550c70f0da2 0x9bc4a14b63948a)) (q (w 0x2c3c13e4bcd9936 0x300e3188ec4961f 0x9f2349c7590d25 0x1be44b24c319cee) (w 0xb860bf82e092cb 0x25ba5f3c0f117cd 0x15f4778496f877e 0xfee38683fa98b7)))) (q (q (q (w 0x328a65cc71b1e89 0x18e445a4ca38a16 0xd661df8358916b 0xbba665c7091e0d) (w 0x12046f542ef89d6 0x6fe38481be99b3 0x362a1adce0b06b5 0x1c2c02947098e16)) (q (w 0xabe03d82ae80a7 0x2562145c28b052d 0x13cc1a5429781d2 0xb1419a821299bb) (w 0x33e6019807e99eb 0x3b9a067c41b019d 0x34ea68ac7550e36 0x25c45794d2385d6))) (q (q (w 0x311e4b88c469a5b 0x34d60c2887912e1 0xd2a4c1c98313ad 0x19ac653434b98fe) (w 0x276413886249a6f 0x139c26742718dce 0x37bc487874e89cf 0x353600886029a77)) (q (w 0xdf41038245136d 0x3c6c2ba89ca9acf 0x1fd423687111342 0x21bc47a45758f76) (w 0x239a3fac8fb1126 0x1cba6bdc8e510de 0x17c22a4c7130a92 0x1a5c6d44d7f8476)))))) (q (q (q (q (q (w 0xc9a6c4c229045e 0xc626c5c3311c42 0x24fa1a2c3450686 0x33ca49fc5e50c5e) (w 0x3a46874da18b5e 0x24ac22185329a1f 0x3a4a221c1090e1a 0xe4a6d2c4b10966)) (q (w 0x159c26f43938916 0x3a4a243c48708da 0xcba6dcc4ad0956 0x2f4443b4dc3822e) (w 0x1b6c36b80c50636 0x21de03581090886 0x48c6e4c3fb16dd 0x164c09385fd1eaa))) (q (q (w 0xc7c44745fd8ae2 0x223e2d7892d1e8e 0x29ac195861d03c9 0x1b9c6d8461d8a76) (w 0x2d14112861c94d7 0x15fc662461d8a82 0x1bf40e08918968b 0x3146458b609233)) (q (w 0x1e4c3b7876505b6 0x2ffc01482451a62 0xfba645c5e112e6 0x7a464543ef8a0e) (w 0x117423184110c82 0x48c0938cbd00ce 0x25541094db18c1a 0x376e19b81a51592)))) (q (q (q (w 0x376a6f1c5931615 0x1ec2fc4ddb8c76 0x37ae0d3821a8bf3 0xb3a3b6cae90ed9) (w 0x100412682751ac2 0x2ff2126c3c1080a 0x107c78b42758eae 0xb3e37a85e51d7a)) (q (w 0x1dac3ba8da71e19 0xb8c195440196de 0x1dcc4398a7a97fb 0x16fa53dcb491b0e) (w 0x10e423145bf8202 0xa060ed82809ac3 0x3c7a6d3c3b51675 0x25547b94ded83ae))) (q (q (w 0x28c26fbc3bb1c42 0x385e16685c30b0e 0x389e0918f050251 0xd32611c2911845) (w 0x16242368e3d9682 0xb2a360c6c10b1e 0x24cc44f89f91892 0x10ac37e812301aa)) (q (w 0x14fc29e88a101ee 0x170c2c384ab16b6 0xfac2e3808917de 0x226a165c2cd0a0a) (w 0x19a2721c2cb18d6 0x288a12dc25b0946 0x16bc79985d3086a 0x1d6c27983eb114e))))) (q (q (q (q (w 0x29c409683749c8b 0x3a4c5e68a890caa 0x16c445387111396 0x288c2c38baf094e) (w 0x35a45a188390aca 0x391444d87d51522 0x1bf431f887f0eb6 0x81a1bac6331142)) (q (w 0x24ca544c6570646 0x1ffa5eccbd917ce 0x39163ef880b13f2 0x177c777803b0c11) (w 0x1bd45ec8933083e 0x287c34f889f1896 0x12243f187d91c8a 0x1cbc39582470c96))) (q (q (w 0x1a7e37e83eb0a52 0xe5c1e08b3b1129 0x163434f86d51542 0x14f4450842b0dfa) (w 0x171c2558b5b1462 0x14146208a0f0b86 0x189234fc3eb114e 0x18bc2f28ebd1666)) (q (w 0x6c46f08b429667 0x274c13941b18eaa 0x1a0c68a87510e4a 0x330a139c75510aa) (w 0xa8c5214bd98eaa 0x227c6e78a8e9c8b 0x3544398d0d0096 0x40c6cf89df0f5a)))) (q (q (q (w 0x341c14682990736 0x10fc74c4e4f9486 0x2772738c66b1606 0x283c5ad49dd8e22) (w 0x39ce1668c15113a 0x1f7c40587890d01 0x12b414f864d17ea 0x1eec59346818efe)) (q (w 0x644389817b0f13 0x19345958a1f0e66 0x9bc3e485f09017 0x2a3c1e886d10e26) (w 0xa7c63c84ad12ba 0xf463268db30efe 0x1e943f6826f1609 0x28f442487d70fb2))) (q (q (w 0xde46ca837706ce 0x1cd4340880b07a2 0x1dfc14f8c79095a 0x39cc44d86ff1b66) (w 0x2782340c64d1142 0x38cc3bf895f0f82 0x1bec5148d9b1b66 0x1a04453871113ba)) (q (w 0x2312340c29f0c9a 0x19dc63c47c98e0a 0x1f343e7876f1852 0x64438a817b082a) (w 0x2cac50f87330316 0x21d20bdc4670c9a 0x17c42978a6103e2 0x17a436886d3129a)))))))) (q (q (q (q (q (q (q (w 0x19345cc84670d3a 0x2dba33bc8df0dfe 0x6440f881290282 0x389c3e980248e2b) (w 0x202e46f8bd114c2 0x1b5c38a88750a5d 0x2a3c40585ef1526 0x1bfc46f89ab0cee)) (q (w 0x2e640bd8c411136 0x2e7a0bdc64d08ce 0x1aac6ec89cb0e2a 0x1dd4406846d0efe) (w 0x64432689ab147a 0x1dfc355446791be 0x49c3e081f10f7a 0x34443eb80fd14fa))) (q (q (w 0x193446f84670866 0x644340889702f6 0x229c2d7889c88cf 0x14be1f58b5b0d3e) (w 0x26ac53e87c11199 0x2cac54984691016 0x19340bd88df08ce 0x2284297889b0dfe)) (q (w 0x2a4a0bdc681112e 0x7ac63c44678822 0x1f445fc41eb8c9a 0x2fd45a0452f8f5a) (w 0x252c6f946778c9a 0x1d343a886e90b62 0xf043ac8cb9157a 0xd36242834c8d03)))) (q (q (q (w 0x16bc44a8a810ea1 0x1e22242c7590d02 0xd361a6864d17ea 0x225444d8a811dd1) (w 0x22743ac8681090a 0x644335866f069a 0x1f844538bf103d6 0x7ae0bd864d17fe)) (q (w 0xd9c1bb852f1b65 0x19c43268bff07a2 0x225c0bd829f047e 0x225c14f8c7903d6) (w 0x40c29841eb83d6 0xf46213851e869b 0xad2213cac7196d 0x1ec60f42b58582))) (q (q (w 0x335c019899e890b 0x67c6a047158dda 0x202e0fe82068fc3 0x4c40b0804f1ac9) (w 0x11b43f187910fb2 0x29f429b87811386 0x18341d781030b22 0x15b42b387110df6)) (q (w 0x1c4437d873f0ae2 0x13e2c885c30b22 0x229a0b0c6f51931 0x182c197404f809e) (w 0x18d469b860a8f03 0x2c241e9460b83ae 0xcd47204791912e 0x22940eb860b1d96))))) (q (q (q (q (w 0x1d6c3ea8d688c17 0x212644e887f114a 0x2c245a488df0739 0x2124765439d9072) (w 0x1d6c44b460b8c16 0x25b44eb887f073a 0x18cc66384370bca 0x15f4511857f0d0a)) (q (w 0x2274452860b0ab6 0x252c7ce8cd6873b 0x107c31789ad08de 0x227c37a85e51d7a) (w 0x1a74306887f02f6 0x1a64517881282f7 0x300c6a983ef130e 0x18dc37a85e51ad6))) (q (q (w 0x18dc7388ca68c17 0xe7434e889d02f6 0x2d62342c8a7009e 0x10444a681030b4a) (w 0x15fc3428be70a3e 0x182c44f877d1072 0x22741ce869d02f6 0x13e45386fb009e)) (q (w 0x13c1cec3eb1135 0x1f8449d404f914e 0x13c42a81c903ae 0x34a4128820c8c17) (w 0x18c475181a10426 0x315a106c1d71aa6 0xe5c09383d700ce 0xbac5548d2f112e)))) (q (q (q (w 0xd5c75187e11026 0x182c07b820d0c6e 0x8360eb804f10aa 0x1594635857f1139) (w 0x373a1abc89b02ae 0x824547876b0096 0xd5c3c88b0918b2 0x68412a8253113e)) (q (w 0x8e431b81e9042a 0x3d545e2812700ce 0x1daa305c89b112e 0xf5c40e8c5900d2) (w 0x3d5430582830572 0x45406380cd024e 0xcd444b81d701ee 0xae605e8239041a))) (q (q (w 0x57c05480451af9 0x94c06a83570256 0x1e447aa812304aa 0xf5c0338283042a) (w 0x7a444d8103024e 0x11644b83970c6e 0x114054c43b0e91 0x2f417582b9065e)) (q (w 0x83419a81d7009e 0x3040af42538c6e 0x226c0818123008a 0x1941cb80a90132) (w 0x1dc1068335065e 0x10fc31b89870dde 0x244a022c04f03ae 0x35420885250ab6)))))) (q (q (q (q (q (w 0x45c44d8d9f129a 0x1ed437085df008a 0x10fc4c38077188a 0x18dc0eb804f1a06) (w 0x3542108040808b 0x19ac3c040658246 0x3dc1eb86a7072e 0x399c44f864d00ca)) (q (w 0xa0c1278251114a 0x67c03d82151c26 0x8a412980451026 0x225c31b81d710aa) (w 0x226a022c20d066a 0x10ec2c380658a62 0x1a445ae8da90856 0x192054c04f10aa))) (q (q (w 0x25b42c3853b0856 0xcbc07b89951b52 0x25c40eb86371d42 0x1960278855008a) (w 0x17bc14c828d0a5d 0x227c32686a70d4a 0x2964797817d0bbe 0x1943358683114a)) (q (w 0x225c05482370682 0x3dc4ca820d066a 0x75c31b8ea1065e 0x13c42a804512e2) (w 0x1a0c03240a9803e 0x34453740c1809e 0x26546818c031026 0x75c31b8ea1065e)))) (q (q (q (w 0x13c42a804512e2 0xa8c270821482fb 0x2a435381b70506 0x19ac0be889f0c9a) (w 0x225c31b81d700ca 0x2294022820d066a 0x237c61a40458182 0x161c44e8a7d15f2)) (q (w 0x2b0c3a981030eaa 0x188c0ef86e70dde 0xcfc34188550f6a 0x226c37f8633079e) (w 0x21fc0f588a5009e 0x2dbc6cf4065808a 0x192c51440a99136 0xa0c4d284f70d86))) (q (q (w 0x2a401f8a43103a 0x13c31986830ee6 0x11443f81eb114a 0x7d41758642807f) (w 0x7c03781911026 0x10fc4d588df007e 0xf3c19f80650856 0x11444d86ff10fe)) (q (w 0x13f463d8752807f 0x18cc4e840658dd2 0x229401f88970153 0x21fc027885503d6) (w 0x18b44e8403f808a 0x10ac29b889c8183 0x226c45282cf02f6 0x5f63ac8cb882f7))))) (q (q (q (q (w 0x215402780c102f5 0x18bc022803f113e 0x171a060c03f113e 0x27644e241918ae2) (w 0x10ac0328721046e 0x1a0c3168bab14ee 0x1bfc2f2804f10aa 0xfc44f86f51136)) (q (w 0x2ccc598860080cb 0x229414f862f083e 0x30444b86f500ca 0x227c2f2804510fe) (w 0x13b4612403f807e 0x514319843b1efa 0x3444f81eb114a 0x114027803f10fe))) (q (q (w 0x234c70b889c80cb 0x13c01f80650e4e 0xb345078144807f 0x3444f81eb114a) (w 0x1104511406590fe 0x1d543928f330ba6 0x19444e8d150b5e 0x3444f81eb114a)) (q (w 0x18cc139400d90fe 0x16c41f48df280cb 0x27544528d1500ca 0x42c09840c19136) (w 0x2f0c257816702ca 0x24743d685670f1e 0x2f142e18c9715f2 0xf5c14f829d050a)))) (q (q (q (w 0x226c060889d0b26 0x225c43f8239001a 0xfc1cb8d350782 0x2d8a006c04f008a) (w 0x2be42f1403f87d6 0x40c6cf842f14fa 0x11fa022c5370b26 0x224269858d09ae)) (q (w 0xb3416585c30b8e 0x1bf45e280451136 0x1ddc2e340459142 0x3062b88379009f) (w 0x11644e800d0089 0x226c3978bd51b9d 0x288c2bf8f471612 0x3602085c0450aca))) (q (q (w 0xe4c11c8dcf021e 0x1e9c3c48da91136 0x2fc428e802d0dbe 0x19bc2088a290f82) (w 0x2e74326866b04da 0x178456d893703d6 0x5dc5ec889f114a 0x1142c3830f0216)) (q (w 0x1bf442a803f114e 0x2e72085c00d1142 0x227c45285e11506 0x2292087c17717b2) (w 0x98c3a78f710eaa 0x1c3c1ec83d3072e 0x2c243978733028b 0x14b408785650afe))))))) (q (q (q (q (q (q (w 0x10ac2588f331136 0x161c00688a10216 0x42e01f88a7008a 0x10ac7a38a230f4d) (w 0xfc45385af0a7a 0x156c551410f808a 0x5960bb841f19b6 0x10ac0b3ce6108b9)) (q (w 0x43c085889b069a 0x2c240a2872e841b 0x2ffc5ec85650afe 0x51644f85e1129a) (w 0x83427989e31149 0x10b40b281450822 0xfc453834d0856 0x43c44d810b008a))) (q (q (w 0x39e20b2c00d1142 0x120c298820d9eaa 0x16c46f981031952 0x226c53e81650b56) (w 0x3445086fd021e 0x42c022803f114e 0x1ac402e84ce8217 0x10642e988131be6)) (q (w 0x118c22e85110842 0x17628385090e4a 0x104420f8145114d 0x141c6aa845d148a) (w 0x161c29a842d0856 0x226c07b86fd0a66 0x228408584fd0a0a 0x156c727410f801a)))) (q (q (q (w 0x2d1422e88391612 0x229408788130842 0x14cc2c3850900ba 0x3dc37e85350856) (w 0x42c27e85051136 0x3dc18e800d1142 0x1ec19f8a7880bb 0xcfc4bc410f8016)) (q (w 0x43c409807700b2 0x14241e7800d10aa 0x1902087c05d0216 0x107c4538df301ce) (w 0x117401f85110832 0x215419f8e6908c6 0x43c00686f1079e 0x141c28488131aaa))) (q (q (w 0x10440a241658216 0x10b42c3845d1e26 0x40c29a85330856 0x35540b2803f114e) (w 0x141c28484fd1026 0x3445086fd1136 0x516087810b0a0a 0xe5c19782050651)) (q (w 0x10845a28e630f22 0xf3c08781450016 0x42c282800d0de2 0x1caa022c04500ba) (w 0x1762b685c10912 0x14dc0818a7d0419 0x15b42b3810b8b26 0x2284087c6fd18d6))))) (q (q (q (q (w 0x1a7c44d4145801a 0x5160228897028a 0x26d20b2c07b1bd5 0x96439687430da6) (w 0xd8436481030c96 0x229c65c83b90e4a 0x2154162863f0622 0x1d6c00688a10dfa)) (q (w 0x51444e8045112e 0x225c3ea81b0840b 0x21fc0a2889d008a 0x18e444f41b1840a) (w 0x229c188820586ea 0x11444b800d0362 0xe740d8c145113a 0x198410286c884a3))) (q (q (w 0xf043a886891be6 0x1c7460685af1bf2 0x21540d8889b14ca 0x9444538cb90e4a) (w 0x227402288970eb6 0xac412641b1828a 0x2452126c7591bea 0x16c46f98a2309d6)) (q (w 0x2432128c7591686 0x1f5444d8505111e 0x22743ac8cb904a2 0x21fc0f5889f028a) (w 0x22940228897066a 0x1e2c45342538362 0x94e00681b104a6 0x3004375843515cd)))) (q (q (q (w 0x3d1c511427394ca 0x225c14ec505097a 0xa8e0a2889d008a 0x2c0c49087cb0f11) (w 0x280401688a70e22 0x104428e8bf11996 0x1784151889b173a 0x225c326800d1142)) (q (w 0x227c0f5887f008a 0x22940a2889d02ee 0x3c9445342b18362 0x228456886970d02) (w 0x6c44528045112e 0xa8c44d8253001a 0x227451182b10de2 0x282445342b9828a))) (q (q (w 0x198c3ea8e2104a2 0x7ac44f8a210c96 0x225c450885510fe 0x340d888a5008a) (w 0x1b8c151889b04a6 0x37cc20c84eb0dda 0x227451182b10a0e 0x175215cc2b9028a)) (q (w 0x34450825113f6 0x6c44528045112e 0x227415c84e308f2 0x1d64453433f828a) (w 0x14cc2c385a50ba6 0x138c15884fd0206 0x1bf4151889b0572 0x51444e800d1142)))))) (q (q (q (q (q (w 0x3222158c045112e 0x1c3c38e872f12aa 0x229a1abc3c11b6a 0x172c2e883571b8e) (w 0x226c12988a510aa 0x3445081b10546 0x11444b8145113a 0x3872129c2b10aca)) (q (w 0x94445383110efa 0xac42bf883904a6 0x51444e88a10dfa 0x6c44528045112e) (w 0x11e4151889b001a 0x8c4e442538572 0x2d4413481f703e6 0x2ebc3dd895f0f26))) (q (q (w 0x272c41c87cb0ca6 0x1c4458189211a12 0xcfc45385650afe 0x21fc0f587d504a2) (w 0xae423c84a704a6 0x6c445282a31136 0x228437e8145113a 0x360228897001a)) (q (w 0x156c57e404594ea 0x3af463f8275035e 0x51631c88550e42 0x2c2c5408a990e11) (w 0x22840e081090363 0x21fc44a8757028a 0x7046f14145801a 0x228431782ce84a3)))) (q (q (q (w 0x227c0a2842b04a2 0x2254453869f1136 0x5ea128c00d10fe 0x94423a88a10c5e) (w 0x1a7c44d889f028a 0x3443f8895114e 0x22840dc87b4828b 0x14c45a9884f0856)) (q (w 0x3444a81110b26 0x7ac452869f1136 0x229c43f889d028a 0x5ee23d889a828b) (w 0x2254128c7c71265 0x22540bd8253801a 0x1ed4450417b801a 0x26ac0dc81c10856))) (q (q (w 0x48c7aa8b6f15c2 0x99444d8a7b0212 0x227c0f588a50596 0x229c0a2889702f6) (w 0x21fc44a889d0e02 0x11644e8045001a 0x14c425485fd0b81 0x3444a858f0212)) (q (w 0x42c0e54145913a 0x13fc02e87df0f42 0x14c429980550da6 0x7a4380884f1ab2) (w 0x22740848145008a 0x22742c9800d112a 0x227c3d78676808b 0x22472182531c4a))))) (q (q (q (q (w 0x225416685c717de 0x225c00680451136 0x226c44e869f113a 0x18d413a4045808a) (w 0xfc44b4145858a 0x16bc6ac889a807f 0x11400688950b0e 0x229c022806502f7)) (q (w 0x3456b403f807e 0xfe44b803f00cb 0x3444a81c118c5 0x225c43f803f1142) (w 0x2bcc1cb8c4e807f 0x1d54006889510aa 0x7ae44b80450b5e 0x84c10d805903cd))) (q (q (w 0x79e15d863b0342 0x227c49b842b1e65 0x225438081eb03ce 0x19ac01f800d0672) (w 0x228402285af0d16 0x330c20c88d083d7 0x288c279863f1a96 0x1d5401f868903d6)) (q (w 0x27d470f41eb808a 0x1143aa8065007e 0x229a0f5c89703d6 0x2cfa129c1eb07d6) (w 0x226c08489511372 0xe8c129800d112a 0x225445081eb114e 0xe720f5c00d112e)))) (q (q (q (w 0x225c44a83a319fa 0xfc0f58635001a 0x1944fa86c684a7 0x1d5468a86830e4a) (w 0x7ac31a8253114e 0xfe0228897007e 0x57a032c29d0089 0x139c3988099027a)) (q (w 0x192c6cf8b3f0856 0x1d44362870f072e 0x16c441c89a90e96 0x156c511857f0d12) (w 0xfc3ad88550aca 0x3444a8109008a 0x1d6c2d88eea827b 0x330a0f5c045007e))) (q (q (w 0x94e022803f0eb6 0x39e40e5887716bd 0x6e427f84830f3a 0x14c42998df30ed2) (w 0x16ac0bd83fb109e 0x3d5432382530b0e 0x7ac0228123024e 0x19444d8109027a)) (q (w 0x1c0434e88a7007e 0x94a09ec00d112a 0x4f4006889507e6 0x7ae27783868397) (w 0x254433581ff1395 0xfc3ad83b5040a 0x4f40068895008a 0xfe0e5855b0aca))))))))) (q (q (q (q (q (q (q (q (w 0x26fa09ecde10089 0x229428385210dea 0x1142ad84d1007e 0x13c42d58b428397) (w 0x7fe022875902de 0x2ffc36b87fb0a65 0x104444f894d0c9a 0x191c06a851f1a1a)) (q (w 0x20744f68127123e 0x4242ad870103fe 0x225401f88a51136 0x72c6f941ff801a) (w 0x247c06a84eb09c6 0x3444a889b008a 0x153a0e5c1ff112e 0x11400688950156))) (q (q (w 0x161c1e441ff8396 0x226c006889503fe 0x2d0c403891483ff 0x816022875902de) (w 0x72c10281ff112d 0x34682889483ff 0x81640e803f114a 0x39e450341ff83fe)) (q (w 0x32a41fd83b10c8e 0x49c7aa884f0a62 0x4f4088848302f6 0x24542e987d50b0e) (w 0x225438081cb1136 0x7fc44b8759001a 0xd4c395413d808a 0x1eb423683b10ca2)))) (q (q (q (w 0x35c32387730eea 0x48c0938f551952 0x20e45d781a90212 0x1594511857f094e) (w 0x3444a8701027a 0xfc45280451136 0xe8458a8f66827b 0x4f609e88a682f7)) (q (w 0x4f20bdc17b112d 0x1120e5c04505de 0x138c60541ff89ea 0x341444b875909d6) (w 0x3444a81ff103a 0x4f402285af114a 0x72e453803f0396 0x2f920ffc4791811))) (q (q (w 0x22542ed876102de 0x229c09e85af001a 0x5ea0e5c1cb008a 0x3444a81cb0eb2) (w 0xfc4528045114e 0x19444b4045840a 0x2862022c13d008a 0x150a022c045001a)) (q (w 0x3d3429e8be9187e 0x22541f9866b001a 0x2c8a032c045001a 0x19444d8045001a) (w 0x1944b5804480cb 0x22544b0800d112a 0x196022803f001a 0x10ec0228aa71135))))) (q (q (q (q (w 0x3444a83b500ca 0x1e2c022400d808a 0x882006c03f001a 0x8f41d3403f8902) (w 0x25dc5c6891d0b8a 0xf5c5248a3316ea 0xdfc46b40458752 0x4f66dd88dc80cb)) (q (w 0x1a0c2f2862d03c1 0xb245088cd082f7 0x28d400641cb8506 0x221c0bd813c83c3) (w 0x18cc1a5413d915a 0x2b24006417b89e6 0x8f62798e28840b 0x235a129c48b13e5))) (q (q (w 0x28d4533800d193e 0x21a14ec36110ca 0x3142151c5ab0b62 0x30ac00b42b181f6) (w 0xd1c5b742b99946 0xae01587888597 0x9a166c1c10e11 0xb3e06a85291266)) (q (w 0x1ffa177c71b0e9d 0x1182188c95f051a 0xec472c433f9602 0xd2e54284ba868f) (w 0x321a9c57d07a1 0xb743fb435791aa 0x147c2838ea886eb 0x31d460c43878a42)))) (q (q (q (w 0x16cc0ff43939d4a 0xe9e0388bc6873b 0x24ba1e4c25317a1 0xfb434343e981de) (w 0x10be0c78aec87d7 0x88223dccf11201 0x16bc796839d18b6 0x141413e88eb1bde)) (q (w 0x180c21e8c2088ff 0x356c6628419052e 0x2522244c505122e 0x12be38d85b3130a) (w 0x33142448c1918ba 0x11fc670884b1ab6 0xb5413e8505122e 0x175c2758ea488ff))) (q (q (w 0x212c0b6857f0bba 0x12c64758def126a 0x1b4c27f805d0215 0x12f638081090a66) (w 0x12f226bc36b16d1 0x11fc47084b10b26 0x399223fc8f908f6 0x3640708a070b26)) (q (w 0x42418d82690456 0x12f6380892705aa 0x61c0c78ebd11e5 0x183408484bd0496) (w 0x63c12544bd8e02 0x16cc60c424b8e02 0x1a3c5ad848909c3 0x92c44886370c52)))))) (q (q (q (q (q (w 0x183418d81b914b6 0xb543808ce11096 0x12f447081010876 0x15fc2eb447f88fe) (w 0x11fc25844bd82da 0x1594061447b88f6 0x1ca4430851e88ff 0x1c047ca44b18aca)) (q (w 0x16cc69244e785aa 0x23e449b88f289e3 0x14be53f89008a5b 0x23ac6f78a870725) (w 0x14d62be89588727 0xc2c495803315dd 0x2404388872f06c2 0x30641c9856509c6))) (q (q (w 0x1bc427e85070a3e 0x3cc498842106a6 0x110a019c6f90b7a 0x1c6436c86d71066) (w 0x61c32a89730be6 0xd841c0830b1396 0x240425387110e5e 0x23cc1c98c191096)) (q (w 0x15dc2be857f0822 0xb7c0fd8d130aca 0xcc30180eb05ce 0x11ec2de800d0df2) (w 0x1cfc5d786ba8067 0x195c32a83b50e7a 0x240447c871117fe 0x23cc60c839314ba)))) (q (q (q (w 0x212c2b285770822 0xb7c0fd8d131296 0x1c0437c8b6501d6 0x180a221c50d0b7a) (w 0x2384221854f983a 0xce23d800d0066 0x37140e281c11915 0x24cc52088f30822)) (q (w 0x1be4080870101aa 0x1242221c8f9001a 0x94c32a85ff010a 0x1eb453887730ae6) (w 0x167c71588f31512 0x183c16d889100ce 0x47c485873d038a 0x1d9c5b083191b76))) (q (q (w 0xed4080870104fa 0x252c15c40858e22 0x156e00686f90a0a 0xe4c4be85771a35) (w 0x14bc1c9c5bd1bde 0x11ec019855b11c2 0x15f420c885a8067 0x144c1f18a028a5f)) (q (w 0x30647758d3b0e9e 0x24046f7852f1d4a 0x141428388e114fe 0x16f413e86e90de2) (w 0x2242289c6f90202 0x9f47bc855b93da 0x10e422d45c18df2 0x23843d185c08ba3))))) (q (q (q (q (w 0x15dc60c8693122e 0x1be44a5816f105e 0x36846cf88e08b83 0xb7c290860301aa) (w 0x170637c89310b82 0x23e422181c71b89 0x35429085cb16b6 0x238400686f90202)) (q (w 0x1a408f444394fe 0x2d6c04288f88bbf 0x5b442585210b96 0x29fc47085df0df2) (w 0x40428985c11202 0x180a042c16f105e 0x110c04280eb0572 0x17044808a7f11c2))) (q (q (w 0x1be428989311296 0x11ec0198101001a 0x4242fe8c6a8067 0xcc47588e108f6) (w 0x4a435185c6810b 0x246c4804443887a 0x14145db8d5b122e 0x1dac26c87e28a27)) (q (w 0x170c034806d0b2e 0x15942c28547024e 0x180c2908ced017a 0x40437c8c1d0a0a) (w 0x36c22e0c8eb0a26 0x25fc4ba88f908ae 0xaac0e888f3087a 0x336c2e0822f04be)))) (q (q (q (w 0x19c0348f791482 0x1be428280d51122 0x9f409189ed024e 0x144c42581010e02) (w 0xcdc2ad445791d6 0x21222bc10108ae 0x15c4425425184a2 0xd841c686d50e5e)) (q (w 0x6140dc83fd17ae 0xcdc38089890432 0x212a1fec91b1202 0x2d8406b839714e6) (w 0x23e42f08c051afa 0x48c7aa83fd0c6e 0x49c19b82c300fa 0x94447980271122))) (q (q (w 0x1c040808457105e 0xcc475847b001a 0x35f2128c0850a52 0x37406b85e1180a) (w 0x18dc093812311f2 0x17fc5e143fd83d2 0x16345eb85c70daa 0x6e42b885c30b2e)) (q (w 0x40447983fd0432 0x5a403e884b1c56 0x23ac380827d014e 0x3419b82510066) (w 0x27641af43fd88f6 0x3de21afc237030a 0x180c10c81d1142e 0x241c37c89631e2a))))))) (q (q (q (q (q (q (w 0x9f40808173071a 0x341288033066e 0xbca0e8c3fd08f6 0x97c3788c8b0822) (w 0x35421e8389060e 0x48c4b180690c06 0x1be4093838d120e 0x23ac38081730202)) (q (w 0x20bc006833703d2 0xe260338b7285e7 0x18dc47988f905e6 0x11ec1fe81d10c7a) (w 0x74612880850066 0x3de4480814706bd 0xb940b986f91236 0xaac4aa82b70586))) (q (q (w 0x3413e81d107e2 0x94401988eb08f6 0x4041678122828f 0x23ac04281471122) (w 0xce23d800d0066 0x4543018a171589 0xcc439180f7022e 0x21613e835905c6)) (q (w 0x51e5578af91095 0x21604288e10b26 0x320e8c33112c9 0x94601988b71b5a) (w 0x35bc6df8b0d028d 0x51e00682e30662 0x23ac0a382510c05 0x7420a3c033116e)))) (q (q (q (w 0x3413e81471c7e 0x2dba0a3c033116e 0x1ac037850115f2 0x40c4ef8c8d0246) (w 0x51c44880270b26 0xcc45b800d010a 0x15c4512414791d6 0x23e20e8cce106fe)) (q (w 0x24cc18988f310de 0x3fc06a88e117a2 0x136407b810301f2 0x5a441789ed1a16) (w 0x51c44881d11096 0xbac301425191d6 0x294c256852c859f 0x17142b285691786))) (q (q (w 0x10ac37e85c3123a 0x28c42a088f90b0e 0x29c4f885050626 0x23ac09d80df02e6) (w 0x2b4450a85b8814f 0x1b940a4814d029e 0xfa466280ef0dbe 0x9f478a86030842)) (q (w 0x265c09982208293 0x5240748f6514c6 0x14143a280a71096 0x94401988b704fa) (w 0x42c68840a7828e 0x171448e84a90096 0x3d542988a7d0217 0x4ce0818cb3024e))))) (q (q (q (q (w 0x23840a3c6ff0b26 0x14da053c8eb014e 0x1bfc2c98cb30216 0x13c2085cf55024e) (w 0x3064662851f1ea6 0x122428289171ab6 0x35406c810b11c2 0x744425827d0246)) (q (w 0x52407b8c948293 0xcd471a875d0782 0x29c01988b704fa 0x53647581d11096) (w 0x28c424485b509c1 0x23cc2f08a88829f 0x2e342b38a5314e2 0x170c48e8d5b1286))) (q (q (w 0x364c2c38ce91202 0x28c4282814f11f2 0x3dc08188e10626 0x270c2568486829f) (w 0x1bec2cc89431672 0x1da43ba89010fd6 0x3d540a480d900d6 0x53c4f68123024e)) (q (w 0x744425814d1122 0x5264758033116e 0x2c947008b71174d 0x2b5437c8a35060a) (w 0x9f456e80850eba 0x216475833105c6 0x212c08a8cc111c1 0x45c2a7414d955e)))) (q (q (q (w 0x212c0a68cc111c2 0x21401988b7155e 0x22dc0538149001a 0x2c1a042c8eb0066) (w 0x123c63640a785c6 0x34fc103818f0eca 0xdfc576882d1b32 0x2a720a4c00d01be)) (q (w 0x280c3208a351c42 0x1be40798f31164a 0x26ac0a4833105c6 0x11941c9842b1202) (w 0x13d40b78079187a 0x7c37f81e904fa 0x5265a2884b0842 0x20ba0a6c3310019))) (q (q (w 0x3208ec149023a 0x104c3b541499c2a 0x29c44798d0110de 0x3a340bb81430f52) (w 0x24945e684fd1b4a 0x2e3453e85330a62 0x40c2d28ca9194e 0x5b42bf83931202)) (q (w 0x1bfc00681491096 0x7a42f484be829f 0x94637c82e30662 0xbce031805908b9) (w 0xcb402b806108b9 0xfbc20f8d5505e6 0x180c12888f306b2 0x7a413e833102c6)))))) (q (q (q (q (q (w 0x47645b811d029e 0x294c1978ae511e5 0x23e4552857d072e 0x161c21582211202) (w 0x298c469894100ea 0x9f417581151b1a 0x1904232414f8a0a 0x36ac018843b04a3)) (q (w 0x1084275857d06a6 0x3421788f286a7 0xe4e5a2884b183a 0xfbc37a894b1831) (w 0x1d140a786030726 0x180a0a7c5051e8e 0x23821c9c117022a 0x47645b811d029e))) (q (q (w 0xbac6c68acd0651 0x2404435843d0c06 0x53e19a82730726 0xe5c1e08aa71201) (w 0x180c175832884e7 0x9cc19a832d03aa 0x215a1fec14f11c2 0x5546878a67039e)) (q (w 0x104e19a816d0afe 0x21cc0fd87991ded 0x367c0068c051eaa 0x1784209884b1c2a) (w 0x34bc66d88f911e6 0xbac06880c7019a 0x9cc37f833504fa 0xff407b814f11c2)))) (q (q (q (w 0x1e6469844139122 0x23e406e88730bc2 0x118c31b8e151b3e 0x23cc2bb84111aaa) (w 0x224466d85210a46 0x15fc42540438086 0x3b7c3d185210086 0x3c540ea806110ae)) (q (w 0x9cc19a84130c06 0x22441fe814f11c2 0x25547ce82108087 0x6e46fb832705d2) (w 0x9f4215843515b6 0x3cca0a7c07b066a 0x38ec60c82738b5a 0xaba1fec07b14be))) (q (q (w 0x53c1fe42af8c7a 0xcd415788f311f2 0xcd431b8dec829f 0x345a28ed8855f) (w 0xabc0a788e1014e 0x224419a804300f6 0xcc04288b7023a 0x12142fc86688067)) (q (w 0xb1431f8caf02ca 0x10e279875b066a 0x3dfa042c5af1a59 0x3884391832d0eda) (w 0xe541a88cb6814f 0x1ff473f411d95d2 0x59618e8e3a829f 0x16b42d4853b0022))))) (q (q (q (q (w 0x3c4e680a701ee 0x127c334431d8eb6 0x109c171811c86a3 0xfc465786c50c66) (w 0x30921cac4f30eb6 0x1b1a1fec6330876 0x104e2798c330d36 0x10be34d898104e5)) (q (w 0x115e21a85ad099d 0x113422a8a170081 0x4403a8a5f01ee 0x198412d825708ae) (w 0x28c209842f0d8a 0xf9c71083c1077e 0x2c54d814f02de 0x13cc1fe800f0eb6))) (q (q (w 0x10bc362447b8086 0xefc1ed8259090b 0xf6e279875b1c42 0x121e15983f11edd) (w 0x1b141ca8225085d 0xe563ad840509e6 0x9641a8831d1985 0x121c1ca431d8eb6)) (q (w 0xe564e6875b07b6 0x29943a886eb084d 0x34ca213c3c10b5e 0x4740d688cb0062) (w 0x53c1ca8259063a 0xff4213800f139a 0x4763ad804309e6 0x3034209863908f5)))) (q (q (q (w 0x4741dd83bf07b6 0x10c007875b084e 0x1b1208ec4f307fa 0x177434d8011093e) (w 0xf841f1892d00ea 0xff43ad831f077e 0x115c7cd414f89e6 0x127c6cb816f0146)) (q (w 0x81a051c00b06a2 0x14ec0b241ad86fe 0x198411b88cf01ee 0x330c65a85a90022) (w 0x1d6c00786ad0146 0x2c0f2811d029e 0x13cc1fe86390086 0x3c3ad8413090a))) (q (q (w 0x42051c4f307fa 0x2a3454585dd0b02 0x3e6a0b2c75b02da 0xc763ad85cb18b6) (w 0x20da18fceb71125 0xc7c1a8c1ad1d6a 0x23ec3e288f4863f 0x19ac0178e9314aa)) (q (w 0x161c6c986c5094a 0xff445a841d1986 0x37c42f402f89e6 0xe56426889311ea) (w 0x211c42282f517e1 0xe540d6820706a2 0xff445a802f0c96 0x330c2d4801109e6)))))))) (q (q (q (q (q (w 0x100c0068043063a 0x28c279816515d2 0x4740a7875b0662 0x28e21a8272805f) (w 0x17742d4857d0021 0x47401783f50bb6 0xbe3ad84f30146 0x16bc65c8c5b0021)) (q (w 0xbe3ad80a3005e 0x47637f86fd11b9 0x11220a7c2bf06c9 0x15f46d585bb10c6) (w 0x1d6c237847318b6 0xbc005800f09e6 0x32e466a801082cb 0x349a139c75b0782))) (q (q (w 0x147c22480310c66 0x13cc00885771b56 0x281218ec4210016 0xfd46564395886e) (w 0x272c47143db87ce 0x95c02080d51b3e 0x1154325825b0cd2 0xf6c36386c51572)) (q (w 0x176c661856514b2 0x13cc3ad8c77098e 0xe5402182730016 0x2aaa020c421063a) (w 0xd841bf800d0662 0x398442088e31252 0x1046d5845d0aca 0x9cc2798b450842)))) (q (q (q (w 0x176c2aa85dc8083 0xbc0b280408087 0x2a5c0a4402f8066 0x8f422e807f02de) (w 0x386c0bd84090816 0x335424080170036 0x13cc3ad83c11972 0x102420581668083)) (q (w 0x13cc24080170036 0x59e279816682cb 0x50c41b886f1089 0x2f346ae834306fe) (w 0x1c445528e931252 0x377a11ec6ff0fea 0x8f400683311c16 0x146428b863f0c66))) (q (q (w 0x59c208841f1306 0x15942c384c9098a 0x13cc3ad8d690bb6 0x32420b3c4a71522) (w 0x8f619882e30df2 0x205408189ed106d 0x3418ec0df04e7 0x18e46cf80d5047a)) (q (w 0x15c19643958c7e 0x388445d83e180b2 0x382c501823d08ee 0xcc417186f902c6) (w 0x5bc13987a30292 0xc9406941499522 0x364409b83ff05d6 0x3de4114825908ee))))) (q (q (q (q (w 0x118c28c866900ee 0x330c20f85110a2e 0x3a142648d4b098e 0x30c470f8e0d1d2a) (w 0xe540a48335058a 0x59454884f30eb6 0x2a44020816702de 0x75c67a413782ca)) (q (w 0x19a411282570d36 0xb1431f8e1f1c1a 0x188455641498eb6 0x2dac75f416583be) (w 0x189c03f86e10026 0xc74091416788c6 0x349c28d80d301ee 0x1fc00682eb145e))) (q (q (w 0x10fc30f8ac108fa 0x89c12b825902ce 0x15742838a910cd2 0x275c0b28cc30abe) (w 0x2e5423c83ef0292 0x34e279875b0aee 0xfd450a89ff1819 0x1040698caf07e2)) (q (w 0x157427980431522 0x1d6c2bb8cc30abe 0x1afc11286688087 0x1d6c4eb80430d36) (w 0x11e4548804109e6 0x17fc6fd404187de 0x29c42b982530caa 0x2e541ca80408087)))) (q (q (q (w 0x10654881370aee 0x275c319804311b9 0xebc1498e930cd6 0x20944438071154a) (w 0x236c0a487110b0e 0xfbc4718cc3172a 0x11e42a38cb90aee 0x2a4442084f30eb6)) (q (w 0x15cc2b58b288087 0x34e4e58bf117fe 0xa0c19683cb0d89 0x1c422e81f900ae) (w 0x200c412843905e6 0xcc46ef816302de 0x10442f68aed001a 0x210443284f30eb6))) (q (w 0x4de32588871522 0xfc434680a10501 0x27dc40183dd146a 0xcc46ef86f902c6) (w 0x21bc4b9800d030e 0x50c88710ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17047003262),(2,18135842856281024290144260),(3,16108069005),(4,220453289377796),(6,1474612),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,178125984538633),(19,1026920227353051177),(21,405366852517666837),(23,1013416031312453744),(25,16107708528),(30,134155184259205),(31,981902930092851399),(32,4888617852182789483555068765405271),(33,596755109093544402160635535446),(34,572022030372421697),(38,127556637491281),(39,3579082730948629372988),(40,515045322516465967765447049350),(41,463924641380319239),(46,67076719624269),(50,30240126771220),(58,123709756727446),(66,633902378027459205012183679138),(67,981902380337037398),(68,6174548013),(69,8117414157133615865989),(70,8707854109071897665669),(73,66498484113164671900614789),(77,72846340790325854235574436),(78,26941189210134),(80,2687546086114216757106796304060108041030910020),(81,15101255887),(83,633883637574137179031827873942),(84,9408924972108614131874),(85,1013431975908974737),(86,364827307971584009),(87,6778396717),(89,1085494518890553540),(96,436898647113211933),(97,454914143926263849),(100,120960306020489),(103,1099010815733571789),(105,38387379733410689751261213),(114,8523358267),(115,1148550411231920335),(131,1098998719695790228),(133,53332152598546),(134,47832917008412),(135,6913007703),(137,12396716474023572766736),(142,15436791927),(150,2878034374362090676251),(153,64877696368727),(155,22016377537447663674218875322860513162915325067333),(156,490930293943975942),(158,5172611205249010710550919363870782),(161,33854018585804027250196524),(162,9408924972109620846761),(163,794711),(166,106115288719412),(167,9445818460806594437293),(168,3800421125340654764054),(169,66498963579883003948712076),(173,1026940575633997924),(174,6375858196),(176,1085497268072390820),(177,101167217836179),(181,140752589136017),(186,80273342496881),(187,15369732306),(188,120960373399685),(189,9408924972110761697442),(190,1148541614736023735),(194,140200686117036),(200,6510215197),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(212,62128581353501),(214,69826236555293),(215,810742502202318980),(216,633902372935536255949309526038),(217,1026915284316102788),(218,1026919682362613892),(219,1026919682631049348),(221,17531453724441157293981700),(222,125909182161044),(223,56630687965263),(228,77075810226505036154028182),(229,596751783588143081378776801321),(230,88859811120687052333850660),(232,6509994013),(233,9408924972660719100111),(238,127008962437301),(240,869298643609600052),(241,32946955232168386857746478),(242,1035923583082487942),(243,596756620619618681836570779817),(245,77380144817427818669801641),(253,13154820243),(254,7315398701),(255,9445881515601102094555),(256,125908846616709),(257,34156250045217882449068076),(258,1031430430090666036),(259,8523710524),(260,2271845296823081182909464154619908),(261,62129789706317),(262,31133160660864922755973138),(263,17531343052985563626119172),(271,9002961468658854166676),(272,981902929958592674),(273,220455974060076),(277,3763527634444456624148),(280,846777897163571348),(281,10939277373),(282,8892402629996791210129),(283,102266259734690),(287,55528558764037),(289,486444289657118765),(293,454893802491289622),(294,5172608728159231565936791244767389),(296,72544035706086734280589448),(297,8187912261),(301,15906668685),(304,62127776063527),(306,3691323399),(307,4685977453959947206716),(312,631425288912419899384035377314),(314,77077913376038258994585776),(318,1966243),(319,131957436235919),(323,1783457341564592145),(325,277325772619590373231521382449),(327,6174449693),(331,120960037658771),(333,62129185398829),(334,7896075762191297069111),(337,9408852910117939150934),(340,8523620381),(342,837766848812695697),(343,1040437629076971656),(344,255033179546539802133392449540),(346,1085469776657268881),(348,1013428127752880263),(357,15717548459156403866714118),(358,495452587550908438),(359,1080964527896445060),(360,1819524072808636460),(367,14765432979),(368,896314743211597958),(374,14832771169),(375,1153061707239350462),(377,114362363994247),(383,752170964343382110),(385,846777897163456660),(390,1876131),(392,2211030262009598127979195036737580),(393,15503909014),(394,34088551759894),(395,77380144655275140729553056),(399,76775202017517070702780436),(400,9002857884217955877011),(401,55531914371117),(415,70126220901793329763860616),(418,531458295094239254),(419,252558810625198520023753236484),(420,139652338819101),(421,4686004481607575781446),(422,6308945990),(423,105016045478050),(424,68914970526673997473947668),(425,72543961905603489454948485),(426,594281345004146879235148103814),(427,77078282130749906077515828),(428,8449478085502700003490),(429,73751559374979633022943380),(430,67077793030189),(431,631407757643117854173751951514),(434,9445818460806594298029),(436,860252403705225238),(442,2029371555881054167044),(445,55531914305541),(449,27203708975711765798461486),(451,9003002013150866473024),(452,1122359),(457,1080982120351064196),(462,9445881515601102069975),(467,277317913753082029867968831497),(476,77380661164111953510400169),(484,549477089099792390),(486,14765555799),(488,120960037585029),(490,4353895527686773112879),(493,569510755494376892792799674502),(496,855785096552194183),(500,134154512736389),(501,42540184500305790092577785860467212445),(503,15369773275),(505,14966317111),(509,51682885427219),(510,1085494518219407493),(512,2292152471877200837595484930490372),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(530,125908712800453),(531,5192928277476399803525076832673960),(532,1824005680592560149),(545,7932982731445617000468),(546,9408879933364500881543),(547,9408965510005369061569),(548,1035945575865442438),(552,12818243637),(553,1220745),(555,8781663607213365256334),(563,108309479464996),(564,55531578957860),(565,35667333523754324494532645),(566,224306412503116),(568,923326993851793540),(570,463918595073040425),(571,932334193106534532),(574,986377388634980484),(575,995351047013048361),(576,119860593524899),(585,1076480171736342663),(590,7564052382712138514580),(599,631415919036265032420110344324),(600,5460691160511776464937),(604,38387453479846891496267846),(605,572024230469492830),(606,1153045214564720797),(609,123160135065756),(614,50581092057133),(619,6174498869),(620,6510190609),(627,255033179546553311831286497284),(632,140202431144086),(637,7748515315999771992157),(641,3320801288470640820242),(647,9003029042996780089491),(650,1098998718756454535),(655,14765555860),(659,531458844581601302),(661,314473646385381391720050688063),(663,15101173782),(664,51682885550102),(666,15101173908),(676,6376087612),(678,4353873005292334759986),(680,77077913330981370322133154),(681,423388948615282714),(683,8265060187110150209684),(688,134155116699796),(695,62128917159965),(698,314470925675070932103314489390),(714,572024229798355023),(735,8523358263),(740,1237129),(744,1044949476652384391),(748,9445746397715199426717),(755,15436906723),(757,59380406452284),(762,98966516703367),(763,14966071325),(765,1044958821762605192),(769,131951194325124),(770,1062977070777794724),(782,38718288886954981740343182506581098646),(784,131404995559591),(802,56630687752199),(803,47832446869511),(804,57430728741749067451506758),(807,819750800968704151),(818,131957302001836),(819,131957301805228),(820,130307430383788),(830,906210496653208166023113195598),(842,9372026984762030350542),(845,1144045712428351662),(863,5192925804921273141655915116216513),(864,224307956162647),(870,572019281391935567),(871,69825297104947),(897,38387564169320182141517887),(900,495452587550883862),(906,70126147096801536703266953),(907,463926290647785513),(911,1013431426019033128),(913,869299193969549462),(923,132505782591621),(925,9224471039422762508469),(928,69826371108911),(929,9408924967160811716770),(930,118211594346631),(931,132506722082952),(946,213856219611140),(947,8523276326),(948,216055242866692),(949,218254266122244),(951,213858904293420),(952,60480052568102),(953,222652312633348),(954,224851335888900),(957,3252489),(958,572022031446220829),(959,6778658893),(961,9408924972110560370878),(962,114362968227976),(963,1148541614467235975),(964,405366852517666820),(970,3219749),(971,3252517),(973,3350821),(975,3252519),(977,1220695),(978,216057927548972),(980,217707194990636),(981,8113265934497181412163042532556818),(982,222105241501740),(983,224854020571180),(987,6789217068525882196125),(989,213861052039244),(990,216060075294796),(991,69825901027369),(992,7248535643),(993,122060220711062),(996,69824827506767),(997,67077793497165),(999,3252549),(1000,3318085),(1004,3252551),(1005,3318087),(1007,222657145061452),(1009,217709342736460),(1010,8523358237),(1011,77077913200372033191690400),(1012,756685010740740136),(1015,1026900988382969956),(1017,864771401797632064),(1020,1143994578694602878),(1023,33853944789827131569438764),(1025,963850593599782998),(1028,819735405523927094),(1029,69823350931501),(1031,1035908187637710950),(1032,1008886589873487968),(1035,495452589698629654),(1036,657604719426961424),(1041,47832715681845),(1046,47831507435527),(1055,54429382639636),(1063,423386197419933718),(1065,62125158744081),(1067,1103486374659940518),(1071,486444288650321940),(1073,9408924972109419520162),(1075,118210788761747),(1079,463926291520200745),(1081,222653050953734),(1084,12886466723),(1085,37936372719621),(1090,454900949786730537),(1100,1008928926910300366),(1105,906210194052786850746367066150),(1109,18135842856281025699545094),(1114,1153054011127603376),(1117,132506520920200),(1129,140202833797270),(1131,32989040254996),(1135,5838807047),(1140,1787976883573596178),(1144,67076987822125),(1147,3763563672035219521540),(1150,5838635027),(1151,4353823459645763911687),(1153,4362567735),(1154,67626206666772),(1156,69826907979838),(1157,8523595831),(1159,1148524020670759074),(1160,73753330478608783041503428),(1162,9408852908468268966048),(1163,140202162667727),(1164,463909248217456662),(1165,8523620407),(1166,6510329933),(1167,5838921748),(1168,69826371084375),(1169,1153061708313116883),(1170,51682885394454),(1171,47832917008437),(1172,8523579452),(1173,47834259308599),(1174,123709488226454),(1176,14094344325),(1177,15369691284),(1178,3691421725),(1179,531485236082286662),(1180,201766424133708),(1181,69822255308815611368489092),(1182,56627600588807),(1183,127008962699430),(1184,127008023134358),(1185,69826908110942),(1186,30240126828564),(1187,463901001746030614),(1188,968383332164452484),(1189,134155519803597),(1191,31131795439656287464644612),(1192,8523726910),(1193,130857387729111),(1195,3691421701),(1197,255033179546553315131432206357),(1198,7248248891),(1199,3320765255823988736044),(1202,103366442524819),(1203,77075810226508334890238102),(1204,13758603411),(1207,869295345141883030),(1208,1148522920622260386),(1209,56631627382820),(1213,572024230267854903),(1218,9224371956933029240979),(1219,1044962122311065735),(1221,101166009729078),(1222,8892199939422498898056),(1223,67076383744029),(1224,454896551270359060),(1225,62129185718332),(1227,13758603412),(1228,1044942872199790612),(1229,14832058428),(1230,62126769537041),(1231,127558718603428),(1232,4169455102501000265774),(1233,33854018585810625662386222),(1234,1819489987478298665),(1235,8523358256),(1236,9408924975956904779938),(1237,64877025083411),(1238,73753330478608783041462468),(1239,69217939977471082215030897),(1240,1098993770953416725),(1241,15905800252),(1242,1004367593928802326),(1243,32989040255012),(1245,62129185456164),(1246,69825498636367),(1248,30527775292244086690578438),(1249,8523620432),(1251,454892702644117542),(1253,8523710556),(1254,72846082535910472508784797),(1255,1080989267109191734),(1257,9445818464106941382829),(1259,77380144857964065150599372),(1261,4362510384),(1263,712712),(1264,8523595841),(1266,1085495068646228164),(1267,62129320009796),(1268,15905800284),(1269,77380144857964065150337196),(1270,2751643665),(1271,50581897388052),(1276,110621361578704934185582662),(1278,508966138299514948),(1281,9002839869819446468756),(1282,1085494518890414276),(1283,30829305680793252013326340),(1285,722987208006830026910370938884),(1286,455617248938158362201187606598),(1287,14966071388),(1289,7248240693),(1291,1220630),(1293,4353823453049633685526),(1294,1044961022799282309),(1295,67077793423452),(1299,50581561843732),(1301,73752592509748489774080050),(1302,9371909852130196578344),(1303,1126034062429315219),(1304,14899929238),(1306,869298644079460514),(1307,574473998380395573308752715798),(1308,604172774658092074357392375956),(1309,1044962122512515238),(1311,14765162565),(1312,134154848600212),(1313,4362469405),(1314,8523538497),(1315,1098983874544033844),(1316,8523358268),(1317,9445818464106941358256),(1318,10846928735012546469897),(1319,633883637795502616463772221585),(1320,633902376256405123706014400657),(1321,15369732311),(1322,69521647356557570065367176),(1323,596759340850327303037004316812),(1324,14362534021),(1326,1040455223410835663),(1327,123709756727494),(1328,41786072432646),(1329,118210789040275),(1330,9408965501208202059959),(1331,869298643609600157),(1332,531485236082286630),(1333,1130534363857469479),(1334,6789217052029113639004),(1335,1126026915805282482),(1336,38387490413869084560539692),(1342,64877494984723),(1343,8523538487),(1347,140752589529248),(1348,69825767161901),(1349,9445818456958974943392),(1352,132506252222621),(1353,62129185521700),(1354,13154099221),(1358,8523251547150365376687),(1359,950368930701697046),(1360,77077212210552894013628486),(1362,8523595838),(1363,8523538494),(1364,9408708773487305965734),(1367,106115154485405),(1368,846777897163456533),(1369,1044962122310688903),(1370,14966317118),(1371,69826572509278),(1372,9445818464106740195504),(1373,896315842521899142),(1374,9445881518350417797303),(1375,13154099222),(1376,8117513257767505510534),(1381,1044962121102721159),(1383,1148541614467727510),(1384,869295345343258793),(1385,216057591799814),(1388,66497856797758229383905413),(1390,1148524020133961878),(1391,1148538315932745878),(1392,47832447107091),(1393,1085494518889906311),(1394,91816133959750),(1396,103915929854108),(1397,1153061708312854707),(1398,3557064733),(1399,114362363740231),(1400,819740898450972726),(1402,9445881505698315427862),(1403,77380144655278989489971345),(1404,6510329885),(1405,69823350874141),(1406,14765301893),(1407,77380661380311127124476073),(1408,1040449724644516002),(1413,51682885427238),(1415,127558852305022),(1416,4362526749),(1417,35737819324445),(1419,62125158727697),(1420,454896551270432809),(1421,69826572492892),(1422,508962287257034793),(1423,98414210039863),(1424,118211594469384),(1426,9002857885867424759941),(1429,59380406648868),(1430,62128917282893),(1431,30829748465705265861550086),(1434,7674638256168252833814),(1435,218256749289476),(1436,8523620444),(1437,64875347238962),(1438,450580),(1439,47833453936695),(1440,1837530776884428881),(1442,15100780677),(1443,4353940564784772931625),(1444,2751700997),(1445,495452590638030889),(1446,6510313563),(1447,134155184005268),(1448,572024230804594735),(1449,463922444504588329),(1450,69826572197929),(1451,62126769537065),(1453,15503966423),(1456,64875347238931),(1458,123709488013469),(1459,22542538801169),(1461,9002880406064719110308),(1462,26391030702085),(1465,450568),(1467,4362526768),(1468,14362787959),(1469,463924642386993193),(1470,1098999269451800733),(1471,4888645092304779248445423617441966),(1472,963856088674582614),(1473,981897982156210240),(1474,14765555733),(1475,1144034165945630846),(1476,7674638256169058181253),(1477,108312969494662),(1478,69826907979835),(1479,69826908004411),(1480,8892375587506359509128),(1481,968375087236694163),(1482,1085491220019945617),(1483,968383331761438748),(1484,62129655373895),(1485,9371914363979785339006),(1486,62129185767492),(1487,69826572492860),(1488,19345063877848428137775132),(1489,32644391618763516815966236),(1490,1220616),(1492,6510215247),(1494,4362469423),(1495,6174498845),(1496,531481387656945711),(1497,60480052568134),(1498,1031438677770051719),(1499,120960708944029),(1500,125908846616723),(1501,97926976340410231442186276),(1502,3542180230654153293840),(1503,73751559392992931148497044),(1504,1085494518219407496),(1505,4132476041012858945552),(1506,532539),(1507,33852284393686771224117264),(1508,1148552611329007782),(1509,125908847050900),(1510,572022030171037743),(1511,9371815281487770419216),(1512,342311506240749574),(1513,9002880406064719110292),(1515,64874877435942),(1516,1148550411231936732),(1517,9003020034147653746836),(1518,19042574141505591390339090),(1519,14832099425),(1520,1824027674583752780),(1521,531481385576587302),(1525,69823350833199),(1526,8523358261),(1527,6174548027),(1528,59380540940324),(1529,531481387456012367),(1530,7248552027),(1531,31133566358615309953417220),(1533,860252403705200678),(1534,828762948898177174),(1535,59380540940356),(1538,531481387657347079),(1539,1098999269787467924),(1542,1085473625552068770),(1543,1148522920622260288),(1544,108309479465020),(1545,123709890871459),(1546,140203236532439),(1547,99515802632220),(1549,127008694296791),(1550,14429888645),(1552,968389381894733921),(1553,4362444841),(1554,127557309087877),(1555,34155954847753864198029341),(1556,1783487578738401321),(1558,77380661420845722727334094),(1559,936857587298787463),(1561,8560302678328783331490),(1563,572013783363805225),(1564,9445881521099398168751),(1565,16845078588),(1569,35737819275286),(1571,77075920911479125554020514),(1572,531481387657076783),(1573,98531808225646263629693006),(1574,463906499438460975),(1576,255033179546539802133392408580),(1577,531481387455881295),(1578,3959857188),(1580,217707664891948),(1581,140752589668557),(1582,140202431144134),(1583,14610114074992253001772),(1584,1148550411634622662),(1586,77077212210541897152167974),(1587,67077457584181),(1588,119859250946199),(1589,6510313559),(1591,532535),(1592,1049456924771401865),(1593,405366852517634096),(1598,62129185521724),(1599,9408924972108614082722),(1600,963856087936049173),(1601,508962287794004021),(1602,9445881451270610804758),(1603,62128917282833),(1605,19608202276101126951341145511736549382),(1606,51682885648406),(1607,3173191300482848571396),(1609,1098999270055903380),(1613,69825297309758),(1614,14430027926),(1616,815243901531111464),(1617,123709756727431),(1618,69520355926838176094994600),(1619,8523726935),(1620,7919591511),(1621,1035925232349929606),(1624,292768613348335620),(1628,9445881507354026451127),(1629,73751743860435318383739014),(1630,3557007382),(1631,9445881516150320775343),(1632,6510272541),(1633,1153054010859307228),(1634,14765236357),(1635,132506655146191),(1636,1148545463832297679),(1637,508963389520404559),(1638,4362526773),(1639,508942496181968945),(1641,9445881514501254799550),(1642,9445881516150522241214),(1643,70126147096801536703266948),(1644,68010121102126211715170406),(1645,15369650324),(1646,9408924972660920426672),(1647,105011279749170),(1648,3557179421),(1649,8560253110688288637014),(1650,129757943210148),(1651,26642407428),(1653,64875347238965),(1654,134154513129620),(1655,213859374194732),(1656,8523276341),(1657,122060220809351),(1658,72846340790326953747202212),(1659,7248511027),(1660,756695456772333702),(1661,5838921736),(1662,8560329651539981877303),(1663,1085495067438252168),(1667,4362584093),(1668,69826572509246),(1669,2751627281),(1670,15369732244),(1671,134155183825043),(1673,15369142419),(1674,1148550411634614491),(1675,9408852908469007302810),(1676,1153061706366836926),(1678,122060489285767),(1679,35737685082148),(1680,132506520838351),(1681,8080498149338322731155),(1682,122060489285782),(1683,1085495068646211720),(1685,10773132750418941878293),(1686,77380661380303427321823394),(1688,88255311515560969450618884),(1690,140200551833772),(1692,104465954168995),(1694,38386900045993434027507756),(1697,4362584117),(1698,124809335308436),(1699,9445881521099398504638),(1700,990847447385677865),(1702,8855419053362740609158),(1703,6198813155830516449320),(1704,727944410211952903635519995910),(1706,123709689569415),(1707,423386197889835030),(1710,67076383744045),(1711,8523538514),(1712,1044949476651892871),(1713,2140029502323630850052),(1715,69822679785517),(1716,1153054010859290784),(1718,14026547294),(1720,14966988897),(1721,30240126844950),(1722,8560320673483221794948),(1723,9445818456959444590737),(1724,8412679160296561352741),(1725,69521647351997886754103337),(1727,486444291670286381),(1728,17531416839961858464342022),(1729,1008926177124515936),(1730,3320765255821304053764),(1731,1819489987276906525),(1732,5172633491494854327308035040927906),(1733,58337423119986236008480930),(1734,122060220588179),(1735,454892702778335252),(1737,17047535735),(1738,3542193746400837730332),(1741,4686022498755535536207),(1742,3984951620871116988437),(1743,712724),(1744,1148541614467727495),(1745,1031427681043259561),(1746,8523472967),(1747,69826907660338),(1749,120960239321221),(1751,2576158204646194104908204554420262),(1753,508966136890007593),(1754,9445881521098123124919),(1755,495452588557656105),(1756,8523489359),(1757,56629010030633),(1758,33853944789819433645621292),(1759,1148524020133961863),(1760,120960373522613),(1761,7932955736241568268423),(1763,69826572509271),(1764,232759023551604160548831281156),(1765,342311508388257798),(1766,2576168112700791814194713170640912),(1767,67625804152854),(1768,14832099436),(1769,98530332310453589293457414),(1770,3557105669),(1771,6510329947),(1773,72846230109861411978264738),(1774,604182446138422438739300499484),(1778,8523210791),(1779,7248248883),(1780,981897982156128310),(1783,1157565304919687264),(1784,9408708777335999340706),(1790,981897982156013608),(1791,1476534279),(1793,59379802447925),(1794,67623992074276),(1795,756690503667785768),(1796,50581561843748),(1798,9445818463006959730857),(1799,4362584123),(1800,124802153881668),(1802,5838905373),(1804,77380661380311125580972207),(1807,9445818464106471358633),(1808,869299743725289634),(1809,508963388110798895),(1811,224855966687252),(1814,35737685041172),(1815,572024230805119023),(1816,490925348289396781),(1819,76775645027646455489609894),(1820,594281345004011761899538546821),(1822,1837530776884428877),(1823,7121294493398921978018),(1824,6789226075724599779415),(1826,62126769283089),(1827,58337681405931764137042065),(1828,127557308579909),(1829,4686022498755535536175),(1830,572022031244574771),(1832,572013783364001814),(1833,508963389318815791),(1834,1013431426018943123),(1835,62129655373872),(1837,77379554359464781218594973),(1838,132506520756388),(1839,5172611206156221633643797888123037),(1845,1035927981732978822),(1846,91812912341014),(1847,97314363261008),(1852,31133160660864922755940356),(1853,32988905766917),(1854,34154294447124747430969348),(1856,2213848004916915970054),(1857,132506654990502),(1859,1044961022799421573),(1860,62129185456179),(1861,9408884439714383716527),(1862,29140413947945),(1863,122608030015634),(1864,418872699906048006),(1865,8523726942),(1867,1130507972356915350),(1869,47832446976007),(1870,1842034374364053553),(1877,633883637574137181230851137681),(1878,252555787978608090124245843972),(1879,1044961022799741061),(1880,14905261979071758606377),(1881,101167352012950),(1884,855784545655636019),(1885,69823350825001),(1886,15504023716),(1888,62127776047141),(1891,32989308690452),(1892,1008911878170869847),(1894,123160269340877),(1895,508962286787174420),(1896,531476439183843350),(1897,572022029969711126),(1898,756683909819277361),(1899,3726584609449915523078),(1901,17115859112718429925053224698771554308),(1902,4353895502397200211990),(1903,950363987329343654),(1904,77380144655278989490167977),(1905,47832447131665),(1906,3557007368),(1911,810733704968315012),(1913,5192925804921273132636621099106478),(1914,65894242622850078675615876),(1916,1153061699789250623),(1917,531481387657338959),(1918,1008926177124458592),(1921,34154552728566126646312966),(1924,745559),(1925,8892393620597372223599),(1927,224853684822022),(1932,486444291670188037),(1934,65894242622850079749456006),(1936,127557309071495),(1940,1035927976698978364),(1941,292764215100547094),(1942,1148541614467727558),(1944,1031425481885761669),(1945,14899929286),(1946,10133602312),(1947,134705074331846),(1948,117659958689812),(1949,405366852517289988),(1950,3320765255823653003272),(1952,7342659925882862485639),(1953,29139809837073),(1955,123709488251087),(1956,22541464928273),(1957,1153045214430683343),(1959,572022027553513494),(1960,9408884439714182652111),(1961,7932987261437885997188),(1962,180229),(1963,217709476847662),(1966,68009752068149049088393352),(1968,13758783636),(1969,35737819324452),(1970,968374535534575763),(1972,8191322731717166416004),(1973,532373460936253588940776022109),(1978,633893309312767021187264168093),(1979,117657878831238),(1980,73751596254952032952402068),(1981,127558852304982),(1983,58337460022479383659036822),(1984,463926289976598566),(1987,508967237810921513),(1988,666588274819039269),(1989,1148540514956050595),(1991,604187283280763150677070028996),(1993,38386973868998526354579500),(1995,121509860581509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742106 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c2b2898f0019 0x2104432875b1ad2 0x52647187111522 0x131c03f88bb13ad) (w 0x23720b2c4f30872 0x16446d8e830142 0x118c208841f00fe 0x13cc3ad816508b6)) (q (w 0x192c6e88cc282cb 0xb1470f8e0d0992 0x5bc471875b02ca 0x4dc06941498292) (w 0x221c46d88dd0142 0x52431f86390c66 0x129c548884111c6 0x2841e08cd48143))) (q (q (w 0x1d6c0208043010e 0x116a020c02f0066 0x45c08a8f530816 0x6c204845a8087) (w 0x10c03a8221002e 0x17242a040a19866 0x34e205840d14aa 0x45453180750441)) (q (w 0x328c4968016826f 0x18cc0694149822e 0x4dc204863f0c72 0x2860a484f30142) (w 0x120460985a91985 0x10405085051e8e 0x10601780330eb6 0x3d2069c6331ef5)))) (q (q (q (w 0x15f420c851f1b82 0x52600c85051522 0x1884362864b063d 0x18741ed83e3065e) (w 0x31c0068a631a4e 0x11c4372807f01aa 0x2e5428f8dc102ee 0x10643a2894b0b5e)) (q (w 0x2a4462d857d150e 0x524279875b0a0a 0xfd436241658c1a 0x1a6c24c849b0bba) (w 0xcbc19481db05e6 0x1e1c23784f30eb6 0x59e3a286f1022e 0xefc60686611de5))) (q (q (w 0x59c0efc3bb1c42 0x13cc3ad81170f0e 0x11bc0ef416788de 0xca419a816483bf) (w 0x4542868acf03be 0x18340b3847105d6 0x5960a484f30eb6 0x396c0a78043014d)) (q (w 0x13cc3ad83350c7e 0x1b14213869a847b 0xafc1b286610c66 0x1d6c4e680a7044a) (w 0x20aa053c46f09e6 0x32ac13c8f5d16ce 0x77c19781b903ca 0xbac2868acf18e2))))) (q (q (q (q (w 0x59c446818f08e2 0x1d6c31c863311de 0x29c198800d09e6 0x2e5a0efc149047a) (w 0x298c0d685dd02da 0x1afc238864b093e 0x11bc279816711f6 0x77c0a78085001a)) (q (w 0x8f405383310eb6 0x16419740858292 0x2f0453186f10812 0x21421d89410166) (w 0x1d6c0ef814f1c42 0x11c2042c14909e6 0x21408b80a7822a 0x46a042c14902ca))) (q (q (w 0x31c77785bb1b7e 0x1d6c5488c5b0a6a 0x320a4c47308de 0x72434d41658aa2) (w 0x24ec4b78e1f029e 0x1d6c19a82c50c7e 0x9ec55e414f88de 0x218c197894b03ca)) (q (w 0x641758509029e 0xf0456e80f50bea 0x2a4462d85350b76 0x11bc23980850292) (w 0xcc3ad802f0082 0x10607b89ec805f 0xbf2042caaf0019 0xdf41038149848a)))) (q (q (q (w 0x59e5078550829f 0x42c09180c51919 0xedc4af41c98206 0x305c29041df875e) (w 0x8f637c85050e8a 0x148416f8afd0819 0xcc460b83090df2 0x15942b886f905c6)) (q (w 0x2f2c4c681b284b3 0x76c1968edf00ae 0xc1c1848e21146a 0x1be417183311406) (w 0x23f408542738016 0x96413980d50206 0x2abc41a823d1082 0xcc59c85650ae2))) (q (q (w 0x266c5e54259801a 0xc241b08e3f0366 0x204406880c712ca 0x21a46c5805f0662) (w 0x1e242f940d185c6 0x15cc2b585e11ca2 0x2a74494818711ce 0xd8451a830911ca)) (q (w 0x7c59280f31e62 0x1be4557884301a2 0x388407b87110662 0x2042068c2e310d2) (w 0x34446c8115183a 0x21a41718d8b00be 0xcc4063823081a3 0x390446c423185c6)))))) (q (q (q (q (q (w 0xcc4408811700be 0x1be4592427385c6 0x3441c5823104e6 0x2f2a068c2e30662) (w 0x34400642318aca 0x169451888d881a3 0x1c8c1cb8aa50b0e 0x34017825901a2)) (q (w 0x3b8463f8caa81a3 0x454408425987fe 0x19a405b8ecd00f2 0x1b1c362863904b6) (w 0x1a2c13c817309ee 0xe341c58a3507e2 0x2b746df8aa904b2 0xf046f787e70aa2))) (q (q (w 0xb8c198886911da 0x3b3403c80a684e7 0x18e412d8669016e 0x5cc27b86c70d8a) (w 0x1d5c3f3855115ba 0x30341c5838d0662 0x9ec13c81db070a 0x1e9203cc181146a)) (q (w 0x19fc40287bd0cb2 0x1c4c30b86190966 0x1ccc3978baf0da2 0x213447d8d930ae2) (w 0x388412f8a9d00f2 0xcc40dc8181146a 0xe341b0827305c6 0x21f46c540798716)))) (q (q (q (w 0xcc41c580791552 0xc5b5407985c6 0xcc01780790df2 0x2aa469c8258814f) (w 0x29c1e087571b7e 0xbc01980d100f2 0x1e600682e30662 0x372a053c4f702e5)) (q (w 0x2fc468580d1891a 0x35e4412886f127a 0x2f4212dc88711b6 0x17c4423848d127a) (w 0xbf436c82d901be 0x9ce0c78b19110a 0x9e64128f431081 0x2fc44b9848d0049))) (q (q (w 0x13dc0b48b888503 0x20ac40782938592 0x4e44b942c9908e 0x20a209cc18f17e2) (w 0x4e442287ef0526 0x3644f6806b0592 0x2ce42b28cc48593 0xb2444988370fd2)) (q (w 0xb2665e8123024e 0x27b44218293104d 0xb244448811197a 0xa4e07b8117022a) (w 0x3640c7893d0271 0x3542588b388273 0x1fba164cb191b1e 0xb2442283e90e8a))))) (q (q (q (q (w 0x4e46c742c983a2 0x4e616488f511f6 0xb265c68a8914e1 0x17842b685671d26) (w 0x22344458b390b32 0x4e66c981391126 0x363c6bd80c50791 0x63c2f086dd127a)) (q (w 0x222447288e70e22 0x1bc4175813911da 0x3166c982d30dca 0x7d462a8b51074d) (w 0x1c440c78f81138e 0x23b444488e511ce 0x1c446e641399b26 0x1c44e38c55015e))) (q (q (w 0xc5e6c9818f03ea 0x31540578bb1178d 0x7d4038831711f6 0xc5e6c9818f138e) (w 0x29c4038818903e9 0x159c7498b8d1786 0x16644e185950ada 0x23d447787111672)) (q (w 0x6266c98139062e 0x1dc42b685670591 0x222c59c85990bc2 0x4e40c48893111a) (w 0x31419781b91b26 0xbc01983cf0526 0x1b5463340c580f2 0x6262d582ee8273)))) (q (q (q (w 0x2cac42f80d50961 0x343c0ba4293831e 0xddc3d742c9998a 0xc5e09c82f885df) (w 0x3522126c16d0499 0x389c360431d88fe 0xe16013800c863f 0x25021cac4b30285)) (q (w 0xb9c19040438086 0xe9e2c48ed08643 0xf421ddc64d13f9 0x383a1e4c0111f2e) (w 0x194418843cb8732 0xa643998bef0c9a 0x18a424984628623 0xdd418a43d188c2))) (q (q (w 0x1a3c66943758632 0x29446f88a4e87b7 0x41e283810687e3 0x19342f58f891375) (w 0x104e5598aca87eb 0x3c7220ec187136d 0x109e27584e31aaa 0x10be21f8ab308c1)) (q (w 0xf4221cc0111de9 0x221a1e8c05700be 0x2bf410f4027804e 0x220a0bcc17901e6) (w 0xde4420421f9c0e 0x93c04b4455917a 0x353204bc0b9016a 0x9c46c424f802e))))))) (q (q (q (q (q (q (w 0x39542bc824e88f7 0x6c127447f8b02 0x10e600b8438849f 0x14ca242c4eb049d) (w 0xdcc46b448791ee 0xdf4718872c8913 0x124e2bf8d0e891b 0x207a24cc3a31a85)) (q (w 0x109a24dc8b7133a 0xfbc0bb84650a12 0x35546b044a9883e 0x16a46fe44b1849e) (w 0xe361c6800c897f 0x131638f84250a39 0x1b7c48b85af1859 0xe2c18244cf8dc6))) (q (q (w 0x33b42ab44e18356 0x2242286c6f91942 0x32288c88b1326 0xda4006451383a2) (w 0x1c0436f86f90e9e 0x6ac30f85e686d3 0x46417383210de6 0x1d2c3a7890f0716)) (q (w 0x32845ed85210ab2 0x21441b481d1001a 0x33cc09d830f0b7a 0x141429f80f70a7a) (w 0xf941ef8cba8643 0x2d6c13f80b886d3 0x321c2e3881b09a2 0xfdc1fc812700ce)))) (q (q (q (w 0x46213fc8910ae2 0xda43a9827f02c6 0x14345ed85210ab2 0x4ec18785bd1942) (w 0x141429f80f719e6 0x58e28983210eae 0x34445837f1325 0x22440b186f90dea)) (q (w 0x15c42fb83210eae 0x330444341639126 0xe5c675416382c6 0x1cb416d8ba084ff) (w 0x3dc57a83190a4e 0x24dc0e2842b15be 0x192c32f888b0ee2 0x1d0c11c8701079e))) (q (q (w 0x22343a7839710a2 0x1c6c3a5866b088e 0x9ac6b143218eae 0x3d5438482db180a) (w 0x40459d8b6102be 0xc2a135c7010bc2 0x6ac12e814b163e 0x1c04135888b0dee)) (q (w 0x4ac15f838f0472 0x158c4288743001a 0x22343a783970a16 0x1c6c3a5866b088e) (w 0x33ac41b83210eae 0x1c0438d874f072e 0x31a4518412b8eae 0x40409180d502ae))))) (q (q (q (q (w 0x1d0c1c780950452 0x245a04ac89110a2 0x37f43ab86891246 0x224441b812b012a) (w 0x1b1438789e8812b 0x160c6fe412b8e96 0xbb4095414b8d12 0xafc3ab814b0aca)) (q (w 0x15ec44888510e86 0x265a04ac837012a 0x52e080812301aa 0x2542da85b31bfa) (w 0x19942524095906e 0xaf42c1841914a6 0x2460b480910176 0x1a7426884dd1036))) (q (q (w 0x224c0b18837012a 0x24634e809082af 0x10645298b5b04a1 0x321c2b285c50b0e) (w 0x24634e80911036 0x331414b8cf30fd1 0x12542e285870a0a 0x20dc04a81570122)) (q (w 0x2461c4889302c6 0x3cca04ac4fb0019 0x37f42da88510442 0x261468e811882af) (w 0x20dc187857b1462 0x2440ab85b30e36 0x42a048c89302c6 0x221c2c9811107f6)))) (q (q (q (w 0x33141c940918122 0x13c4110410b9462 0x1fa408a8a6312d2 0x55e2828745198a) (w 0x15c441b8147110e 0x58e44088510aca 0x55e440885102ad 0x160c2bd89171bf9)) (q (w 0x55e0ab82518a0a 0x3cc41b081670a21 0xcc442886f9164a 0x4546df87e905c6) (w 0x20dc0e8800d0e46 0x58c44081570782 0x59e592800c82af 0x97636f86e90a45))) (q (q (w 0x58c0ab8c6b110d 0x37f2048c8930122 0x11fc48a415789d6 0x1d642ec41638b62) (w 0x244444816d1126 0x5b434e889302c6 0x55a0b1c0911112 0x222444985ab0b62)) (q (w 0x1d6425e426b8122 0x9ac04888891126 0x1c7c48a416382c6 0x24444488930b62) (w 0x222444987590bb6 0x16c438f426b8122 0x1eb214bc5db0bba 0x98402482bd90e6)))))) (q (q (q (q (q (w 0x2cf4093831505b6 0x220438081011676 0xe5c48783c10472 0x16ac0ab426190a2) (w 0x98468c871f0bae 0x20dc04888890eb2 0x224c13584d102c6 0x1d641308d1882af)) (q (w 0x22242688163106e 0x4a2130c8930122 0xef409a426b970a 0x3433582df0ea2) (w 0x222c32689350d4a 0x141c2b183ef1102 0x13ac6fe8cb90e36 0x20dc449875904c2))) (q (q (w 0x17342e784d102c6 0x986048888902ae 0x1794232842f19f1 0x147a176c41f1d7a) (w 0x10fc38f807f0062 0xc86232845b086e 0x108403f8e110825 0xbb444583210822)) (q (w 0x22240ab816f04c2 0xb7c3f4407f8122 0x118c21b843f0e3e 0x17ac1bf800d00fe) (w 0x193419084110842 0x58c41b82ed1116 0x22240ab816f04c2 0x65c595407f8122)))) (q (q (q (w 0x1dcc1c081410f32 0x35c06e806907ea 0x38546cf812701aa 0x193460a88870206) (w 0x20dc03f862f1116 0x55c0b7881b02c6 0x1fe44980911112 0x11742e584c71245)) (q (w 0x107c6868cdb1bfa 0x65a176c53507de 0x222c1fa82810702 0x1dcc3e9879905da) (w 0x35c03380690eea 0x367c4ef8f5501aa 0xbb640d81031c2a 0x16bc051871f0ba5))) (q (q (w 0x1fc44682ed110e 0x5bc0b188370eb2 0x984048888902ae 0x13cc14b407f9126) (w 0x330c051871e82af 0x2ac400641638b5e 0x249c59e825704c3 0xf9c1ee83e30d8a)) (q (w 0x33543448397121e 0x37f214bc4f30eb2 0x1c7c66185ab0a5e 0x4040b18887052e) (w 0x2244017888102ae 0x244444875900fe 0x221a03fc8511126 0xbc440807f14fe))))) (q (q (q (q (w 0x2ad462d40918d3a 0xbc440807f076a 0x330a0abc75b0d3a 0x1d6c38f8157097e) (w 0x2640af41578122 0x195432b8457025a 0x25444e5866b0cf6 0x34845ad888b111a)) (q (w 0x220403f84f3076a 0x16b4253869d005e 0x24b407b8f4b0aca 0x55c545816d106e) (w 0x2202048c0910eb6 0x2a9403f40999236 0x18cc1fe8042825b 0xe5c44084d1018a))) (q (q (w 0x2144096891b1386 0x22242cc869d0e6a 0x294c282807f0122 0x2ce444440438aca) (w 0x10e021807f0122 0x166402181c9110d 0x10e03f80911112 0x3082048c09900fd)) (q (w 0x1414428843b1602 0x22342cc84ba8133 0x1fc02188910132 0x221c51681c88133) (w 0x1fc38887350132 0x5dc44540918122 0x272c1298565173a 0x26842ba84fd0dae)))) (q (q (q (w 0x19d43398b8d0a66 0x329c2d281031952 0x1c4402188910df6 0x4da04cc07f0122) (w 0x20dc5a287e912d2 0x1c7c529888b0efa 0x221c28287451e8e 0x224437d88510132)) (q (w 0x244444807f0086 0xb7c678800c818b 0x222c32689cb0aca 0x24b2096c07f1122) (w 0x131424981fb1dde 0xfbc37a841f1266 0x222402187e9025a 0x141406288810122))) (q (q (w 0x3449a8836825b 0x22240968c1d168a 0x4b606288810122 0x224403f8d091119) (w 0x37f402b878482af 0x306c52e83131aaa 0x1fc21e83b502ae 0x220404888890086)) (q (w 0x10e0968505018a 0x10e0218099110d 0x112045c5830115 0xb42022c6fb0b32) (w 0x3bc6a740919016 0x31614c88908133 0x11342258f0b126d 0x18cc66e412d8856)))))))) (q (q (q (q (q (q (q (w 0x220c10f890282af 0x58e5b2800c82bf 0xdcc078c0f10019 0x1cca0e4c883043e) (w 0xb9c00642978ca2 0x16bc6cf88868533 0x11b2173c7550ba6 0x8c09442ed8f96)) (q (w 0xcc606f8e2c8643 0xf64633823b1c09 0x8620fec36f03fa 0x2b3a180c2150602) (w 0x32065c0cb018e 0x67400643698722 0xc16182800c833b 0x32184c3090019))) (q (q (w 0xe2c0064307860e 0xc2e185800c8713 0x3d2181c3030019 0x1be400640f585e2) (w 0x3b6076800c8717 0x32075c0eb0019 0x1bdc00640f381e6 0xcde19b800c871f)) (q (w 0x320d1c1a30019 0xb8c00643338666 0xb96172800c85c7 0x320d2c1a50019) (w 0xbc419d41ab8356 0xce617883388677 0x6d20d7c2f1035d 0xbc40db41b585e2)))) (q (q (q (w 0xe4656e800c836f 0x321deca030019 0xbc457443dd9472 0xf8e391800c87bf) (w 0x321f2cb6b0019 0x2f4c00643e7977e 0xfe6498800c87ef 0x321fdc7b70019)) (q (w 0x1f9c00643fd982e 0x10de5db800c885f 0x32225c2f119ad 0x2b04006444d983a) (w 0x118e55d800c88af 0x3223fcca50019 0x38fc00644bd94da 0x13166d1800c897f))) (q (q (w 0x32263cddd0019 0x3b8400644dd9d0e 0x13ee7b5800c89e3 0x3bba285cf790019) (w 0xb7c006450d85e2 0x14466e0800c85bf 0x32289c73b0019 0x7ec006409b8136)) (q (w 0x145e4b2800c83f7 0x3228ccdbf0019 0xd6c006435986b2 0xd561aa800c86b7) (w 0x17d228ac2f10a29 0x26bc006452385e2 0x14be798800c8a5b 0x320eec1dd0019))))) (q (q (q (q (w 0x2ff400645379b16 0x151e17887148a77 0x3211ec23d0019 0xbc46ba425984b2) (w 0x153e6ed800c85e3 0x321f8c3f10019 0x5e40064027804e 0x11ee23d800c82f3)) (q (w 0x322a8cb7d0019 0xc0400644e189c2 0x169c2cf81de801b 0xc0608088ac83bf) (w 0x72e63f81cb11b9 0xfb653383ed1c31 0x387c4c6827b0a15 0x32f403380d50716))) (q (q (w 0x1d6c43281270246 0x5b44208101058a 0x9ee01788ad11c2 0xb6c24781e311b5) (w 0x1cbc2a785a70b3e 0x33c4103890b1676 0xf0c13b88e30e22 0xe5c1b0829d04be)) (q (w 0x219413d8405080e 0xbc4568b790eb6 0xcda0f1c8e1058a 0x2de445681e304fe) (w 0x33ac19b4277805e 0xbc4568b7903c6 0x3b6c46e427b910e 0x7ac0a288db0756)))) (q (q (q (w 0x1d6c65f82a309de 0x7ae12f82d5058a 0x237431a816107d5 0x81c1d6864b18a2) (w 0x9ec0f588e31ace 0x320406c829d04be 0x26dc46b81870052 0x219413b840306c2)) (q (w 0xb5447082c50eb6 0x22b444381e3066e 0x320479c4161805e 0x78c19b816102da) (w 0x93a0b0c02f110e 0xe0a0f1c57b0b06 0x1a9c3e0834316a2 0x250c4a882071b36))) (q (q (w 0x7ae38886fb0f96 0x9de2cf85a70e05 0x138c242427b8f96 0xd0e1b089ba84ff) (w 0x12b41c1c77f12bd 0x19347c38db304de 0x100e1b9899c87d7 0x118c1aa86ed19b5)) (q (w 0x7ec22d846500b6 0xbbe1b382ee86ab 0x3cda14bc56d052d 0x33141f48f97086a) (w 0x141448b43e98a0a 0x148c018840a890b 0x3434284842708b6 0xfbc0bb841f0952)))))) (q (q (q (q (q (w 0x109e2d78bd882ef 0x33c40b187e51089 0x330c3ad88c11162 0x12a6529842711ea) (w 0x1d147998bed08ad 0x330c3ad88c10952 0x294c47a886d0a0a 0x278446044a9884e)) (q (w 0x144467888b1005e 0x16b42d4815b0832 0x141447a84a90b0e 0x12a62138a530d3a) (w 0xdc256c0e908e1 0x192c2b584a5107a 0x35442e8207144e 0x12b666284ac89c7))) (q (q (w 0xab4028c22500a1 0x36241a9866502e2 0x23242d784270baa 0x10ec252864b035a) (w 0x294c6d58031006e 0x1b7c28884eb1e8e 0x12b441e84191296 0x14143a2853510ba)) (q (w 0x138c0dc8dae844b 0xe5c1d78657065e 0x364c4618aa5035a 0x161c215843b1192) (w 0x363443380c70196 0x20f41bf822508e2 0x294c460885d095a 0x14d427584830e8a)))) (q (q (q (w 0x252c37284190a22 0xbfc47740cb8a0a 0x6b41cb864d065e 0x1444529802f154a) (w 0x14144a586e50832 0x10ec6c68587018e 0xcaa112c53510ce 0x2c74449833515ca)) (q (w 0x23d447d802f06fe 0x10642888a53044a 0x252c36f8a650dca 0x10ec21580c70a0a) (w 0x7aa112c53510ce 0x2134017866d0c9a 0x10ec1128845108e 0x14d4529896910ce))) (q (q (w 0x14144a586df14ca 0xabc3368846844b 0x354018835103d6 0x1084422851f0c9a) (w 0xabe0178175168a 0x1b7c1578a651099 0xbc0ba8b45007a 0x14143a28a53047a)) (q (w 0x23d47448ce0847b 0x113436f837f14ca 0x294c0178175007a 0xabe11e85050e8a) (w 0xbfe6d58a5f04fd 0x23bc55b82771a11 0x10ec0d6864d0ca2 0x1a740ba82ff089a))))) (q (q (q (q (w 0x1d1452985bd005e 0x8f6157823d0a0a 0x8f400c8225026d 0xf4c1cb8648844b) (w 0xdcc52488f511f6 0x16bc215843b0196 0x298c08a813705d6 0x294c00c82df1b1a)) (q (w 0x1443324137844a 0xc401b808d055a 0x180c1a981711b12 0x109c08585d504fa) (w 0x1d1452985af182a 0x13ac09b82251e8e 0x14144a586df0a6a 0x1294325831680a3))) (q (q (w 0xdcc06a87f9006e 0x23628284190a22 0x23420c8bed0a21 0x14d411280cb00a2) (w 0x14143a2813709d6 0x1ae46c4875e80a3 0x17542328171016e 0x1d7c2eb408d8ba6)) (q (w 0x13cc27a8d8902e2 0x4d411780a5011a 0x16a42b18031006e 0x108400886df0a3e) (w 0x1d140078b45007a 0x4dc11285051e8e 0x8cc7b4403780a2 0xea45528a490b0e)))) (q (q (q (w 0x1fcc30184270ff2 0x8942828745006e 0x1a741274037826e 0x183460d808d99b2) (w 0x14147a38051006e 0x1d6c24c88c2806f 0x16a42138cc311f6 0x14601b8c1b1166)) (q (w 0x380c0ca848b0829 0x2963268d1f1906 0xed447d875903fd 0x1eb43e880a51186) (w 0xc6c14d8a1304d2 0x14447c864d0a4e 0x349422b80f705aa 0x23bc28282b914be))) (q (q (w 0x16a4438870114a6 0x14601b8c1b1166 0x28c2052c7011e9d 0x22cc05280f707e6) (w 0x141420c8511006e 0x235c1bc88c2814b 0x133c2568759108e 0x29447d8da1084e)) (q (w 0x14d44a5851101aa 0xdc45985050832 0x14404640a590e2 0x29605280518146) (w 0x31c22e80570c05 0x2cc189843b05fe 0x13ac20c8535014a 0x30bc64e405180a2))))))) (q (q (q (q (q (q (w 0x462059c43d014b 0x2cc29a8037018e 0x213205bc4eb0832 0x1bf41a588b900ca) (w 0x240448588b68197 0x15042c3842b0196 0x12b405b88d31462 0x1444028803704fa)) (q (w 0x1414059853501aa 0x213205bc4eb0832 0x2202065ccf1126a 0x9cc3ad86bf0c7e) (w 0x6b41bf88a90c96 0x32c45c883b15f6 0xfcc3fc40cb8c1a 0xdc66280e91012))) (q (q (w 0x13ac20c80b30a6a 0x32a09ac0b7084e 0x109c288846f006e 0x106428280b70952) (w 0x28c2028c05109d6 0x14407481350232 0x13ac20c80b3006e 0xfc2a040518a6a)) (q (w 0x3d1c15c811900ea 0xde02880370a0a 0x31c49680750035 0x158a01fc03700a2) (w 0x6c2d48d25019a 0x148436f8f47006e 0xde2828051007e 0xfe3ad82c51c19)))) (q (q (q (w 0x15f42bb8f470035 0x231a028c505006e 0x3d1c12740758066 0xdc2be85770a0a) (w 0x2843df8de88167 0x116c5c3863f0e3e 0x4420584091e5a 0x28c04680171826)) (q (w 0x15f402880b309e6 0xde28280370aee 0x1ce44278a370a61 0x35fa028c10919fa) (w 0xb4107408d8482 0x193459583bb175e 0x1c6c2d9874a8143 0x1dac48e87e28147))) (q (q (w 0x15dc5c140b381c2 0x1bec71740b78afa 0x197431c86008197 0x3b3c44340cd8836) (w 0xdcc05488bc826b 0x1cf4471813511c2 0x2374597826d04d2 0x271c43d8049129e)) (q (w 0xb5c36a886503f2 0x251445682fd0646 0x63c6c786d90be6 0x1d5c1dc4049910e) (w 0x123c32d4135858a 0x18f40d28604826f 0x1d5c15983fe83f3 0x18e439b846483ff))))) (q (q (q (q (w 0x11bc2748096841f 0x284c0c78136812f 0x61209bc21d18aa 0x78404d83ff033a) (w 0x8961628757066e 0x17c44a280d112e5 0x12d405840d18bc2 0x1f741528c4b18a6)) (q (w 0x2f43b987750f72 0x1f403b88251006 0x65410a806700f6 0x89406881870326) (w 0x6e40e281c70c7e 0x21942f08771126e 0xb140f488ad16f2 0x2374345866b117a))) (q (q (w 0x2f2a058c8e10d06 0x354043857b0a0e 0x21040808123116a 0xb54470875719c2) (w 0x79c11b4195915a 0x236c0ca8337040a 0x1a24341868b0162 0x238445e82c510ca)) (q (w 0x161c1c68b808163 0x1d5c0c2875109e2 0xc0c06a8f38832b 0x23640ca819d0712) (w 0x238419b81e902c2 0x18fc6b686c6832b 0xb5466f87510b0e 0x2c40b088d9032a)))) (q (q (q (w 0x22f43ab81e9058a 0x2c64568b7911c2 0xffc0b483df0539 0x586456833b080a) (w 0x6562de863908f5 0x135406c85670165 0x221c0b088251a16 0x161c2e285c3032a)) (q (w 0x221c13287570ea2 0xb540134161915a 0x5840c28cdf0cbe 0x1b1c45686c516f2) (w 0x5bc59a40278eae 0x40425189ed104a 0x1b1444387510546 0x9c46c8757115a))) (q (q (w 0x236c78c85f0804f 0x197c36c810106ea 0xe5c0c28cdf0472 0x221c4568b79004e) (w 0x9e3ab86c50c96 0x35c446c84ef0545 0x4f423d41618ea2 0x27b441284f919d6)) (q (w 0x5841cb83c30202 0x221c4568b790eae 0x22b443281ca827b 0x4f40134161910e) (w 0x404384402782c2 0x19ac34188dd0382 0x22b40588887004e 0x324a013c8e1117a)))))) (q (q (q (q (q (w 0x107c45a80870af6 0x342c06a8c810dea 0x74442040878eae 0x4f63ab8af70163) (w 0x2c64328a670161 0x2c4043813d1049 0x4a40f78048810f 0x29a412d8af71902)) (q (w 0x11fc058808711b6 0x1a2434188dd023a 0x221c1e087570cd6 0x1c479e89ec8093) (w 0x170c41284d50ace 0x210457b805d0b8a 0x1d5c23f80b103a2 0x1c3c05488870782))) (q (q (w 0x1243a8874d0b0e 0x1261e0875710ca 0x2c41af855f0b6d 0xba423f8d2d0d12) (w 0x303463f82bf1352 0xf043ab88650092 0x8c412d404991b2 0x209468585c301aa)) (q (w 0x26cc1f64087910e 0x2bdc6b88eab06c2 0x21041e0875710ca 0x1e209ec58715f2) (w 0xacc46c813d010e 0x1c3c3748cbf0b0e 0xbc024868b0e9a 0x1261e088e10eae)))) (q (q (q (w 0x219402480a911b9 0x12601388bd11c2 0x2c43458aeb15a1 0x23640248135097e) (w 0x2194013802f0782 0x9e47088bd0eae 0xbe2024c91b11b1 0x12542c240879bce)) (q (w 0x2c61448e228153 0x3b9209acee51085 0x171c09a413d80ce 0x116c03384d109e6) (w 0x159431c841f08c2 0x336c1708a6e82c3 0x33c2c285070ab2 0x14a426184491d7a))) (q (q (w 0x33e2de81610dea 0x159431c841f1331 0x26620cac93301aa 0x107c06781951902) (w 0x2bb2067c5650c72 0x112475e8195830e 0x33c0b088430986 0x79e5d28cda8397)) (q (w 0xc3420584531a25 0x5860b081cb1176 0x1ec018854719b5 0x22ec0b08205883e) (w 0x39720b0c6390396 0x28c42aa8585032a 0x24cc31c82050a1a 0x33c0b080371086))))) (q (q (q (q (w 0x24cc0638a30832b 0x28c0d688ec8397 0x181432586af0d6a 0x15540e5847d0076) (w 0x210c0ca84650152 0x33c0b08933006e 0x33e31c841f061a 0x1dc06688bb0b09)) (q (w 0x145466d82f10dda 0x1bd4067800b0a46 0x3d2005c639083e 0x147c37685091d5e) (w 0x107c37a800b0a3a 0x33fc00b400b8c72 0x112c20680cd00ee 0x80468786ed0a0e))) (q (q (w 0x107c37a830d0a3a 0x2ed2066c00b0c72 0x10e4225840d09ca 0x18e420f830d0a12) (w 0x5c27285d0819f 0x3a44cc881082c3 0x15940678cdb01aa 0x160c2bd81610afe)) (q (w 0x107c31c800b019a 0x33c102820e819f 0x107c00580cd0af6 0x137423b400b8c72) (w 0x41c376843902c2 0xc34078899719b6 0x2c0fd86390dea 0x13cc2c240cd883e)))) (q (q (q (w 0x11c4206845b0a22 0x7ec31c830d0816 0x336066841f0016 0x33e0b084ed1e41) (w 0x58626e86ed07f1 0x58420f80cf0199 0x2222066c6390016 0x13442e388271a16)) (q (w 0x159466d80d507de 0x58423e8f2109ee 0x14440fd830d0c72 0x334283841f0016) (w 0x6560818300819f 0x33c0fc86b70019 0x11f4790805b00c6 0x336c0fd830d02c2))) (q (q (w 0x18e400580cd0a0e 0x141c0f3400b883e 0x334005846100ce 0x10e2005c41f0c72) (w 0xcba006c5090a0e 0x16622f805900ae 0x1bca02dc0611e81 0x16c02c40618532)) (q (w 0x16e3ab8c3880b3 0xf8a066c9710e99 0x3ac30140cf8726 0x5860058933089a) (w 0x72e71388df1e1d 0x2ada048c09107a5 0x1c4c18841e784f6 0x220c10f8a430e5e))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c44341f9906e 0x1fc0af4201806e 0x10c441415f94fe 0x224c107ca45040b) (w 0x221c27480ab0b62 0x5344414225806e 0xe414183091486 0x13a405a80b9012e)) (q (w 0x82201cc2e3106e 0x220c10f81f90112 0xfda04bc837175e 0x17542b2809703c2) (w 0x214401c84cb013e 0x31201cc4e9094e 0x224c131895f01ce 0x341c5e285650ae6))) (q (q (w 0x220c04b8a451486 0x19c440803902de 0x57c06e80d70716 0x367c6548e1513be) (w 0x8041128837094e 0xe601b88870dfe 0x224c04bc75519a9 0x341c4488397148a)) (q (w 0x221c02188831c8a 0xe441b881b006e 0x2d65228882813f 0x1044549841f1115) (w 0xe2c1f3851f030e 0x26744ed83610392 0x39c4488ed51106 0x10c44180b51126)))) (q (q (q (w 0xe440d809f0afe 0x221a01cc037110e 0xb9a04fc037041e 0x16ac6fe853501aa) (w 0x27c44984f317b2 0xe2a04fc0390e3e 0x104444585211906 0x14d428f8d0d001a)) (q (w 0x1e8c02188830e3e 0x221c01c809f1122 0x163c0994039806e 0x27e01c88890dfe) (w 0x3d54093804b0ee9 0x159c23681030a62 0x1bfc53e85c3123a 0x27e04f80391112))) (q (q (w 0x27a05ac1ab0615 0x27e01c88890b26 0x2e601c81d11111 0x222a062cbc51105) (w 0x3d5466d80bd17ee 0x223407b80990fd2 0x2d6c1f48a3119e6 0x26604f88870a0a)) (q (w 0x2d0414584d5054d 0x161c6eb85c5123a 0x1dbc3d787b10132 0xf6413181fd018a) (w 0xdcc05c88371a86 0xe4444807f1106 0x2662c58dd680ff 0x1fe03f8bed0409))))) (q (q (q (q (w 0x1144498251086d 0x222403f809f110e 0x1fe02188830072 0x171c06084ab15f1) (w 0x27e2b8872f0e26 0x220c03f8837043e 0xe601c88890086 0x2542021c0551b01)) (q (w 0x133202ac67b076e 0x91c121407f8daa 0x2f637d877c8173 0xc2a060c7071b4d) (w 0x12e2062c18302fe 0x4ce6dc86790b42 0xe2018c0311481 0x7f4104415f898a))) (q (q (w 0xbbc5a88bea8357 0x2643ef846d0122 0x24638886fb09b2 0x11720e3c1c71b09) (w 0x86c01c41c98e6e 0x8061c6830283f3 0xe2067c359019d 0x119c29241a5834a)) (q (w 0x168c29942058aca 0x83e10b80388413 0x111a10bc98d0071 0x360c2da8f510dce) (w 0x2bfc0a28635092e 0x1d5c051886918fe 0x193c31541458d06 0xf0c1e086e70a8a)))) (q (q (q (w 0x11043c184471246 0x86e3ab86830b6a 0x28c10d88631b05 0x21a43ab8683028a) (w 0x111c5358314828b 0x355c59f85870856 0x236408883970d06 0x4461e088af028a)) (q (w 0x292c13a8d191b05 0x1d3438d886918fe 0x18cc3ab86830222 0x10ac0dc8a1a8223) (w 0x51608486230c4a 0x86e4548af10935 0x25ec10fc4b70285 0x12112c6d50d9e))) (q (q (w 0x11c1e9833104c6 0xdc4094812307b2 0xc3c5bc400581be 0x19541298bfe808f) (w 0x2e542648c12845f 0x8c63ad82351aee 0x2064118833d148d 0x92c1c58cfb00e2)) (q (w 0xc3420c87ef0cd2 0x102411380390c06 0x8c64018109061e 0x202204bc879012d) (w 0x19a401f802f0462 0x89c0ba8603083e 0xfe20c80370812 0x217401b8a451005)))))) (q (q (q (q (q (w 0x304a113c409007e 0xfc2048603012e 0x39c2d58480807f 0x1024301803f17b2) (w 0x89c3fc403f8832 0x21bc1c2403f807e 0x10240698602844f 0x8c62a48dd681a7)) (q (w 0xf6415387b30f7a 0x8d637e8c490466 0x11b407d80290ee9 0x26604c81270252) (w 0x2dfc3ab84a70ff2 0x19c22c80530d92 0xb14404821505aa 0x6045c5809b19ea))) (q (q (w 0xfc408880f045a 0x26e20486030c7e 0x4b443e8f8b0a79 0xf6411a82830122) (w 0x26c42e823317e6 0xe432586550832 0x25cc1138bff048a 0x34c40786fd0bc2)) (q (w 0x102420881750c06 0x14143f7803f1022 0xfc40881471006 0x4241978858807f) (w 0x2460c0818301ee 0xfe204830d007d 0x9fa04dc63f0071 0x16bc15140d389e6)))) (q (q (q (w 0x4b61c58a4681f7 0x15420c1c0ef0791 0xe3c27042278716 0x5e61c58178845b) (w 0x16a0ffc3c303fd 0x1c145e6405b8786 0x8e61718536846b 0x13ea11eceb31efd)) (q (w 0xdcc18b4241807e 0x9163658aa08487 0x962099c42d0265 0x178460242478302) (w 0x966149831c84a3 0x96e187898b12cd 0xe2139c2b70071 0x67c01c42758576))) (q (q (w 0x6760ce8038833f 0xe213bc2ab0071 0xb1401c427b8586 0xa2e31d803884ff) (w 0xe2149c6310071 0x18d401c429b8c7a 0xa8e31b8038853b 0xe2152c3350071)) (q (w 0xb1c01c42ab866e 0x1f603e8038855b 0xe203bc0770071 0xccc01c41a38346) (w 0x73e0e78038855f 0xe20ecc1d90071 0x68401c41d783ae 0x69e0d380388343))))) (q (q (q (q (w 0xe203dc07b0071 0x84c01c41d583aa 0x84610880388427 0xe210cc2190071) (w 0x7a40f24039842a 0x6ce0f481b283cb 0x6d20d7c1e9035d 0x7a419e41b583d2)) (q (w 0x7a60f48640842b 0x2d3215bc70b1915 0x95c0d742b98ace 0x8620d7c6070c02) (w 0x2c301425784fe 0xb0e0eb86268577 0xb16206840b1641 0xb1e04d807d1721))) (q (q (w 0x26c23080670589 0xb162058603007e 0xb8614586f50c0d 0xe0a09cc1391a3d) (w 0x1fbc630880f1892 0x171c2c785890016 0x180c5f780890b86 0x103404a840b081e)) (q (w 0x22640886ff007e 0xb1404ac1471005 0x5fc301800b036a 0x26c417e41b59022) (w 0x1b5451542e79c12 0x192c399872d0aca 0x1bd417381870c12 0x2c3c205862285cf)))) (q (q (q (w 0x1fe420786030d06 0x1c43f6811285e3 0x24f420a8a610f9e 0x161c5ad880f10de) (w 0x63c32a87290b86 0x2c3f7831d04b2 0x44e30181751baa 0x201404c843113f1)) (q (w 0x13645f980d10fae 0x49c40c810515a6 0x1bf42f088090252 0x203c152806700fa) (w 0x3dec3f782130072 0x2c04d817f0302 0x9fc2948175058a 0x299a04cc6030226))) (q (q (w 0x2643f940d1839e 0x180c14e82f08133 0x3642b68d8482ff 0x2fcc1bd89c1009e) (w 0x203c37e85e104a2 0xf4c131823102fe 0x6d417087ef07b2 0x2641b9811317da)) (q (w 0x103c01f86030b7a 0x26401b88108133 0x44e54886028133 0x37c04c8d9f1005) (w 0x27ba089c113003a 0x7428f80df0aca 0x44c3f9803f01ea 0x742bf83cc803b))))))) (q (q (q (q (q (q (w 0x7604c8803007e 0x182207ac2a50809 0x1b6c47f41138dea 0x2520c0c2f71dae) (w 0x7600e88110132 0x1dac4d281371ead 0x200445580d90ee6 0xdcc0e588df1baa)) (q (w 0xb6c1368224812b 0xaba04cc319062a 0xff415d8307070a 0xe2c294836106f2) (w 0x2044637880905c6 0x1c3c397801d006e 0x103c63788090a26 0x141400e838b0482))) (q (q (w 0x144a09bc0371022 0x14141c5840f1876 0x7401b88110482 0x404642872e836b) (w 0x1d5c0da88090b86 0x20441208b390ff2 0x4dc3f9801d006e 0x31420541b58c06)) (q (w 0x48c2c380d50a8a 0x202408c85c30202 0x204412085050716 0x6d41b0801d006e) (w 0x8961238aa8818b 0x314171814d0782 0x1fe43ab81b506c2 0x204412086031672)))) (q (q (q (w 0x4dc3f9801d006e 0x31453f8802818b 0xb0c096840a826f 0x4dc4048079055e) (w 0xa7400e840f02ea 0x34c209bc17f0c06 0x34ac19041b58f12 0xa045304241803a)) (q (w 0x6d4000824112e6 0x1f7c3dd87990f9a 0x8bc2f08a89003a 0x4dc40781330e22) (w 0x2f72000c0c51006 0x14cc64d8a7d0212 0x24842cd86dd0cf6 0x1c44544800109fe))) (q (q (w 0x4dc40785e1003a 0x606288030dfe 0x6d60628f091005 0xb74495822f0419) (w 0x203c0da86d50db6 0x3144018109026e 0x136401582b6841b 0x279440c8811123e)) (q (w 0xfc215842d058e 0x6d4301809b003a 0x83418d81c50c8a 0x1bfc09b880f0212) (w 0x27e2106c0c51006 0x14c425b822f1272 0x42410688171b9e 0x203c00081b502ea))))) (q (q (q (q (w 0x4de0628803026e 0x4b420589e50111 0x202403c82af0fe6 0x26c00087f9026e) (w 0x7401f860302ea 0x2792000c0c51006 0x204209bc1d30892 0xfc3018137028e)) (q (w 0x1fe417880c51006 0x3144ef8802826f 0x15b43c48972836b 0x3d541ec804f03e2) (w 0x24411983a7024e 0x20440448efb10f2 0x31440186ff003a 0x1122027c7f30002))) (q (q (w 0x314301840b012e 0x117403381b48123 0x203c02784f30122 0x1fe409b863300f2) (w 0x7401f860302ea 0x1eaa027c8090fde 0x1f7c69e84ff14fa 0x1bfc2f08133045e)) (q (w 0x24611187ad0e22 0x102c0338c1304d5 0x18cc01f8a051a4e 0x26f433e403f8c06) (w 0x331c01f88110b22 0x1ebc4068091101e 0x1fcc75d80e511e2 0x103c301817500f2)))) (q (q (q (w 0x31440186ff003a 0x13c38888090002 0x3be418a403f8fde 0x4240e08b4b16a6) (w 0x1a0c3198144809f 0x103c301804f101e 0x31440180010dfe 0x8540968088809f)) (q (w 0x13c3aa87570fe6 0x314401801d0c06 0x262027c30f0002 0x1c441d1897b11e2) (w 0x180c3198cfc8113 0x13c3fc8c37101e 0x24600080c51006 0x200c301863300a1))) (q (q (w 0x2e82028c80f018a 0x272c10385730172 0x25e388865504a6 0x2bc0c587cd1775) (w 0x25c69e87bb0cae 0x1444908e930b42 0x22404883b3075a 0x42402787f9186e)) (q (w 0x740ba8001007e 0x1fbc06288030dfe 0xbea000c6030016 0xfe07081250046) (w 0x3882027c2a504ad 0xa941078327033e 0x2261c5830a80a3 0x37c1b88e7b0009)))))) (q (q (q (q (q (w 0x24615583fe800b 0x25e0d384231c71 0x2660eb82a51551 0x35ca062c0f10401) (w 0x1b5c084892b0c22 0x4b66a28112824b 0x315417c80290331 0x1e543d2836b05ae)) (q (w 0x5160748000826f 0x193412c40ef81de 0x19b40f38d0882eb 0x3094000419f8e22) (w 0x179434a84c10826 0x6d621d89530c5e 0x147a0f3c17511d5 0x5162828745028a))) (q (q (w 0x20442aa80c70a3d 0x139403b807b1b06 0x31e22d846109da 0x3d20f8cc5d1b05) (w 0x7ec40840f58782 0x146c7b24201889a 0x8842ae855f0de6 0x204464e85e705d6)) (q (w 0x10647a98b010a7e 0x14143a288690842 0x88e7cb8cc4841b 0x3c44cb81071b05) (w 0x15ec25742338716 0x906242822318ba 0x23aa123c111117d 0xc7212bc8e518fa)))) (q (q (q (w 0x1acc051426b86e6 0x61c1a140a38d7a 0xaee4c888e4856f 0x19ac36c8bfb0ea5) (w 0x7043858db716f6 0x10fc0ec86288587 0x235c06a83f4858f 0x17940d38a1c85c3)) (q (w 0x10ec19f42938526 0x12c64742f18546 0x7c30b86190cde 0x3dc1c981b9023e) (w 0x1b6416c83291552 0x239c37e82f905a6 0x22bc15283c105e2 0x21a406f837f11ae))) (q (q (w 0x47e34e85291086 0x106428880a908b9 0x12142828c5d1b06 0x10ec2f3850e85b3) (w 0x118c0b0829917b6 0xb6421e84571292 0x1414434838b07f2 0xb6408f88be85b3)) (q (w 0x1d3c22888ae85f7 0x360c2d9871b1b6a 0x23ac6f7809b0e8e 0x121445f82d905f6) (w 0x14f477e80c685f7 0x12142828c5d193a 0x113c0f840c78136 0x23920f8c4850832))))) (q (q (q (q (w 0x2c7417fc56514a6 0xaea180c37f051e 0xdfc18088eb0016 0x15c64e42bb81be) (w 0xaec180c201087a 0xaec16c430d83e2 0xc0215dc843061a 0x2d5a0f8c2d903e2)) (q (w 0x393459d42d986f2 0x8341004301876a 0x6b632681ac8403 0x6dc11b82e900a1) (w 0x864107827304ee 0x802028c2a303ae 0x6de282874502c2 0x83a018c0350061))) (q (q (w 0x7e201ac1f91cd6 0xdac763420184ea 0xbde5f182f6861b 0xc46193834f0425) (w 0xc5e32b81930be1 0x239218cc0f71d71 0xca4152818f0016 0xf0417c82fd05a6)) (q (w 0x16d46768d828643 0x16c65f86df0e36 0x35406f884314ce 0xd8443485050642) (w 0x16d40c143238782 0x299c02d8cbf0e36 0x45c4088cbd1086 0x21a419180f7022a)))) (q (q (q (w 0xc8e34e80790782 0x1ba459e80d517b5 0x1d0c02d85b30dbe 0x21a41c4838d03c2) (w 0x2392194c323115e 0xeac1458c510326 0x4046758a4b128e 0x32fc38d85b51b06)) (q (w 0xacc1e1805b0d16 0x3844218a6704be 0xb5449a89b701b2 0xc8c457832911ae) (w 0x239c37e886906c2 0x107401c428b8222 0x19c628809b06fa 0x2cf409383ab01b2))) (q (q (w 0xfc13f81b904d2 0x1bf429389471ae6 0x444473810105aa 0x6741308b3c8073) (w 0x9fc1558091030a 0x3d54132876884c3 0x9bc16e867f100a 0xb3418d83150966)) (q (w 0x70437e869d1232 0x239c01c82610202 0x146411240398222 0x8961e0814d05c6) (w 0x311c11e805f03c9 0x7fc13f8c0d057e 0x209a02fc3c107fe 0x32f44f6884315ee)))))))) (q (q (q (q (q (q (w 0x160c2128c0683ff 0x7d406a818f11ca 0x2bdc41380710252 0xdfc740423d9b06) (w 0x7fc07f823d1086 0x32fc36f871b0b6a 0x6e40f2825f00b6 0xc6467041e58222)) (q (w 0x3e5c049425f997a 0x16cc2da80011b06 0x36d417582e9046e 0xf0474b832f00b6) (w 0x4a406a804110d2 0x210c57b882700e2 0x17c15281e504be 0xf044348111044a))) (q (q (w 0x8dc1a082868083 0x24e0dc81db03ee 0x3a5c174805b046d 0x45c1e080931b86) (w 0x12742c18c0680b7 0x16cc2da8e8f1b06 0x370c74b86e51b6a 0x4e08b80130782)) (q (w 0x16d447286f50479 0x7d43e18adf031e 0x8a400981b900c6 0x4a442180d500b6) (w 0x339c08b80711dca 0xa941e08dd503fe 0x21a4088822500be 0xdfc06f83208027)))) (q (q (q (w 0x2bdc009882680b7 0x10408b805b1086 0xe445783c1044a 0x73c11c40138516) (w 0x2bda01cc38903c2 0x75402740418782 0xb1a027c0770136 0x9c202dc09b0d06)) (q (w 0xaac116405f93a6 0x4460b783f08127 0x6261ed8189049d 0x299408d85231ec1) (w 0x93419686eb05d6 0x9f415281d70132 0x211a0edc3c10312 0x4400041e5926a))) (q (q (w 0x1b12008c01b002e 0x84200bc4ef0cc2 0x15dc069401b87c2 0x420fac5db0bae) (w 0x2a1c0fa85b10b56 0x1c6c250801083eb 0x7de3a8874f14ae 0x14ea0ffc1a30611)) (q (w 0x45e15781d5022e 0x8966398e9d08d9 0x8a65bb83a1199d 0x153211cce2d0561) (w 0x31bc457423d8a96 0x936152824c84bf 0x2ea2130c2730309 0x6e4108427189a6))))) (q (q (q (q (w 0x8c07f8072850f 0xa2e09482fd0246 0x664526804b05ed 0x1dcc6738bf7024e) (w 0x1e7c14580d901c2 0x31643d6877b0f2e 0xa2e13186fd0736 0x276c0fe82b1933a)) (q (w 0x1daa159c3731a86 0x36f412142bf9bfe 0x66409c42e9861a 0x2f1462c8dbd0f2e) (w 0x136417480e103fa 0x98c09b87b3054e 0xdcc0fe83d907a6 0x25e14d8096826f))) (q (q (w 0x178412884311aa1 0x6660ce82008273 0x842100cc6f116d 0x3c0a153c325069e) (w 0xba608486451886 0xd610780630069 0x862031c27b1c8d 0x9ec03e806301a2)) (q (w 0x1c044594063854a 0x9c40e340d18dfa 0x339c15f41c797ae 0x38406c82710fc6) (w 0x101413b8f74841f 0x82c6ca427b82da 0x15b4596420b847a 0x1b1c55c80a6847b)))) (q (q (q (w 0x10bc0f0868b13d6 0x29e1c4838d0eae 0x33407d8275002d 0x75c31286e70e96) (w 0x5e3aa829d0d06 0x33603b807b02fd 0x3d5409380d9068d 0x2cf4675810117ae)) (q (w 0x39b20bfc2d50e02 0xa0c3d48213166e 0xf640fe839f0732 0x61c01483391a86) (w 0xf4a014cf630912 0x276a13ac3d71d62 0x10ac161429d853e 0x3dc29f85430dd2))) (q (q (w 0x316413a42bf9dba 0x1bc3b587731c5a 0x48c09480f901fe 0x3b456c830a81f3) (w 0xeac1d887a881db 0xa64747427586ea 0xddc62c42c385ca 0xda405a42f787ae)) (q (w 0xbdc1ec40b5871e 0xc2e035876a85ef 0x1dac3ba8e3d0fc5 0x49c091806b01b2) (w 0x3cec15c82711baa 0x8f46ea82710572 0x9a47c38a0a8633 0x1e6c1778b6d04de)))))) (q (q (q (q (w 0xf64360831f06ee 0x1a9a134c29f07ae 0x7342d186131342 0x66c53e89ab03e6) (w 0xfac3cb879f0ed6 0x32a417b83a51eaa 0xa7c1eb88df0206 0x1bfc5ab836706ee)) (q (w 0x7361bb8b568337 0x2fe16e80bf0635 0x4e39a87570025 0x351c0ab863300bd) (w 0x17e27987550d06 0x49a0f9c013117d 0x3646588c590616 0xa1404a42dd9baa))) (q (q (w 0x60204ac3d91846 0x8e40914181831e 0x97211cc2d5189a 0x28c461680f7142e) (w 0xbbe1ce824f0832 0x9c45e282b90449 0xe741278483116e 0x1dc22e4225890a)) (q (w 0x78c05489490c06 0x1414226851103f6 0xbde127841904fa 0x1d8c12f8c6f0449) (w 0x7440a5883c844b 0xbdc11288bf1152 0x12143b1839d049e 0x12143b182ee8297)))) (q (q (w 0x15946628144844b 0x15041458b9685df 0x2b40e88d4307b2 0x48c094837301ee) (w 0x147c06a84ad1c5a 0xc3c2e285c30aca 0x2b620c85050e8a 0x7442e182ef1079)) (w 0x8942c3827d015a 0xe7417b824f0832 0x2b60a584850ec6 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,17047003262),(2,4362510365),(3,16108069005),(4,220453289377796),(5,1974501),(6,14161658060),(8,14631420108),(9,9408924968261799911520),(11,631422266339584894192486891560),(13,470472832268447833186288853032),(14,80273342496821),(18,178125984538633),(19,1148535560240545856),(20,574462213382665559548675661864),(21,405366852517666837),(23,123708011634800),(24,134154848116869),(25,16107708528),(26,574473698805677192465142054952),(27,1843415),(28,7121294493397645951016),(30,134155184259205),(31,29140413759493),(32,633902378027315074980700725393),(33,21460573363691889757585447),(34,8523620417),(35,14362271799),(36,1008923972798693431),(38,127556637491281),(39,1085473625350397992),(40,4685801177438910023809953220173864),(41,463924641380319239),(42,8523669551),(44,70125372265993148158066823),(45,1148550411633877032),(46,67076719624269),(47,9408924972110761672866),(48,9224471039422762213428),(49,574462515909799849223290757160),(50,30240126771220),(58,16107044928),(59,9195020328),(60,106115153920052),(61,9195003944),(62,9731907624),(63,67626139557933),(66,106115154288692),(67,59377654865940),(68,846774597487591476),(69,7564011834922329317509),(70,55531914272813),(72,77378373754336014173110312),(73,8449478078355202277416),(74,4132462521416675663913),(75,8855468561068240969768),(76,9408879915220948369448),(77,16175145000),(78,26941189210134),(79,53330676514845),(80,279804977649876333548764725277),(81,9408924965513020973233),(82,968388282383106183),(83,5172611206154930343541490930958388),(84,1008927827197304988),(85,1013431975908974737),(86,631421964071232016382346141736),(87,6778396717),(88,508963388110790697),(89,240188780698889960293157453830),(90,8449410521610939695156),(91,1013431426019229760),(92,55529901105197),(94,69826572492829),(95,531454995149791251),(96,8523276338),(97,454914143926263849),(98,869295894159401012),(99,77077913340000665210716200),(100,120960306020489),(101,69827176570927),(102,1040411787466358824),(103,594280437793124716511207915572),(104,15436529783),(105,15101280465),(114,8523358267),(115,1148550411231920335),(117,10000425012),(118,604181237028121879175312220212),(119,10537312390),(120,10537312308),(121,10000310324),(122,77380661164109204261437480),(124,35737685008404),(125,1148541615004549206),(131,134155116716180),(133,8855437075458569986205),(134,47832917008412),(135,6913007703),(136,633902377437019262421562433588),(137,1062975421309026468),(139,968374534258720808),(142,15436791927),(143,42373686157767964742490440970579386408),(146,463925193283657781),(149,633902378027517755657307947100),(150,8707894648065009942676),(153,69825901289551),(154,1008892084880842760),(155,4132521085804353069096),(156,6612793475200656524630036025098280),(158,9194348573),(161,33854018585804027250196524),(162,8117535774116509098116),(163,794711),(164,490925348289355796),(165,631421964071232016382346838056),(166,106115288719412),(167,69822545502228),(168,3800421125340654764054),(169,66498963579883003948712076),(171,1148550411634614448),(173,1026940575633997924),(174,6375858196),(175,1031427681042202664),(176,125908510883892),(177,123709487816756),(178,77077913330981370321977396),(179,9002857885867223064628),(181,140752589136017),(186,62129185398825),(187,70126147159865124417929269),(188,120958628175924),(189,9408924972110761697442),(190,1148541614736023735),(191,56078784438312),(192,35667038312789403033313321),(193,119860593139845),(194,140200686117036),(196,77380661375804778315612350),(200,6510215197),(202,14362787863),(203,10773132750418941878276),(204,72846340749789057327202344),(205,4169356009563692105769),(206,95118829191208),(207,69826572509280),(208,125905692565544),(209,90718635196456),(210,125905154768936),(211,125905155432488),(212,62128581353501),(213,2271845296823081182914411956944900),(214,572019281861451805),(215,604184865318429929678664278057),(216,633902372935536255949309526038),(217,1026915284114505769),(218,9372026980363983839378),(219,1008924526312685620),(221,17531453724441157293981700),(222,125909182161044),(223,56630687965263),(227,19608405105157689628759288644561420292),(228,8892312537111576248453),(229,224855966785577),(230,62126769414185),(231,100617059360808),(232,6509994013),(233,9408924972660719100111),(234,100616522227752),(235,127005875298344),(236,127004801294376),(237,5192928280498935758526530489589800),(238,127008962437172),(239,572009384579162156),(240,869298643609600052),(241,131956228079773),(242,1035913683047735349),(243,8855446017228895854633),(244,1080992019110461481),(245,69826572566636),(248,9408848402116372070452),(249,9408924968261799116864),(250,140754602959008),(251,2854842513473898843519724286604945956590166180),(252,8560118009300698333224),(253,13154541620),(254,4362510381),(255,73751264200033611230380072),(256,131953610063937),(257,34156250045217882449068076),(258,73752223295598211705315364),(259,8523710524),(260,531472590289100822),(261,2393604140928851639605348983521308),(262,8412724222138808459360),(263,34155733477829325300604945),(264,6789194543930004275240),(265,8560118009300832780328),(266,105565532897321),(267,8892199939422297325608),(268,8560118009300832550952),(269,8855301946575068201014),(271,33854018585813373099032620),(272,981902929958592674),(273,13825712261),(275,120960373202996),(276,7583834167),(277,3763527634444456624148),(278,8449478081654073696308),(279,67077122334797),(280,6510305340),(281,1008919576765530164),(282,69825297309743),(283,102266259734690),(284,31132238193045302004580356),(286,7584096333),(287,55528558764037),(288,1148538315932450973),(289,59377990410260),(290,9408839381171007447110),(291,9408924972110693793856),(293,454893802491289622),(294,631421963886624946462603321384),(295,131956026753228),(296,64878099079175),(297,8187912261),(299,8855464099247370567740),(300,59380406329385),(301,9408668240540568223894),(302,16845930644),(303,123157516910657),(304,1148524020670799912),(306,3691323399),(307,4685977453959947206716),(308,4169401057655331913769),(309,55529699713065),(312,7584096335),(313,106114751766568),(314,119688009821171855262924804),(315,106114751782952),(316,7895909104260166885417),(317,633893309312767021186458820648),(319,132504104607784),(320,1459222910895161353),(323,6789194542828612812839),(327,6174449693),(329,127008962027560),(331,62128917159996),(332,12013690932),(333,15638241320),(334,62126769479721),(337,15638257704),(338,106115288719400),(339,3874408231249658874001166062125096),(340,8523620381),(341,106115287646248),(342,132503030603816),(343,101717106917416),(344,18777434689602360729430819805101129768),(345,4169428067157730041896),(346,1085469776657268881),(347,103914922713189),(348,794715),(349,9408848402116372070441),(350,2140029502324369170438),(351,631416523351163985197426712617),(353,122607560253492),(354,7932829615108083712040),(355,1071984270166253608),(356,1098999265894645873),(357,15717548459156403866714118),(358,495452587550908438),(359,1080964527896445060),(360,1819524072808636460),(364,62126769381405),(366,2398360485498777313301),(367,14765154356),(368,508962287257051189),(369,12282388532),(370,12550823988),(371,8449626714736635117621),(372,4169428079253096161309),(374,15053092665431323000910),(376,8523364136589884194856),(377,114362363994247),(379,72543814300125702453100584),(381,631417127814244947442547556392),(383,1008924520742649949),(384,69826908110903),(385,846777896022474804),(386,9002857885867223318580),(387,9002857885867223187508),(388,9002839868169239298100),(390,3959857172),(392,4705987024999377424435598043922472),(393,15503909014),(394,34088551759894),(395,55531914305581),(396,62128916963369),(398,55529364168745),(418,531458295094239254),(420,139652338819101),(422,6308945990),(426,72544109497566628746117172),(427,77078282130749906077515828),(428,8449478085502699847732),(429,73751559374979630942552116),(430,67077793030189),(434,9445818460806594298029),(450,1026874047126208553),(451,9003002013150866473024),(453,2007092),(454,106115556941876),(455,16443547700),(456,1148524020133707828),(457,1080982120351064196),(458,33854018585800178959499308),(462,9445881515601102069975),(477,62129185718340),(478,9002839868169843277876),(485,4362559543),(488,8560329701575210754183),(490,4353895527686773112879),(494,604172774658092072706648473652),(496,855785096552194183),(498,9002880406064718970932),(503,15369773275),(506,81371444584508),(509,6789203555527171481652),(512,2292152471877200837595484930490372),(513,62126769479697),(532,1824005680592560149),(539,120960708747316),(545,7932982731445617000468),(546,9408879933364500881543),(548,1035945575865442438),(550,14429495348),(554,963875883843239997),(555,8117513257766230212660),(561,896305396288897076),(564,55531578957860),(565,35667333523754324494532645),(566,224306412503116),(570,463918595073040425),(578,17114521807),(579,2393576899296073490015797368635396),(582,67073766473773),(585,134155519369363),(598,8117490719426792824966),(600,72544109479557728331432071),(605,572024230469492830),(606,6789068413999151546420),(609,123160135065756),(611,604182446138273791361476362268),(614,50581092057133),(619,6174498869),(627,255033179546553311831286497284),(641,3320801288470640820242),(646,702644564997996597),(647,9003029042996780089491),(648,120960373522484),(651,103366442246196),(652,1148524020133584948),(655,14765555860),(659,531458844581601302),(661,314473646385381391720050688063),(662,69217939977452939333476404),(663,1031425481684066356),(664,51682885550102),(666,15101173908),(681,423388948615282714),(688,134155116699796),(695,62128917159965),(698,314470925675070932103314489390),(714,572024229798355023),(735,8523358263),(755,15436906723),(757,59380406452284),(765,1044958821762605192),(802,56630687752199),(803,47832446869511),(819,131957301805228),(870,572019281391935567),(907,463926290647785513),(923,132505782591621),(928,69826371108911),(929,9408924967160811716770),(931,132506722082952),(946,213856219611140),(947,8523276326),(949,218254266122244),(952,60480052568102),(953,222652312633348),(954,224851335888900),(959,6778658893),(964,405366852517666820),(978,216057927548972),(980,217707194990636),(982,222105241501740),(983,224854020571180),(990,216060075294796),(996,69824827506767),(997,67077793497165),(999,3252549),(1004,3252551),(1005,3318087),(1007,222657145061452),(1009,217709342736460),(1023,33853944789827131569438764),(1041,47832715681845),(1046,47831507435527),(1055,54429382639636),(1065,62125158744081),(1067,1103486374659940518),(1081,222653050953734),(1100,1008928926910300366),(1105,906210194052786850746367066150),(1109,18135842856281025699545094),(1131,32989040254996),(1135,5838807047),(1140,1787976883573596178),(1144,67076987822125),(1154,67626206666772),(1156,69826907979838),(1157,8523595831),(1160,73753330478608783041503428),(1165,8523620407),(1167,5838921748),(1170,51682885394454),(1171,47832917008437),(1173,47834259308599),(1177,15369691284),(1182,56627600588807),(1183,127008962699430),(1188,968383332164452484),(1192,8523726910),(1195,3691421701),(1197,255033179546553315131432206357),(1198,7248248891),(1199,3320765255823988736044),(1204,13758603411),(1219,1044962122311065735),(1227,13758603412),(1230,62126769537041),(1231,127558718603428),(1232,4169455102501000265774),(1233,33854018585810625662386222),(1234,1819489987478298665),(1235,8523358256),(1237,64877025083411),(1238,73753330478608783041462468),(1242,1004367593928802326),(1243,32989040255012),(1245,62129185456164),(1249,8523620432),(1251,454892702644117542),(1253,8523710556),(1255,1080989267109191734),(1261,4362510384),(1263,712712),(1267,62129320009796),(1270,2751643665),(1283,30829305680793252013326340),(1286,455617248938158362201187606598),(1289,7248240693),(1291,1220630),(1295,67077793423452),(1299,50581561843732),(1303,1126034062429315219),(1304,14899929238),(1309,1044962122512515238),(1311,14765162565),(1312,134154848600212),(1313,4362469405),(1314,8523538497),(1321,15369732311),(1324,14362534021),(1329,118210789040275),(1336,38387490413869084560539692),(1343,8523538487),(1348,69825767161901),(1352,132506252222621),(1353,62129185521700),(1354,13154099221),(1358,8523251547150365376687),(1359,950368930701697046),(1362,8523595838),(1363,8523538494),(1364,9408708773487305965734),(1371,69826572509278),(1375,13154099222),(1392,47832447107091),(1393,1085494518889906311),(1398,3557064733),(1399,114362363740231),(1400,819740898450972726),(1402,9445881505698315427862),(1404,6510329885),(1413,51682885427238),(1416,4362526749),(1417,35737819324445),(1419,62125158727697),(1421,69826572492892),(1429,59380406648868),(1431,30829748465705265861550086),(1436,8523620444),(1437,64875347238962),(1438,450580),(1440,1837530776884428881),(1442,15100780677),(1443,4353940564784772931625),(1444,2751700997),(1447,134155184005268),(1448,572024230804594735),(1450,69826572197929),(1453,15503966423),(1465,450568),(1467,4362526768),(1468,14362787959),(1478,69826907979835),(1479,69826908004411),(1481,968375087236694163),(1483,968383331761438748),(1484,62129655373895),(1485,9371914363979785339006),(1486,62129185767492),(1487,69826572492860),(1488,19345063877848428137775132),(1489,32644391618763516815966236),(1494,4362469423),(1495,6174498845),(1496,531481387656945711),(1497,60480052568134),(1500,125908846616723),(1502,3542180230654153293840),(1505,4132476041012858945552),(1506,532539),(1508,1148552611329007782),(1509,125908847050900),(1511,9371815281487770419216),(1515,64874877435942),(1516,1148550411231936732),(1517,9003020034147653746836),(1519,14832099425),(1520,1824027674583752780),(1526,8523358261),(1528,59380540940324),(1529,531481387456012367),(1530,7248552027),(1535,59380540940356),(1543,1148522920622260288),(1544,108309479465020),(1553,4362444841),(1555,34155954847753864198029341),(1556,1783487578738401321),(1569,35737819275286),(1571,77075920911479125554020514),(1572,531481387657076783),(1574,463906499438460975),(1577,531481387455881295),(1578,3959857188),(1583,14610114074992253001772),(1586,77077212210541897152167974),(1587,67077457584181),(1591,532535),(1593,405366852517634096),(1600,963856087936049173),(1619,8523726935),(1620,7919591511),(1635,132506655146191),(1636,1148545463832297679),(1637,508963389520404559),(1638,4362526773),(1645,15369650324),(1649,8560253110688288637014),(1650,129757943210148),(1651,26642407428),(1654,134154513129620),(1655,213859374194732),(1656,8523276341),(1657,122060220809351),(1659,7248511027),(1667,4362584093),(1668,69826572509246),(1669,2751627281),(1670,15369732244),(1674,1148550411634614491),(1675,9408852908469007302810),(1681,8080498149338322731155),(1683,1085495068646211720),(1686,77380661380303427321823394),(1690,140200551833772),(1697,4362584117),(1698,124809335308436),(1704,727944410211952903635519995910),(1710,67076383744045),(1711,8523538514),(1725,69521647351997886754103337),(1730,3320765255821304053764),(1731,1819489987276906525),(1734,122060220588179),(1735,454892702778335252),(1741,4686022498755535536207),(1742,3984951620871116988437),(1743,712724),(1746,8523472967),(1754,9445881521098123124919),(1756,8523489359),(1757,56629010030633),(1763,69826572509271),(1764,232759023551604160548831281156),(1767,67625804152854),(1769,98530332310453589293457414),(1770,3557105669),(1778,8523210791),(1783,1157565304919687264),(1802,5838905373),(1808,869299743725289634),(1819,76775645027646455489609894),(1828,127557308579909),(1829,4686022498755535536175),(1833,508963389318815791),(1835,62129655373872),(1839,5172611206156221633643797888123037),(1847,97314363261008),(1852,31133160660864922755940356),(1854,34154294447124747430969348),(1857,132506654990502),(1861,9408884439714383716527),(1862,29140413947945),(1864,418872699906048006),(1865,8523726942),(1869,47832446976007),(1878,252555787978608090124245843972),(1886,15504023716),(1888,62127776047141),(1892,1008911878170869847),(1897,572022029969711126),(1905,47832447131665),(1917,531481387657338959),(1927,224853684822022),(1936,127557309071495),(1940,1035927976698978364),(1941,292764215100547094),(1946,10133602312),(1956,22541464928273),(1962,180229),(1979,117657878831238),(1984,463926289976598566),(1991,604187283280763150677070028996),(1993,38386973868998526354579500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742106 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac47382b3117d 0x1d8c1ce82f7015a 0x2b60a5830f090a 0x8e204fc379013d) (w 0x52e4ab88d706c6 0x6400780150001 0x22bc0e8883a801f 0xae411e81c6802b)) (q (w 0x40459e803f01b2 0x184c105401985aa 0x6944dd88e4838f 0x145c1848361030e) (w 0x82e1c580eb0532 0x90408c8969049d 0x79208cc00f090a 0x34401980150032))) (q (q (w 0x2b42828cf30232 0xbfa00cca31006e 0x210c1bf8c2705c2 0x46400c88e7115e) (w 0xcc2828cf31462 0x211200cc037015a 0x9c466d878913ce 0x48c06a82b9047a)) (q (w 0x14f407b81d1172e 0x1ec08f801f0a0a 0x88c01b80ad0066 0x121451880190726) (w 0x1c6c2f380608033 0x113417b81611292 0x33cc29e80190716 0x3c2828037090a)))) (q (q (q (w 0xa6c0d381f88033 0x97c45f401f80f6 0xa0c033821080c3 0x665ad80188233) (w 0x9044a489690441 0x47e00784850446 0x69e41e8ccd1075 0xe5c39782451e51)) (q (w 0x7e62b8837f07a6 0x36c2668baf09cd 0x230c16a88d701c6 0xdfc2b881f91152) (w 0x333445f40db834e 0x10ac08f80db115e 0x1414518853d01ee 0xe5c293801481b7))) (q (q (w 0x88408f871b0e9e 0x28c41b2853d01ee 0x9fc3ab87430136 0x6428280d101b6) (w 0x2f6a06dcb5b001e 0x115c14c80e38a1e 0x179c4a48463023e 0x2c2268cf30a7a)) (q (w 0x64007838b0a0a 0x284a06dcb5b01b6 0x171a0d3c21d0ffe 0x3d20fcc4d1157e) (w 0x1442140f58eae 0x5cc07a81f9117e 0x119427b87370146 0x7408f842100f6))))) (q (q (q (q (w 0x33cc29e8d8d01ee 0x64282809b1462 0x118c2a2400581b6 0x3c1c5850506b6) (w 0x407981fe8147 0xabc08b80a3022a 0x140b2838b05c6 0xdc007801901b6)) (q (w 0x5415f81e4800b 0x1414068853d023e 0x212a00acb5b000a 0x14f408f81d10632) (w 0x42a00cc0050a0a 0x6424282bb03c6 0xb7200cc005002a 0xf641e980f90522))) (q (q (w 0x9ac41e40a386e6 0x289a068c1d1108a 0x15943a381f706c2 0xc411080d50076) (w 0x1b7c38d825d007a 0x1d5c3a183c11b6a 0x7408f842101a2 0x2c679853d1b1a)) (q (w 0x142828015090a 0x22fa00ac00f0032 0x2c472801304d6 0x160028019002a) (w 0x115c14c85e701c5 0x25240b0811f08c6 0x2d6c2268cf30a7a 0x4e007838b0a0a)))) (q (q (q (w 0xa7c11e827118e5 0x1400940158572 0x3fc0594005806e 0x4e094812701b2) (w 0xc4c232809b0159 0x48c09480f700ce 0x1594268851f01aa 0x16bc2c385c30b8a)) (q (w 0x16d42d980110832 0x12b42864019800a 0xf4403d84950192 0x10ec189846108b6) (w 0x34200ec00f0832 0x48c07b8541023e 0x1594529851f01aa 0x10642c385050b86))) (q (q (w 0x16d42d980110032 0x80c5d94019800a 0xc345cb884506ba 0xcc0e88567120a) (w 0x1194215811f0136 0x4a407b80670a82 0x294c28f80d50246 0x170c2e2856509a2)) (q (w 0x6424185870a0a 0x16d42d980110832 0x1bf477d4019800a 0x159c5cb88451786) (w 0x47c0f4869d03a2 0x19c189854108ca 0x48c0948d0b01ee 0x1344529851f01aa)))))) (q (q (q (q (q (w 0x14142e185c50aca 0x106400c84830b0e 0x142da85b30022 0x252405280008033) (w 0x14440fd80f10152 0xe2c226841919da 0x442d785050032 0x3c00285b50b66)) (q (w 0x76151801c8033 0x51406a8b3d115d 0x10642c189970306 0x642da85b30022) (w 0xbea018c0050b5e 0xf3c0188843027a 0x16cc008801d015a 0x142d780190b6a))) (q (q (w 0x47c0338134803b 0x6404d80c70e8e 0x16d42d980110b5e 0xaea00ec01d000a) (w 0x23aa018ca530b06 0xc740ba837303e6 0x16cc008803111ca 0x142d780190b6a)) (q (w 0x8cc0f8401d803a 0x16bc2da8019003a 0x1d044af4005800a 0x3c126401994e2) (w 0x75c7108856803b 0x42018c00f054a 0x1ea2019c5830af6 0x72201dc36b06fa)))) (q (q (q (w 0x1ec2108479086a 0x1ec04b403d8446 0x2960078236812f 0xfea054c00f03c1) (w 0x3c11040ad801e 0x31e0078e5e8167 0x34b2064c00f06b1 0x3c15a40d1801e)) (q (w 0x38e007817a81b7 0xd5207ac00f02ed 0x3c06740f9801e 0x42e007827a819f) (w 0x29a031c00f00c5 0x3c15340a7801e 0x4d600782f0823f 0xb12028c00f00a1))) (q (q (w 0x3c088413d801e 0xe600780388223 0x5a0a2c00f0621 0x3c6234017801e) (w 0x3e007805e82cb 0x4202fc6910149 0x1f42fd41738afa 0x414218407d8822)) (q (w 0x2a7400f82ce820b 0x261c71b83bf04ee 0x7e0eb82a30bca 0x1e220bbc82d1155) (w 0x334028417b805a 0x26417580cd854a 0x15b401540998e6a 0x7262bf8bd88307))))) (q (q (q (q (w 0x2f2431286ed0a41 0x78604d868303ae 0x7d202fc05f0ea5 0x4bc2a941e58eb2) (w 0x1dc000412f8b3a 0xbd439941e980f6 0x3c8422441f19656 0x2a5426b41f388b6)) (q (w 0x10c30b41f7861a 0x73c19340438c2a 0x76e3ac81da839f 0x22e2013c02711c5) (w 0x23720fcc8ad000a 0x268a0ffc8fb000a 0x24242b38db904de 0x2ce44e1805d1d26))) (q (q (w 0x17638886fb0b32 0x22f2108c50308d5 0x23b210ec8c9000a 0x239a110c8d9000a) (w 0x256a111c247028e 0x8440d3422585aa 0x315450984d70ace 0x52404341a785ae)) (q (w 0x178418b414986fa 0x2d446f289c68423 0x48a119c7110df6 0x2e4c06640ff81fe) (w 0x23d400288da846f 0xa4c5dc80008473 0x238400289008483 0x1445c981e8848b)))) (q (q (q (w 0x6d653181b480a3 0x9062f289870481 0x17941208cc903c5 0x782120c2a30016) (w 0x3a0c02d803301de 0x1ec5cd405b83ae 0x29203dc313026a 0xa9404c81651d16)) (q (w 0x3d2052c1d70546 0x2fcc09c40ef8c5e 0xd8c11240f58bc2 0x4d616a8c4d06de) (w 0x26dc11d83990449 0x52c09a83d907a6 0x10c209ac2d5189a 0x1f6c0218d510cf2))) (q (q (w 0x52e3d2879d0f5a 0x596002803711d9 0xd7411e82b912bd 0x1745c782710196) (w 0x210202ec7110df6 0x8da065c84d000a 0x78615281d7127e 0x78447182410131)) (q (w 0x7fc10e817f03f2 0x5fe0e8805d0196 0xdcc1e7830f0051 0x1ee002807a8053) (w 0x90c11882710055 0x8e414b864d0bd6 0x238c02d824111c2 0xdcc01481f900f6))))))) (q (q (q (q (q (q (w 0x7fc15180cb02fe 0x3af2014c05d03a2 0x17605280990342 0x1dd2014c1470051) (w 0x3b043688b4100a6 0x3392029c2d5091a 0x2c03a407b8536 0x64c02982390133)) (q (w 0x89406c837d136e 0xae44ab8123038a 0x4045eb8b3b0756 0x14e48d82d50dfa) (w 0x2f0c0a780691e1d 0x2adc00c801308da 0x270c5c782b90ada 0x1bf42ca8b390b32))) (q (q (w 0x348c05940a58e22 0x29605280288167 0x10c4011883f1aa1 0x48c09480ff19ce) (w 0xf0403140238dfa 0x83c49988e3104a 0x8e414d802301aa 0x1f8c3d087d70272)) (q (w 0x9c411e87df0f7a 0xae40fc81d10196 0x2cc53140238dfa 0x4f45cd896901d2) (w 0x1d4002804f007a 0x8740fc8023004e 0x74402980a50196 0x2fcc0d340238052)))) (q (q (q (w 0x1ec11c85e10c9a 0x3642b681870c96 0xc3426b8c551426 0x3d409b403d8dfa) (w 0x1e943ed879d0562 0x98c5f6803d0f5a 0x350c1ec81fd026a 0xa437e802306e6)) (q (w 0xa6492803e8047 0x8a01ec07f1ab9 0xa9400f4023828e 0x22ba027c8ad11b6) (w 0x239c45f88ed00ba 0xa9451d805080a7 0x22bc151843b03ae 0x14647388bf11b2))) (q (q (w 0xdc45e804f11b9 0x189437082c8809f 0x22b415182c703ae 0x159401b88dd1082) (w 0x6b40f589cb0cd6 0x1a7439a804f0c9a 0x13e0118cf100a2 0x22b202ec0371179)) (q (w 0x174017807f806e 0x13c678805100bb 0x77c25d404f8046 0x19b468487cb06ba) (w 0x9440a540518e22 0x23940fb85e10422 0x15446c800b041a 0x1d437d8cf1115e))))) (q (q (q (q (w 0x33c402e405580a2 0x8c027805100aa 0x21046408064809f 0x59447181e502da) (w 0x8e202ac0230442 0x61c325864d00f6 0x32041bf8aed010e 0x594471801d1082)) (q (w 0x7e434e80230442 0x594013405580aa 0x8c027821d00aa 0x1dcc0258126809f) (w 0xd34014848d0f5a 0x1b6c28083af076e 0x1c446af8aa70b4a 0x5b40f240298206))) (q (q (w 0x19645c883b00ab 0x84c24982730061 0x7c4268003019a 0xa9415181d703b6) (w 0x23ec00e8846803f 0x367200fc065003e 0x35428f83f50822 0x230409180318c9a)) (q (w 0x22a441e82410afe 0x14c00f88c31192 0xc447a401f8d3a 0x354426857f1a1a) (w 0x19ac78782ec814b 0x36d43a880690e1e 0x129c2d88127102a 0x5f40f2801102de)))) (q (q (q (w 0x2941e08759003a 0x48c34e80d50a6a 0x3434460401d80ca 0x15fc09180d50062) (w 0x32a470a801d107a 0x16200ec1030dfe 0x351437880011222 0x1bd420f85251772)) (q (w 0x19c426d86a88063 0x4c43d6846d013a 0x78c26b803d094e 0x1dcc3c680310aca) (w 0x49c0348f0f0012 0xa6c04b8063104e 0x38406a88430d3a 0x122c015400981b2))) (q (q (w 0x332c32689e703e2 0x32a470a800911ca 0xf0409181030dfe 0x7445f88ed115e) (w 0xa470a8103003e 0x760818e9a8013 0x71a00fcead0455 0x194c2668dcf1732)) (q (w 0x247c06c84e706ba 0xec400e801f024a 0x249c4118bd7007e 0x3854081800905aa) (w 0xbc03240098dfe 0x22a402d883c8057 0x14c01588c31192 0x1064008403180ea)))))) (q (q (q (q (q (w 0x74c0e481f30b56 0x2c01588c9107a 0xf603a852909e6 0xa941ff800b018d) (w 0x22bc13f83c11bde 0xf445f88ed1086 0x1d404d80310c1a 0xf618b82248063)) (q (w 0xf44604053908a 0x49400580531522 0x2c18b88e4807b 0x247c092803d044a) (w 0xfc1d8801d003e 0xb54493882317ae 0xa400480750062 0x13c37f81031c2a))) (q (q (w 0x268463340098046 0x12c2988dcf0b46 0xa34677877900e6 0x844ed81fd07a6) (w 0x2f146cf81031952 0xdcc37f899d13be 0xdcc5e281aa803b 0x2400e80d901c2)) (q (w 0x2fb4004401d9b3e 0x147c6088238803f 0x7c065857f1a1a 0x35400e800906e6) (w 0x3ec5ec402181be 0x9142bf88e30a6a 0x845f680cb02ca 0x35400e80090046)))) (q (q (q (w 0x2fb4110402181be 0x7400480230042 0x74c2bb81728043 0xc604d800b17b2) (w 0x100c2f5807d1049 0xf601b83730c9a 0x3bc20f86f51f1d 0xa8c01e82390bca)) (q (w 0x88401b88e10012 0xfe00e801f0046 0x5c0f9841901f5 0x13cc00581d30062) (w 0x10a00bc0370136 0x80c17c80438db2 0x15ac2b982630736 0x289c68383d90292))) (q (q (w 0x238401f81ff023a 0x238c58981f9002e 0x8840108373006e 0x4ec011801d003e) (w 0xf411c403f8012 0x5c47082a30482 0x238c1b988d703f2 0x1a84021403d806e)) (q (w 0xa341cd824305f2 0x4741ec83d30292 0x5c470803d03fe 0xdc47188d703f2) (w 0x88401f80cb06e6 0x2400e8021003e 0x159407740098046 0x14414788db11ba))))) (q (q (q (q (w 0x4ec678805d02ea 0x5e0048bed006e 0x1bd42f2862f035d 0x14446d88dd083e) (w 0x2a445a2807502ea 0x2fb445e80171082 0x6d200bc009006e 0x192c096401d8876)) (q (w 0x31545098565030e 0x942f9401f89ae 0x63c6c781290db2 0xcc6638d7a8043) (w 0x290428f84150dc2 0x1f3c01080d501c2 0x2bb401d86551086 0x63c119831d04b2))) (q (q (w 0x22bc00588e5041a 0x74473402199e2 0x1d40f3805111ca 0x1cd446c88af0042) (w 0x4a00eccf117da 0x159c2cc8bc300e2 0x270c6dc8b390ada 0x5c004801d0632)) (q (w 0x168436687c88027 0x4e0148012802f 0xdcc005831d0471 0x241228165004e) (w 0x210200ec5bd0026 0x9e2010c29f1486 0x238c0f2816d02de 0x7414e821d006e)))) (q (q (q (w 0x27b200ec0130012 0x165c3f18bc319ce 0x1ca432a85c30b8e 0x375415c831d04b2) (w 0x8e122800b0472 0x9674686d506b9 0x7411083190045 0x5aa00ec0130012)) (q (w 0x232441e80238eaa 0x92c4f6802b1042 0x9ac57680750206 0x8c4144029831e) (w 0x8e47a88f3108a 0x367c2bf80d51a19 0x27b4011800b1096 0x2401481031c2a))) (q (q (w 0x44a011c013003a 0xbf404381870c96 0x230402a88448053 0x5bc0f2402b91ea) (w 0x20f442688150067 0x15fc50b8d0c807b 0x38544f6802b007a 0x240ba8103053a)) (q (w 0x8e0118013003a 0x7400483730129 0x30c23481808057 0x10201fc18f0dfe) (w 0x1c5c01f88af06c2 0x37bc005822311ca 0x23b44138843117e 0x4c015814700ea)))))))) (q (q (q (q (q (q (q (w 0x40c4f68e150046 0x22009c009003a 0x3540a9402b8146 0x1c24f84730a12) (w 0x18044d682e70052 0x1bd420f862f0bca 0x5dc36c8b46800f 0x137a014c6ff05f2)) (q (w 0x19c436881bf0f96 0x1ea401fcb470162 0x237c0e5876b0fe2 0x36400f86ff004a) (w 0x5440c6802901aa 0x9434e800711ce 0x5a40ba88e5083e 0x210c08189ed104e))) (q (q (w 0x6ba003c1471c2a 0x18bc2f289ad0116 0xea00fc6f5083e 0x1dd43b587f1007e) (w 0x36417a893d0dfe 0x7c4738d9f01c2 0x209c0b4800706c2 0x27b442188bf11ca)) (q (w 0xac0818e15028e 0x1a7400e802302ea 0x2003c0090026 0x7a46938ae30842) (w 0x25a40b840098136 0x74c00881f5055a 0x1d5407181570012 0x26005809b1a2a)))) (q (q (q (w 0x107c317891101f1 0x4e00385e5071e 0x19c66d8a9f08b9 0x40c091812701aa) (w 0x10f403b8460803b 0x1c20f81610536 0x69414d8144803f 0x1c0af82af05c6)) (q (w 0xfbc06980f88047 0x96003841f0536 0xa627f856b025d 0xae005801f11c1) (w 0x19b403d864b03d5 0x338a01dc007034a 0x17a401d801f0536 0x7e003802b034a))) (q (q (w 0x87406a82ab0611 0x1bbc0038229167a 0xac00f829b133e 0x7e00381a5071e) (w 0xae14c80eb0611 0xee00382ab0189 0x23aa01fc147003d 0x199a020c03f0016)) (q (w 0x3c405a8d450b06 0x1002021c0070dde 0x37409380d70c8e 0x1c084856f123e) (w 0x125c01a845e8097 0x24c105866703d2 0x210c17488bf0556 0x267c47386ef0086))))) (q (q (q (q (w 0x107c14d807b1d7a 0x1c34e81a5061e 0x7e00f8041007e 0x9201ac03711c1) (w 0xe8408640258016 0x7a020cb11007f 0xa1c5eb401f804a 0xc2405482d304ee)) (q (w 0x2cf403380d50606 0x1c155870116e6 0xae003802a8087 0x374a027c13f0491) (w 0x140457089ab0412 0x14608487d90ed6 0x24cc01b80f11085 0xdc4734053800e))) (q (q (w 0x16604c891b033e 0x1e9418d87d70209 0x185c3298da50db2 0xeb41d981eb0c36) (w 0x23740e08d090cda 0x16604c80590e02 0x58406a85650885 0x107c0b2893314a6)) (q (w 0x2fc6c2405b800e 0x48c15c82711eaa 0x99411e87010202 0xcc11040638382) (w 0x16c471882500c6 0x8740ff81c110a6 0x4a02cc09900b2 0x31bc02c80990d3a)))) (q (q (q (w 0x15cc4e54059803e 0x29fc02c40638ca2 0x1a60e081b080cb 0x3722039cc6f0131) (w 0x164c09182651eaa 0x7c03dc0070212 0x21e03980590096 0x574045c0070595)) (q (w 0x19145858ae1062a 0x25608480938382 0x230c423805511cd 0x254009805591f6) (w 0x15cc67b40978d3a 0x32a45a489a11cf2 0xc6c33882db085a 0x70423a82cd15c2))) (q (q (w 0x20aa04cc1090e02 0x23ec46188e70066 0x194c1c0804e8067 0x9d40c381a9052a) (w 0x2d2402880331d7a 0x1c044f68b3d04ca 0x21c04b80990212 0x1cc032805918de)) (q (w 0x13f44da401f803e 0x1c3ac8110809f 0x1c07881bc80b3 0x7e45ef8a5280cb) (w 0x51c00f88af115a 0x94039c01f115e 0x1cc00f807e804b 0x25e0328072810f)))))) (q (q (q (q (q (w 0x4c4598dc7116d 0x27b440f40138016 0x22a40f2810302de 0x22dc00988b905b2) (w 0x7c04b883b0016 0x4e043802500e6 0xac00081d50045 0xb8c297838f034a)) (q (w 0x4a2011c007055e 0x1c1578a430232 0x1ce49988e0804b 0x2adc0e6823d1f25) (w 0x236446e88bd1a12 0x2140ee80651266 0x2362043c00701e2 0x8740328933002a))) (q (q (w 0x8c0058073010e 0x4c00380f1010a 0x14e0298840802b 0x77401b819f11b9) (w 0x6da039c007006a 0x212c4708035013e 0x8f45f04087800e 0x211c02982d1156e)) (q (w 0xb640e683d70196 0x1c0ee8087053e 0x20f422680ce80a7 0x3192043c0071082) (w 0x46c0dc851706c2 0x238c12d85191552 0x16c064814d045a 0x77415481ff043a)))) (q (q (q (w 0x2be42c3857105c6 0x8c0298087000e 0xdc0db405b8016 0x14bc0004087800e) (w 0x238c0a681fb0a32 0x21c46c88bd00e6 0x16c00382e3083e 0x54011800b00a6)) (q (w 0x14e0a380158026 0x2c0cd806511d5 0x7c009802300a6 0x22fa029c007002a) (w 0x14c032805b828e 0x1c00a8013010a 0x367c5e282bc80a7 0x1ce521828500cb))) (q (q (w 0x2c61188df1096 0x8e00380230336 0xf844268aef1419 0x14bc000851905e6) (w 0x3240a681fb01a6 0x210c41e841f07de 0x1c17181dd108e 0x2a9c014852a812f)) (q (w 0x25c031c0630e22 0x2c03a8017028e 0x7c00980530046 0x5c0314097802a) (w 0x130c44c8c64802f 0x14245e583610aca 0x46c7bb852d0372 0x5341c885191552))))) (q (q (q (q (w 0x239c45f88ed0192 0x18e00382e303ba 0x34c20f86ff0039 0x25c294806307de) (w 0x8c0058075028e 0x5400f801300a6 0x1c2bf82268017 0x5603781288027)) (q (w 0xc2200ec0070609 0x1c183401f800e 0x14e003814c8047 0x3c2031c0070605) (w 0x1c075406f800e 0x26600380f2812f 0xe2a04ec007032d 0x1c17140a3800e))) (q (q (w 0x2c600382e4814b 0xe42054c0070151 0x1c1de40b3800e 0x2fe00383dc816b) (w 0xf92061c00706ad 0x1c1c240c5800e 0x2b600380ac818f 0x10da064c00702cd)) (q (w 0x1c25e40cd800e 0x36600384c6819f 0x58a06fc0071741 0x1c5d140e1800e) (w 0x3ae00382de81d3 0x145a077c0070a21 0x1c28c40f1800e 0x3d6003835a81e7)))) (q (q (q (w 0x21203cc00700f1 0x1c0bc4085800e 0x3ee003838c81f3 0xaaa050c0070141) (w 0x1c0d140ff800e 0x44600382ae820b 0x242089c0070339 0x1c0534091800e)) (q (w 0x4660038198814f 0x45a044c0070111 0x1c01c4117800e 0x3b600380ec8073) (w 0x9a208dc0070335 0x1c1614125800e 0xd9c1bb821e800f 0x4a61338aa512a2))) (q (q (w 0x101a096c0fb0045 0x3ec0b6810b04c2 0x246c454410b8eb2 0x2030c061008a) (w 0x32605180f10192 0x4be04b80990001 0x28c04c8105003d 0x25c08a80f48263)) (q (w 0x44408b81310002 0x236204bc0a3014a 0x1160308045010e 0x22fc45e80c7012d) (w 0x1160058061008a 0x18a030c0ff042d 0xe406440f5820a 0x41607f80a5022e))))))) (q (q (q (q (q (q (w 0x266000809901e9 0x246c41d8bdf0199 0x33602282a9020a 0x3d6051806f0259) (w 0x2dcc475806700c1 0x6e407a8843017a 0x3fc060876705a6 0x262030c00b11ca)) (q (w 0x184457409981e2 0x18602280cd020a 0x239a066c00b018e 0x242c6dd858716b6) (w 0x18603080cd076a 0x3340308087115d 0x19ac737821880c3 0x1dc15182c703b2))) (q (q (w 0x1260308048810f 0x21442087350691 0x11446c8049115a 0x12653f804580c2) (w 0x6ca030c1470089 0x18476440b5816a 0x8242194045808a 0x237c07e85011356)) (q (w 0x560458014819b 0x4241328f5500a1 0x12403c88ae80a3 0x112045c04500c2) (w 0x210c037804901b2 0x239404580a3017a 0xdc022c00b00c2 0x18600588db0093)))) (q (q (q (w 0x29fc030408b948a 0x18401788b080c3 0x2c022808b1182 0x22e117895e80c3) (w 0x2d4425b859f0252 0xea44d38951154a 0x1c4437d88f101ca 0x22c0a140d980c2)) (q (w 0x9b436c82db1512 0x1d9c06085a70b3e 0x1bec03083011216 0x174022408b8e22) (w 0x6202ec08b01b2 0x1c142d28ca9171a 0x8bc0998a8900ba 0x17403087110bc2))) (q (q (w 0x2e3411a83948033 0x1c142d28ca7069a 0x1b5c544408b80ba 0x17400c8d5f0116) (w 0x543b5401980c2 0x1ea459787dd019a 0x6ca00ac8df0f5e 0x564076808904aa)) (q (w 0x176005806f0146 0x18600580b5003d 0x20ea011c06f0045 0x11445880bd01c2) (w 0x2262df800b0032 0x2d5404483cf012d 0x31bc45640898032 0x28c011408b8112))))) (q (q (q (q (w 0xf3c103836108aa 0x19340458111014a 0x2c04488db0032 0xb1a011c01916aa) (w 0x22607f80990546 0x22e02e86f10025 0x2374420816d0112 0xd84335866d017a)) (q (w 0x272c10381eb0aca 0x193401188bd008a 0x2c00c804911b6 0x22c2024ca450047) (w 0x25e005802314fe 0x15d406f82530171 0x366c02285bd017a 0x1c1432687111c96))) (q (q (w 0xd1405ac0190046 0x81c02481091da6 0x8c38280190c9a 0x22a404488b28173) (w 0x7ac335866d0172 0x25c326820706c2 0x25a044c0490032 0x2d3c02e40b98172)) (q (w 0x28c41d806f02da 0x159405c88a9017a 0x25c5cf8b1b06c2 0x12400c80450112) (w 0x21400b88448113 0x11400c85bd1182 0x2c04480490046 0x32a45c680b4802f)))) (q (q (q (w 0x6400b8b9f0b4a 0x5e01180490e0a 0x3ec2bf816d0115 0x8e01c80988033) (w 0xe60058c6f1161 0x11600b88a30ee1 0x12600b8c6f03f1 0x42044cc6f1171)) (q (w 0x22dc29a810701ce 0x15fc03788b90146 0x28fc5ce408b802e 0x1784037857f0116) (w 0x22e020810f115e 0xf54128808d00c9 0x22c41d8af11486 0x1bfc01c85e10082))) (q (q (w 0x30c51740398092 0xf1c0e740418002 0x102045c111014a 0x7540124041825e) (w 0x354037812f109a 0x4440528003003e 0x23600b80258146 0x2fa020c0a30081)) (q (w 0xcac19380f7142e 0x106056804103aa 0x28c098808d0116 0x29430685e7079e) (w 0xe600580390222 0x29405181310081 0x222020c08b0222 0x12c41644089802e)))))) (q (q (q (q (q (w 0x15fc083853503d2 0x22e051806f0926 0xc6c36d84871255 0x3d5406b8647140e) (w 0xfc09181271886 0x51c457403f8212 0x232004c009011b 0xa8c00488b70116)) (q (w 0x86c03e85ea8013 0x22bc1cb800f139e 0x20ec578809f07a6 0x22c445982a30012) (w 0x2de401c83cf007e 0x2c0448049000a 0xfe57a8a1e8013 0x5c2f3804111f5))) (q (q (w 0x9400440498016 0x15c0974025802e 0x44c00e801f023e 0xc9c0128d350146) (w 0xf3c02481d70656 0x2408880a50072 0x402b811e8013 0x294051802b003a)) (q (w 0x28c021401d8222 0x2446488b90006 0x5ec5f84025802e 0xe632689e71996) (w 0x75413b83bf0035 0x31401580010152 0x3fc00180a30262 0x9405280091192)))) (q (q (q (w 0x4640c24003802e 0x29c04c809100ee 0x9fc3ab80ff0136 0x140a380268037) (w 0x9600b80090006 0x1400481471179 0x60c549402b8006 0x61c0678b3d04e2)) (q (w 0x2fd407f803b00de 0x2c00b82390c9a 0x2cac269817a8087 0x15bc2b881910776) (w 0x19345fa80430196 0xac012823903f2 0x33a012c00b002e 0x1bc3788187040a))) (q (q (w 0x3fc05180f50076 0x960a380248057 0x4407581e90e8d 0x7d42d885ab0b96) (w 0x22fc3aa80310136 0x9403a801b0012 0x230a00dc0090006 0x147c151841117fe)) (q (w 0x1a74037857f0116 0xc600580091182 0x2caa01dc1a90141 0xe040a08793013a) (w 0x35c32383f50eca 0x247c0938f5501aa 0x2446081090c9a 0x61c03140438016))))) (q (q (q (q (w 0x19341fa8bf106c2 0x33c0a083f48093 0x10c41e405781aa 0x22a4460864d0062) (w 0x9400488bf117a 0x2c00180050036 0x42c01588e48063 0xae00580ff0006)) (q (w 0x33c748814104ad 0x48c32380d501ae 0x2394084869d024e 0x210c00b800b0442) (w 0xc401580ff115e 0x1a92021c0250036 0x15cc3c48c530cde 0x394c016803b0ad6))) (q (q (w 0x19342f08bff17e2 0x10fc0268086805b 0x3e4075800103d2 0x172c01f40018546) (w 0xb446e80010aca 0x7e4065819503ca 0x1d6407f80050472 0x1242016c00b002e)) (q (w 0x19442b9808309b6 0x15dc2b08d16807f 0x11b4253815b001a 0x1dd43e98417007e) (w 0x35406b80290a6a 0x49c091806d0c8e 0x22c442288290212 0x14e201fc00b0146)))) (q (q (q (w 0x1e2427e85a31732 0x10442b2857301de 0x18e3898a1e809b 0x14d40248189108d) (w 0x434091839701aa 0x12608487590d3a 0x42402480570245 0x3fc02c802d007e)) (q (w 0xec5d886aa8093 0x279c01c804d09b6 0xeea014c0290c9a 0x42b285cf1c92) (w 0x1b401488b30546 0x40c02b812100ce 0x12441d881f03ca 0x10c02c802d007e))) (q (q (w 0x9401880ff0056 0xc0028b790036 0x4c02780aa8003 0x961b6895c8037) (w 0x72014c56b00c5 0xc9c1958c0f0226 0x294098800903ae 0x3cc01140098222)) (q (w 0x44400485e70082 0x600580030002 0x854001c6f100c1 0x2a440378013168a) (w 0x1ea2004c0010146 0xf2c62180511846 0x4063870d0212 0x51c063401d8016))))))))) (q (q (q (q (q (q (w 0x2011c00b0002 0x204124402b9e56 0x195c0c58381015e 0x19c13a816f0176) (w 0x2d240288831179e 0xac46489ed16e6 0x13cc47a8009109a 0x22e408480471202)) (q (w 0x5c000803711c6 0x5c01188ed0016 0x27b400d88308057 0x238c37f84f30206) (w 0xb60008017006e 0x341c521826300c9 0x308c46f802d109a 0x238c480802f1192))) (q (q (w 0xac0008017006e 0xae00b802311da 0x97c123809300a9 0x1446c81090276) (w 0xb600b8001115e 0x4246c384290245 0x37bc03440318002 0xc412388bf11ce)) (q (w 0x2364084802d1086 0xac0028023115e 0x7445b40058002 0x1600288eb00ea) (w 0xa0200ecc490089 0x1f4c000801d03da 0x31243d287af100a 0x541428bac805b)))) (q (q (q (w 0x308c4ef8bc5005a 0x4ec00ac0010dfe 0x22fc472830f005b 0x8c110800500f2) (w 0x210a018c00b002e 0x308c46f803100e6 0x1e40118221117e 0x160008017000a)) (q (w 0xdc03f8b111081 0xf2c0288c5e8047 0x1cc000883b021a 0xdc5bc88df1846) (w 0x1400080090046 0x4fc39940238402 0x62c1c080af0492 0x446082750cae))) (q (q (w 0x3e0413a40318016 0x5bc01988290382 0x7d42de803101c6 0x5c00580010eaa) (w 0x207c0b788a88063 0xf406b88e90062 0x48c0938f5500e2 0x1d540fa8009032a)) (q (w 0x5c000803716f2 0xac0118075004e 0x2600b8005006e 0x4c29a80e70019) (w 0x3cd2006c06f0afe 0x70c0f7832f10e6 0x2374402801d0372 0xa444d2800f0f4a))))) (q (q (q (q (w 0xf641cb83a50736 0x446d80a51a0e 0xf1406d401d8016 0x7408e800f02ae) (w 0xf3c22a884102e2 0x2c00a8844801f 0x461188df00e6 0xc3c01b800f002b)) (q (w 0x24006875503ea 0x52007c02b000a 0x3c4798035005a 0x2c0028009061e) (w 0x28c05b8386801f 0x1594160812a802b 0x16c434480e701a2 0x5c46cf80d5002a))) (q (q (w 0x13cc006802f03ea 0x3c03a80270eaa 0x1401580370012 0x4bc0304005802e) (w 0x14c05980f314b2 0x22bc09281f88013 0x3600b80010452 0x400580c70441)) (q (w 0xc3c08d400f802e 0x140068001001e 0xa7c5bb807e801b 0x46a00ac001000a) (w 0x4002801518de 0x46c4714015801a 0x760008017006e 0x10442228bff11b9)))) (q (q (q (w 0x147c16486ed0022 0x15fc0098107132e 0xdc46d80a300de 0x236c32680210016) (w 0x4187801d006e 0x46c00040118016 0xc3c002800d0022 0x2c11c400d802a)) (q (w 0x51c4764011802e 0x16a00ac017001e 0x239200ec00f001a 0x86005800f028e) (w 0x2011c07b0001 0x1dfc5de40279dc6 0xae3268e570d56 0x2c4003818500bd))) (q (q (w 0x56402e808f0dd6 0xa24074856502aa 0x5a4654802b052a 0x3ec4738027104e) (w 0x8c421809500de 0x3c2948b79001a 0x5400e80210c9a 0x2003c001000a)) (q (w 0x30a4015401593da 0x1934012802900a2 0x760008109002a 0x1401080070096) (w 0x234007852916f2 0x2144224007801e 0x7a010c00b1182 0x7e09780c9056e)))))) (q (q (q (q (w 0x14c042884d01e6 0x8e00b80a50146 0x22fc0798053003d 0x140a388ed11ca) (w 0x1c05280a3001a 0x1e00b800b001e 0x8fc0c580d70375 0xa8458b8f4910a6)) (q (w 0x794080816f104a 0x16f4002816511c6 0x87400c80cb0022 0x5c0008007001a) (w 0x6432680cb004a 0x1410e801103f2 0x5c0008007001a 0x7940b7803e801f))) (q (q (w 0x1446088f50032 0x40078007001a 0x4a008c0170016 0x20f40378b450006) (w 0xe00080a3042a 0x6441d80270079 0x3c003800d0006 0x22a2001c001002e)) (q (w 0x1c2de800d003a 0x4400786ff000a 0x7445c40138006 0x1bfc00180070b7a) (w 0x5c0028011001e 0x5400e881e8033 0x16f40f2816f0206 0xc00980190dfe)))) (q (q (q (w 0x3c00280070022 0x87400488e28007 0xc05280a3001a 0x400385bd02ca) (w 0x6c4104009802e 0x41c069810313da 0x3e00080a300de 0x37406b806b1cf9)) (q (w 0x367c4f689df0056 0x193401281030052 0x3c41e80018002 0x1c2de80051182) (w 0x2c00486ff001a 0x140118020801f 0x54414400d801a 0x14c47a80590206))) (w 0x3400080170016 0x16f4004800f000a 0x70006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h36 h42 h44 h52 h53 h60 h62 h64 h76 h100 h106 h108 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1021,Z1655,Z2588⟩,⟨⟨Z247,Z4018,Z247,Z247⟩,Z1180,(R u101 (R Z1904 u69 69) 101),(R Z2832 u53 53)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4164,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1328,(R u57 Z2080 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u62 Z1520 62),Z2370,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u106 (R u100 Z1753 100) 106),Z2639⟩,⟨⟨Z345,Z4043,Z345,Z345⟩,Z1201,(R u101 Z1940 101),Z2863⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1375,(R (R u106 Z2166 106) u108 108),(R Z3155 u126 126)⟩,⟨Z922,(R u15 Z1559 15),Z2399,Z3505⟩⟩,⟨⟨⟨Z87,Z3951,Z87,Z87⟩,(R u21 Z1080 21),Z1808,(R Z2695 u124 124)⟩,⟨⟨(R u1 Z411 1),Z4071,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,(R u101 Z1987 101),Z2907⟩,⟨Z690,Z1447,(R (R Z2220 u108 108) u123 123),(R (R Z3235 u64 64) u191 191)⟩,⟨Z945,Z1586,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R (R u100 Z1868 100) u108 108),Z2795⟩,⟨⟨(R u12 Z473 12),Z4129,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1256,(R Z2034 u36 36),(R u121 Z2932 121)⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1500,(R u101 Z2320 101),(R (R Z3313 u124 124) u126 126)⟩,⟨Z983,Z1637,(R u57 Z2490 57),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3823,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1027,(R u101 (R u65 Z1692 65) 101),Z2592⟩,⟨⟨(R Z272 u5 5),Z4025,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1189,(R u37 Z1908 37),Z2840⟩,⟨(R u12 Z522 12),Z1338,(R u121 (R u106 Z2100 106) 121),(R u57 Z3013 57)⟩,⟨Z894,Z1532,Z2383,Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1062 85),(R u106 Z1758 106),(R Z2645 u123 123)⟩,⟨⟨Z359,Z4050,Z359,Z359⟩,Z1206,(R u37 Z1959 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R Z1390 u123 123),Z2170,(R u62 Z3178 62)⟩,⟨Z926,(R u15 Z1563 15),Z2409,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3956,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1102 u150 150),Z1817,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1228,(R u101 Z1998 101),Z2911⟩,⟨Z701,(R u21 Z1456 21),(R u37 Z2278 37),Z3257⟩,⟨Z957,(R Z1600 u79 79),Z2463,Z3610⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4000,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1140 21),(R u37 Z1875 37),(R Z2804 u126 126)⟩,⟨⟨(R u106 Z492 106),Z4136,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1274 121),Z2046,(R u121 Z2940 121)⟩,⟨Z817,Z1506,Z2333,Z3319⟩,⟨Z989,Z1641,Z2541,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,Z1712,Z2610⟩,⟨⟨Z288,Z4030,Z288,Z288⟩,Z1193,(R Z1931 u166 166),Z2850⟩,⟨(R u15 Z531 15),Z1352,(R u106 Z2148 106),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z899,Z1543,Z2388,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3917,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R (R Z1787 u33 33) u36 36),Z2677⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4057,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1216,(R u37 Z1969 37),Z2890⟩,⟨(R Z643 u5 5),Z1421,(R (R Z2192 u44 44) u171 171),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z931,(R u15 Z1570 15),Z2416,Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u100 Z1850 100),(R u62 Z2767 62)⟩,⟨⟨(R u65 Z447 65),Z4090,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1232,Z2011,(R u57 Z2923 57)⟩,⟨Z718,(R u85 Z1478 85),(R u37 Z2291 37),(R Z3262 u123 123)⟩,⟨Z968,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2477,Z3639⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4004,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1156 85),(R u101 Z1890 101),Z2813⟩,⟨⟨(R u106 Z504 106),Z4143,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1288,Z2052,(R u121 Z2944 121)⟩,⟨(R (R Z824 u76 76) u79 79),Z1512,(R u62 Z2345 62),Z3324⟩,⟨Z1001,Z1646,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,(R u106 (R u100 Z1749 100) 106),(R (R Z2618 u52 52) u179 179)⟩,⟨⟨Z300,Z4037,Z300,Z300⟩,Z1197,(R u101 Z1936 101),Z2856⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1364 u28 28) u155 155),(R u106 Z2161 106),(R u57 Z3118 57)⟩,⟨Z906,Z1554,(R u15 Z2392 15),Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u100 Z1798 100),(R u100 Z2685 100)⟩,⟨⟨Z404,Z4064,Z404,Z404⟩,Z1220,(R u37 Z1974 37),Z2903⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1443 u76 76) u124 124),(R Z2196 u171 171),Z3231⟩,⟨Z936,Z1575,(R Z2432 u79 79),Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u100 Z1857 100),(R u62 Z2773 62)⟩,⟨⟨(R u12 Z462 12),Z4124,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u57 Z1245 57),Z2026,(R u57 Z2927 57)⟩,⟨Z723,(R u85 Z1488 85),(R u101 Z2310 101),Z3300⟩,⟨Z972,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2485,Z3645⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4010,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1167 85),(R u101 Z1895 101),Z2823⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4150,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2057,(R u121 (R u106 Z2982 106) 121)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u62 Z1516 62),Z2359,Z3351⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1651,Z2571,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1022,Z1656,Z2589⟩,⟨⟨Z262,Z4019,Z262,Z262⟩,Z1182,Z1905,Z2837⟩,⟨(R u15 (R u12 Z519 12) 15),Z1335,(R (R Z2086 u33 33) u42 42),(R u57 Z3010 57)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1521,(R u106 Z2373 106),Z3382⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u100 Z1754 100),(R Z2641 u123 123)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4045,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1202,(R u101 Z1941 101),Z2875⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1379,(R (R u106 Z2167 106) u108 108),(R u62 Z3166 62)⟩,⟨Z923,Z1560,(R u15 Z2400 15),Z3506⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R u21 Z1081 21),Z1809,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z414 1),Z4072,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,(R u101 Z1988 101),Z2908⟩,⟨(R (R Z693 u16 16) u142 142),(R u21 Z1449 21),(R (R Z2221 u108 108) u123 123),(R (R Z3236 u64 64) u191 191)⟩,⟨Z946,Z1588,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3599⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3997,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R (R u100 Z1869 100) u108 108),Z2798⟩,⟨⟨Z476,Z4132,Z476,Z476⟩,(R u121 Z1265 121),(R u100 Z2042 100),(R u121 Z2933 121)⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1501,Z2325,(R (R Z3316 u124 124) u126 126)⟩,⟨Z984,Z1638,(R (R Z2511 u33 33) u53 53),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1028,(R u101 (R u65 Z1698 65) 101),Z2593⟩,⟨⟨Z284,Z4026,Z284,Z284⟩,Z1190,(R u37 Z1910 37),Z2841⟩,⟨(R u15 Z525 15),Z1339,(R u121 Z2102 121),(R u57 Z3014 57)⟩,⟨Z896,Z1537,Z2385,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),Z1765,(R Z2646 u123 123)⟩,⟨⟨Z360,Z4052,Z360,Z360⟩,Z1213,(R u37 Z1960 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z618,(R Z1391 u123 123),Z2181,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z927,(R u15 Z1565 15),Z2411,Z3522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3957,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u100 Z1845 100),Z2753⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1229,(R u101 Z1999 101),(R u57 Z2919 57)⟩,⟨Z702,(R u21 Z1458 21),(R u37 Z2281 37),(R Z3258 u123 123)⟩,⟨Z959,(R Z1603 u79 79),Z2465,Z3613⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4001,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1141 21),(R u37 Z1879 37),Z2806⟩,⟨⟨(R u106 Z495 106),Z4137,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1277 121),(R u100 Z2048 100),(R u121 Z2941 121)⟩,⟨Z818,(R u62 Z1507 62),(R u62 Z2339 62),Z3321⟩,⟨Z990,Z1642,Z2548,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1731,Z2613⟩,⟨⟨Z292,Z4033,Z292,Z292⟩,Z1194,(R u101 Z1932 101),Z2852⟩,⟨Z532,Z1358,(R u106 Z2150 106),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z901,(R Z1550 u126 126),(R u15 Z2389 15),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3941,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),(R (R Z1788 u33 33) u36 36),(R u100 Z2679 100)⟩,⟨⟨Z400,Z4058,Z400,Z400⟩,Z1217,(R u37 Z1970 37),Z2895⟩,⟨Z651,Z1422,(R (R Z2193 u44 44) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z932,Z1571,Z2420,Z3546⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u100 Z1851 100),(R u62 Z2768 62)⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,Z1235,Z2019,(R u57 Z2924 57)⟩,⟨Z719,(R u85 Z1481 85),(R Z2299 u173 173),(R Z3263 u123 123)⟩,⟨Z969,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2482 u108 108),Z3641⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4006,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1157 85),(R u101 Z1891 101),Z2814⟩,⟨⟨(R u106 Z505 106),Z4144,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1294,(R u100 Z2054 100),(R (R u121 Z2945 121) u123 123)⟩,⟨(R (R Z825 u76 76) u79 79),(R u62 Z1513 62),(R u62 Z2349 62),Z3325⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1647,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u100 Z1750 100),(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R u15 Z309 15),Z4040,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1198,(R u101 Z1937 101),Z2858⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1365 u28 28) u155 155),(R u106 Z2163 106),(R u121 Z3143 121)⟩,⟨Z908,(R u15 Z1556 15),Z2394,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3945,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u100 Z1799 100),Z2686⟩,⟨⟨Z405,Z4066,Z405,Z405⟩,Z1221,(R Z1983 u167 167),Z2904⟩,⟨Z671,(R (R Z1444 u76 76) u124 124),Z2214,(R (R Z3232 u64 64) u191 191)⟩,⟨Z941,Z1580,(R Z2434 u79 79),Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R (R u100 Z1865 100) u108 108),(R Z2776 u53 53)⟩,⟨⟨Z465,Z4125,Z465,Z465⟩,(R u57 Z1248 57),Z2027,(R u57 Z2928 57)⟩,⟨(R u15 Z740 15),(R u85 Z1490 85),(R u101 Z2311 101),Z3310⟩,⟨Z979,Z1634,(R Z2486 u108 108),Z3649⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4015,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1168 85),(R u101 Z1896 101),Z2824⟩,⟨⟨(R u12 Z515 12),Z4153,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2061,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1517,(R u106 Z2362 106),Z3353⟩,⟨Z1016,Z1652,Z2574,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1024,Z1657,Z2590⟩,⟨⟨Z265,Z4021,Z265,Z265⟩,Z1187,(R u37 Z1906 37),Z2838⟩,⟨(R u12 Z520 12),Z1336,(R u121 (R u106 Z2093 106) 121),(R u57 Z3011 57)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1527,(R Z2379 u126 126),Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u106 Z1755 106),(R Z2642 u123 123)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4046,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1204,Z1957,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1384,(R u106 Z2168 106),(R u62 Z3167 62)⟩,⟨Z924,(R u15 Z1561 15),(R u15 Z2401 15),Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3953,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1083 21),Z1810,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z415 1),Z4074,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1226,(R u101 Z1995 101),Z2909⟩,⟨(R (R Z695 u16 16) u142 142),(R u21 Z1452 21),(R Z2222 u123 123),Z3240⟩,⟨Z954,Z1592,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3604⟩⟩,⟨⟨⟨Z139,Z3998,Z139,Z139⟩,(R u21 Z1132 21),(R (R u100 Z1870 100) u108 108),(R Z2801 u126 126)⟩,⟨⟨(R Z484 u42 42),Z4133,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1268 121),(R u100 Z2043 100),(R u121 Z2934 121)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1503,Z2329,Z3317⟩,⟨Z985,Z1639,(R u121 Z2516 121),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,(R u101 (R u65 Z1703 65) 101),Z2594⟩,⟨⟨Z286,Z4027,Z286,Z286⟩,Z1191,(R u37 Z1911 37),Z2842⟩,⟨Z528,Z1340,(R u121 Z2106 121),(R u57 Z3015 57)⟩,⟨Z897,Z1538,(R u15 Z2386 15),Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),Z1782,Z2674⟩,⟨⟨Z372,Z4055,Z372,Z372⟩,Z1214,(R u37 Z1961 37),Z2886⟩,⟨(R u15 Z621 15),(R Z1392 u123 123),Z2188,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z929,Z1566,Z2413,Z3524⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3960,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1104 85),(R u100 Z1847 100),(R u62 Z2764 62)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1230,(R u101 Z2000 101),(R u57 Z2921 57)⟩,⟨Z712,(R u21 Z1462 21),(R u37 Z2284 37),(R Z3259 u123 123)⟩,⟨Z962,(R Z1605 u79 79),Z2470,Z3632⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4002,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1142 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2811⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,(R u121 Z1280 121),(R u100 Z2049 100),(R u121 Z2942 121)⟩,⟨Z819,(R u62 Z1510 62),(R u62 Z2343 62),Z3322⟩,⟨Z992,Z1643,Z2560,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R Z2615 u52 52) u179 179)⟩,⟨⟨Z293,Z4034,Z293,Z293⟩,Z1195,(R u101 Z1933 101),Z2853⟩,⟨Z554,(R (R Z1362 u28 28) u155 155),(R u106 Z2152 106),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z903,(R Z1551 u126 126),Z2390,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3942,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),(R u100 Z1796 100),Z2680⟩,⟨⟨Z401,Z4060,Z401,Z401⟩,Z1218,(R u37 Z1971 37),Z2899⟩,⟨(R (R Z665 u69 69) u79 79),Z1425,(R (R Z2194 u44 44) u171 171),Z3211⟩,⟨Z933,(R u15 Z1572 15),Z2425,Z3547⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u100 Z1854 100),(R u62 Z2770 62)⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,(R u57 Z1239 57),Z2020,(R u57 Z2925 57)⟩,⟨Z720,(R u85 Z1482 85),(R u101 Z2304 101),Z3298⟩,⟨Z970,(R (R (R Z1630 u16 16) u64 64) u160 160),(R Z2483 u108 108),Z3642⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4008,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1159 85),(R u101 Z1892 101),Z2815⟩,⟨⟨(R Z506 u76 76),Z4147,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1305,(R u100 Z2055 100),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z830,Z1514,(R Z2351 u42 42),Z3327⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1649,(R (R Z2566 u58 58) u178 178),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1046 21),(R u100 Z1751 100),Z2630⟩,⟨⟨(R Z323 u5 5),Z4041,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,(R u101 Z1938 101),Z2859⟩,⟨(R u12 Z567 12),(R (R Z1366 u28 28) u155 155),(R (R u106 Z2164 106) u108 108),(R u121 Z3144 121)⟩,⟨Z920,Z1557,(R u15 Z2395 15),Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3946,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u100 Z1800 100),(R u100 Z2689 100)⟩,⟨⟨Z406,Z4069,Z406,Z406⟩,Z1222,(R u101 Z1985 101),Z2905⟩,⟨Z677,(R (R Z1445 u76 76) u124 124),(R (R Z2217 u108 108) u123 123),(R (R Z3233 u64 64) u191 191)⟩,⟨Z943,Z1583,Z2435,Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1128,(R (R u100 Z1866 100) u108 108),Z2791⟩,⟨⟨(R u12 Z470 12),Z4126,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u57 Z1251 57),Z2031,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u15 Z743 15),(R u85 Z1493 85),(R u101 Z2316 101),(R (R Z3311 u124 124) u126 126)⟩,⟨Z980,Z1635,(R Z2487 u108 108),Z3651⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4016,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1170 85),(R u101 Z1898 101),(R Z2829 u53 53)⟩,⟨⟨(R u12 Z516 12),Z4155,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2064,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u62 Z1518 62),(R u106 Z2366 106),Z3357⟩,⟨Z1018,Z1653,Z2583,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3821,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1026,Z1658,Z2591⟩,⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1188,(R u37 Z1907 37),Z2839⟩,⟨(R u12 Z521 12),Z1337,(R u121 (R u106 Z2096 106) 121),(R u57 Z3012 57)⟩,⟨Z883,Z1529,Z2382,Z3386⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3909,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1061 85),(R u106 Z1756 106),(R Z2644 u123 123)⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,Z1205,Z1958,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R Z1389 u123 123),(R (R u106 Z2169 106) u108 108),(R u62 Z3168 62)⟩,⟨Z925,Z1562,(R u15 Z2402 15),Z3519⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3954,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),Z1811,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,(R u101 Z1996 101),Z2910⟩,⟨Z698,(R u21 Z1455 21),Z2276,Z3252⟩,⟨Z956,Z1597,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3609⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,(R u21 Z1133 21),(R u37 Z1873 37),(R Z2803 u126 126)⟩,⟨⟨Z491,Z4134,Z491,Z491⟩,(R u121 Z1271 121),Z2045,(R u121 Z2939 121)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u62 Z1504 62),(R u62 Z2332 62),Z3318⟩,⟨Z988,Z1640,Z2537,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1033,(R u101 (R u65 Z1704 65) 101),Z2607⟩,⟨⟨Z287,Z4029,Z287,Z287⟩,Z1192,(R u37 Z1913 37),Z2849⟩,⟨(R u15 Z530 15),Z1341,(R u121 Z2109 121),Z3105⟩,⟨Z898,Z1540,Z2387,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),Z1785,(R u100 Z2676 100)⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4056,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1215,(R u37 Z1962 37),Z2888⟩,⟨(R u15 Z622 15),(R Z1393 u123 123),(R (R Z2191 u44 44) u171 171),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z930,(R u15 Z1569 15),Z2414,Z3525⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3981,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1105 85),(R u100 Z1848 100),Z2765⟩,⟨⟨(R u65 Z446 65),Z4088,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1231,Z2009,(R u57 Z2922 57)⟩,⟨Z713,(R u85 Z1475 85),(R u37 Z2290 37),(R Z3260 u123 123)⟩,⟨Z967,Z1606,Z2476,Z3635⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4003,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1144 21),(R u101 Z1889 101),Z2812⟩,⟨⟨(R u106 Z503 106),Z4141,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1282,Z2051,(R u121 Z2943 121)⟩,⟨Z823,Z1511,Z2344,Z3323⟩,⟨Z995,Z1645,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1196,(R u101 Z1934 101),Z2855⟩,⟨Z558,(R (R Z1363 u28 28) u155 155),(R u106 Z2160 106),(R u57 Z3117 57)⟩,⟨Z904,Z1553,(R u15 Z2391 15),Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1797 100),(R u100 Z2683 100)⟩,⟨⟨Z402,Z4061,Z402,Z402⟩,Z1219,(R u37 Z1972 37),Z2901⟩,⟨(R (R Z668 u69 69) u79 79),Z1431,(R (R Z2195 u44 44) u171 171),Z3227⟩,⟨Z934,(R u15 Z1573 15),(R Z2430 u79 79),Z3548⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u100 Z1856 100),(R u62 Z2771 62)⟩,⟨⟨(R u12 Z460 12),Z4102,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u57 Z1242 57),Z2025,(R u57 Z2926 57)⟩,⟨Z722,(R u85 Z1487 85),(R u101 Z2307 101),Z3299⟩,⟨Z971,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R Z2484 u108 108),Z3644⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4009,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1166 85),(R u101 Z1894 101),Z2816⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2056 100),(R u121 Z2981 121)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u62 Z1515 62),(R u106 Z2356 106),Z3328⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1650,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3902,Z35,Z35⟩,(R u21 Z1049 21),(R u106 (R u100 Z1752 100) 106),Z2632⟩,⟨⟨Z336,Z4042,Z336,Z336⟩,Z1200,(R u101 Z1939 101),Z2862⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1373,(R (R u106 Z2165 106) u108 108),(R u121 Z3150 121)⟩,⟨Z921,Z1558,(R u15 Z2398 15),Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1079 21),(R u100 Z1801 100),(R u100 Z2692 100)⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,(R u101 Z1986 101),Z2906⟩,⟨Z689,(R (R Z1446 u76 76) u124 124),(R (R Z2219 u108 108) u123 123),(R (R Z3234 u64 64) u191 191)⟩,⟨Z944,Z1584,Z2437,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u100 Z1867 100),Z2792⟩,⟨⟨(R u12 Z471 12),Z4128,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u57 Z1254 57),(R Z2033 u36 36),(R u121 Z2931 121)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1496,(R u101 Z2317 101),(R (R Z3312 u124 124) u126 126)⟩,⟨Z982,Z1636,Z2488,Z3661⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4017,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1171 85),(R u101 Z1901 101),(R Z2830 u53 53)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4161,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1322,(R u57 Z2076 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u62 Z1519 62),(R u106 Z2368 106),Z3373⟩,⟨Z1019,Z1654,Z2586,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
