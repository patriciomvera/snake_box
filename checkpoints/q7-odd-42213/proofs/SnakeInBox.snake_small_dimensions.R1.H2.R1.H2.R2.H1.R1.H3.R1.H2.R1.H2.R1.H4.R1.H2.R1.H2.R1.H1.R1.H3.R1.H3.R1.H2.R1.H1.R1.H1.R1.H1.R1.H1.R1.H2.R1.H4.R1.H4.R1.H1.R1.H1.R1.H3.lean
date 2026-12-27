import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s2610652 : Store4 := (node (node (node (node (node (lf 57349) (lf 91882494582086001678942224) (lf 495453140528185382) (lf 835651)) (node (lf 918828891648401540) (lf 4026925088) (lf 139104060407996) (lf 918828891648401540)) (node (lf 7969822190145161560200) (lf 7449747535) (lf 3350935) (lf 7969822190145161560200)) (node (lf 783718705347707014) (lf 53332555767885) (lf 10939990040) (lf 783718705347707014))) (node (node (lf 2483101701) (lf 103366442524836) (lf 62129722466349) (lf 14227914836)) (node (lf 1543675923) (lf 14295867589) (lf 3252619) (lf 1543675923)) (node (lf 122056529363086) (lf 12396716465226540220432) (lf 3293515) (lf 122056529363086)) (node (lf 876591) (lf 16980386013) (lf 12080930868) (lf 876591))) (node (node (lf 4764803079) (lf 4501284810151336230938) (lf 110620845065368920025317422) (lf 15033262176)) (node (lf 99516071190675) (lf 1044953874094915720) (lf 3293463) (lf 99516071190675)) (node (lf 15100813465) (lf 50583239802900) (lf 3318163) (lf 15100813465)) (node (lf 3984766962290204639244) (lf 15101321423) (lf 1335422) (lf 3984766962290204639244))) (node (node (lf 9731907719) (lf 16980091061) (lf 8523849851) (lf 16912449643)) (node (lf 47830433718279) (lf 1925339) (lf 3326247) (lf 47830433718279)) (node (lf 99517145063557) (lf 123709622493337) (lf 3187075) (lf 99517145063557)) (node (lf 12819243183) (lf 9445746397715736690848) (lf 116560312827956) (lf 12819243183)))) (node (node (node (lf 548871) (lf 97318457409680) (lf 66527500754985) (lf 1597547)) (node (lf 11745222791) (lf 680003) (lf 69826438225983) (lf 11745222791)) (node (lf 1794203) (lf 14027448519) (lf 3260741) (lf 1794203)) (node (lf 468400752277372936) (lf 12839366271999406669900) (lf 13087473688) (lf 468400752277372936))) (node (node (lf 4630683653) (lf 846777897163456660) (lf 13429788191944845393964) (lf 14228062292)) (node (lf 5570224147) (lf 12027664488512300269574) (lf 3326211) (lf 5570224147)) (node (lf 2214797329) (lf 15101206733) (lf 3260753) (lf 2214797329)) (node (lf 1417379) (lf 16980353229) (lf 1335382) (lf 1417379))) (node (node (lf 11208302727) (lf 4094124085) (lf 62129856716849) (lf 138553498501216)) (node (lf 117110136283283) (lf 630851) (lf 3326241) (lf 117110136283283)) (node (lf 319523) (lf 120960776315076) (lf 3309923) (lf 319523)) (node (lf 12684992677) (lf 53332690051105) (lf 116559507521576) (lf 12684992677))) (node (node (lf 84122371432581) (lf 8523341883) (lf 8523833403) (lf 983152)) (node (lf 18143619768341) (lf 6241787981) (lf 3260715) (lf 18143619768341)) (node (lf 12148121765) (lf 1794139) (lf 92368640737296) (lf 12148121765)) (node (lf 1450033) (lf 15839592612) (lf 12080472116) (lf 1450033)))) (node (node (node (lf 1597573) (lf 1482805) (lf 893035) (lf 983107)) (node (lf 44532435656713) (lf 1613893) (lf 69826371108926) (lf 44532435656713)) (node (lf 12684894357) (lf 1712209) (lf 3227975) (lf 12684894357)) (node (lf 101716705222793) (lf 15101305051) (lf 10201382936) (lf 101716705222793))) (node (node (lf 13221568645) (lf 12416622745) (lf 1957999) (lf 835670)) (node (lf 46730922074131) (lf 15637995657) (lf 3293449) (lf 46730922074131)) (node (lf 1297089471455625232) (lf 5839167571) (lf 3244381) (lf 1297089471455625232)) (node (lf 1053944579064430754) (lf 53332690001999) (lf 1335403) (lf 1053944579064430754))) (node (node (lf 13745036271623) (lf 8389107765) (lf 508966138500743216) (lf 917606)) (node (lf 99516071190661) (lf 745539) (lf 3260709) (lf 99516071190661)) (node (lf 1368227) (lf 990910679573102740) (lf 3260781) (lf 1368227)) (node (lf 15906218125) (lf 53332622934048) (lf 11275165736) (lf 15906218125))) (node (node (lf 11342520453) (lf 1564847) (lf 68727664902236) (lf 1032312)) (node (lf 13745371906056) (lf 7315628109) (lf 3162419) (lf 13745371906056)) (node (lf 56628003282983) (lf 6376087635) (lf 9664380944) (lf 56628003282983)) (node (lf 3288703017) (lf 61029942616135) (lf 138550545711156) (lf 3288703017)))) (node (node (node (lf 1597587) (lf 32988906012708) (lf 1941739) (lf 1032259)) (node (lf 7674638256168252850316) (lf 1679557) (lf 3187075) (lf 7674638256168252850316)) (node (lf 990895282853200020) (lf 53331750395921) (lf 3162443) (lf 990895282853200020)) (node (lf 8560118009301034107016) (lf 123709890928845) (lf 10201530392) (lf 8560118009301034107016))) (node (node (lf 7231862348606289805445) (lf 4228358203) (lf 69826572574799) (lf 983126)) (node (lf 46732801155093) (lf 15638077577) (lf 3293461) (lf 46732801155093)) (node (lf 10805780625) (lf 5839151123) (lf 3211615) (lf 10805780625)) (node (lf 7315267629) (lf 69825364418639) (lf 983075) (lf 7315267629))) (node (node (lf 22541666230281) (lf 139100906021045) (lf 811091) (lf 917611)) (node (lf 14295408773) (lf 1925325) (lf 3211559) (lf 14295408773)) (node (lf 29140078338053) (lf 51682885648406) (lf 3244399) (lf 29140078338053)) (node (lf 4228243495) (lf 123710025179345) (lf 138549740404776) (lf 4228243495))) (node (node (lf 11342651529) (lf 4094042145) (lf 68726725247036) (lf 11342651529)) (node (lf 828750302635262088) (lf 15906480269) (lf 3309875) (lf 828750302635262088)) (node (lf 11745435815) (lf 1810525) (lf 9664593936) (lf 11745435815)) (node (lf 3288670225) (lf 61029808136231) (lf 704579) (lf 3288670225))))) (node (node (node (node (lf 155653) (lf 97318524493969) (lf 1908841) (lf 1597542)) (node (lf 9731956871) (lf 1597507) (lf 1153060608667254972) (lf 9731956871)) (node (lf 155037179535378) (lf 6375989319) (lf 3178821) (lf 155037179535378)) (node (lf 1384489) (lf 68725987057749) (lf 92369177608216) (lf 1384489))) (node (node (lf 4630585349) (lf 103366442524820) (lf 13429788193594314408012) (lf 14227955796)) (node (lf 3422724115) (lf 1630279) (lf 3260675) (lf 3422724115)) (node (lf 122058542678170) (lf 15101206735) (lf 3342667) (lf 122058542678170)) (node (lf 876603) (lf 139103053717709) (lf 548899) (lf 876603))) (node (node (lf 2617434119) (lf 12819341499) (lf 62129856946281) (lf 15772418144)) (node (lf 117108257235091) (lf 1044953874766020744) (lf 3326231) (lf 117108257235091)) (node (lf 15100813457) (lf 46734747664404) (lf 3342687) (lf 15100813457)) (node (lf 11879686309) (lf 123160269373646) (lf 98967321215016) (lf 11879686309))) (node (node (lf 92919001325703) (lf 16980091053) (lf 8389615707) (lf 16913358972)) (node (lf 1252013892092182534) (lf 1053962173398220994) (lf 3162411) (lf 1252013892092182534)) (node (lf 12148088997) (lf 14564368537) (lf 3219847) (lf 12148088997)) (node (lf 11745419407) (lf 9445746396616225063072) (lf 12080300084) (lf 11745419407)))) (node (node (node (lf 548883) (lf 3959857203) (lf 66528037642281) (lf 1925315)) (node (lf 13892968591) (lf 811075) (lf 69827176546398) (lf 13892968591)) (node (lf 10403094669) (lf 14966989007) (lf 3293509) (lf 10403094669)) (node (lf 468400752277356552) (lf 12839492374438441861196) (lf 116558433779736) (lf 468400752277356552))) (node (node (lf 4630814725) (lf 1564839) (lf 16980484301) (lf 138552693194836)) (node (lf 10335977619) (lf 12027736546106338197510) (lf 3350935) (lf 10335977619)) (node (lf 53328528744465) (lf 14027432081) (lf 3293521) (lf 53328528744465)) (node (lf 1925293) (lf 1826911) (lf 15033720928) (lf 1925293))) (node (node (lf 11208351879) (lf 8389107771) (lf 508967238281003088) (lf 15033417824)) (node (lf 10268876933) (lf 745549) (lf 3178789) (lf 10268876933)) (node (lf 417827) (lf 120960776315028) (lf 3178861) (lf 417827)) (node (lf 11611185293) (lf 53332689952801) (lf 11274993704) (lf 11611185293))) (node (node (lf 9731907717) (lf 8523341871) (lf 114248139091603012690067514) (lf 16912449648)) (node (lf 13745439023113) (lf 7315529805) (lf 3309867) (lf 13745439023113)) (node (lf 12148056197) (lf 6376104027) (lf 98965710602256) (lf 12148056197)) (node (lf 3288719401) (lf 15570862244) (lf 15772057652) (lf 3288719401)))) (node (node (node (lf 1335431) (lf 33538661834773) (lf 909419) (lf 1597560)) (node (lf 44533509398537) (lf 46734412128261) (lf 2105596) (lf 44533509398537)) (node (lf 12684796045) (lf 62128917192783) (lf 3260743) (lf 12684796045)) (node (lf 8560081976655523119240) (lf 139103053766869) (lf 10201423896) (lf 8560081976655523119240))) (node (node (lf 11074183301) (lf 12416524441) (lf 69826572574823) (lf 876630)) (node (lf 46732801122323) (lf 15638143173) (lf 3326217) (lf 46732801122323)) (node (lf 1319065) (lf 6107603027) (lf 3277149) (lf 1319065)) (node (lf 1417261) (lf 69825498701911) (lf 1925283) (lf 1417261))) (node (node (lf 22541666164743) (lf 8389107757) (lf 1007715) (lf 983142)) (node (lf 117108257235077) (lf 876635) (lf 3309861) (lf 117108257235077)) (node (lf 1351717) (lf 52232641470535) (lf 3309933) (lf 1351717)) (node (lf 3288719399) (lf 53332622835744) (lf 15771959336) (lf 3288719399))) (node (node (lf 92919001391241) (lf 4228358193) (lf 68727664902204) (lf 16912466044)) (node (lf 17593863946248) (lf 14832771277) (lf 3195187) (lf 17593863946248)) (node (lf 56627600613383) (lf 8255168603) (lf 123154966773776) (lf 56627600613383)) (node (lf 62125695672361) (lf 61029808365639) (lf 12080627764) (lf 62125695672361)))) (node (node (node (lf 873787397950718084) (lf 32988906012692) (lf 1941613) (lf 1597566)) (node (lf 7674638256168252850312) (lf 1745093) (lf 3195139) (lf 7674638256168252850312)) (node (lf 990895282853150860) (lf 62127843418129) (lf 3195211) (lf 990895282853150860)) (node (lf 385069) (lf 139103322218709) (lf 138548666662936) (lf 385069))) (node (node (lf 1105927) (lf 4094124083) (lf 69826572574767) (lf 16912449622)) (node (lf 46732801122309) (lf 15638143113) (lf 3211543) (lf 46732801122309)) (node (lf 15100813465) (lf 1744981) (lf 3244383) (lf 15100813465)) (node (lf 4094009381) (lf 12913153249393756520526) (lf 1335416) (lf 4094009381))) (node (node (lf 9739988966106397196292) (lf 16980091067) (lf 811059) (lf 1925232)) (node (lf 14295670933) (lf 1695939) (lf 3227943) (lf 14295670933)) (node (lf 10773096719422698307588) (lf 47834259308566) (lf 3285391) (lf 10773096719422698307588)) (node (lf 7449468967) (lf 8302034753247350751392) (lf 11275321384) (lf 7449468967))) (node (node (lf 9731940485) (lf 4161241136) (lf 140754468831452) (lf 9731940485)) (node (lf 972865490711117960) (lf 8707854109071898083468) (lf 3326259) (lf 972865490711117960)) (node (lf 96218610196615) (lf 53332555817045) (lf 9664659472) (lf 96218610196615)) (node (lf 7583703081) (lf 495453140528414790) (lf 1597526) (lf 7583703081))))) (node (node (node (node (lf 548869) (lf 97318390276241) (lf 66528037642343) (lf 876611)) (node (lf 11745239183) (lf 565315) (lf 69827243663455) (lf 11745239183)) (node (lf 1269907) (lf 7449731143) (lf 3195205) (lf 1269907)) (node (lf 468400752277372964) (lf 68725987057741) (lf 98966247473176) (lf 468400752277372964))) (node (node (lf 4630618117) (lf 101167217803412) (lf 13429788193594314407980) (lf 15772319828)) (node (lf 1812127763) (lf 56630687948871) (lf 3293443) (lf 1812127763)) (node (lf 122058542678158) (lf 14027448465) (lf 3178833) (lf 122058542678158)) (node (lf 10994736881380318609442) (lf 14832804045) (lf 1335363) (lf 10994736881380318609442))) (node (node (lf 4764917767) (lf 104466222637210) (lf 62129856946257) (lf 15033303136)) (node (lf 12147925139) (lf 1044953874766004360) (lf 3162395) (lf 12147925139)) (node (lf 123705863905425) (lf 50583239688212) (lf 3162467) (lf 123705863905425)) (node (lf 11879686285) (lf 1843297) (lf 11274838056) (lf 11879686285))) (node (node (lf 10268778631) (lf 1135011022429913260) (lf 8389615675) (lf 1032299)) (node (lf 1252047976952643590) (lf 1679437) (lf 3195179) (lf 1252047976952643590)) (node (lf 11342749829) (lf 15101272217) (lf 3277179) (lf 11342749829)) (node (lf 12819226767) (lf 13060772241828601151522) (lf 123157382692916) (lf 12819226767)))) (node (node (node (lf 9518817198302440767492) (lf 3557187603) (lf 1908905) (lf 917571)) (node (lf 927837190414786694) (lf 1614019) (lf 69827176546366) (lf 927837190414786694)) (node (lf 12684845197) (lf 14966972615) (lf 3342661) (lf 12684845197)) (node (lf 97318121824421) (lf 12839492372788973043788) (lf 10201251864) (lf 97318121824421))) (node (node (lf 9463472261) (lf 12752191654) (lf 16980484269) (lf 14228111444)) (node (lf 1220629) (lf 13893165191) (lf 3178761) (lf 1220629)) (node (lf 6509830169) (lf 123709085556881) (lf 3178845) (lf 6509830169)) (node (lf 1925295) (lf 53332690034775) (lf 835619) (lf 1925295))) (node (node (lf 891803995215036551) (lf 68723570860085) (lf 508967238281003056) (lf 876646)) (node (lf 12147957909) (lf 876621) (lf 3195173) (lf 12147957909)) (node (lf 811043) (lf 118761551593620) (lf 3195245) (lf 811043)) (node (lf 15906218149) (lf 53332622934096) (lf 123156577386536) (lf 15906218149))) (node (node (lf 92919001325701) (lf 1432213954964701230) (lf 2072701) (lf 1032304)) (node (lf 18143619751945) (lf 6241755205) (lf 3326251) (lf 18143619751945)) (node (lf 6641602578041397330052) (lf 6241869907) (lf 13087408144) (lf 6641602578041397330052)) (node (lf 62125695688745) (lf 15839297700) (lf 12080513076) (lf 62125695688745)))) (node (node (node (lf 1597575) (lf 29140480991253) (lf 876643) (lf 16912449603)) (node (lf 6493974569610265067656) (lf 1459208065340948484) (lf 2105568) (lf 6493974569610265067656)) (node (lf 846764701211852940) (lf 53331750412305) (lf 3293511) (lf 846764701211852940)) (node (lf 8560118005452542083208) (lf 14832853205) (lf 15771828248) (lf 8560118005452542083208))) (node (node (lf 13221666949) (lf 101716973658265) (lf 62129856897103) (lf 1925206)) (node (lf 29138736029701) (lf 14564237449) (lf 3178773) (lf 29138736029701)) (node (lf 1319057) (lf 5704933395) (lf 3293533) (lf 1319057)) (node (lf 3288703013) (lf 69825498701903) (lf 917539) (lf 3288703013))) (node (node (lf 13745036271621) (lf 68723570810925) (lf 1007699) (lf 16912449638)) (node (lf 117110136316053) (lf 12175328519692063703106) (lf 3326245) (lf 117110136316053)) (node (lf 29140078370853) (lf 52232641372183) (lf 3342701) (lf 29140078370853)) (node (lf 4228259887) (lf 53332488618016) (lf 11275206696) (lf 4228259887))) (node (node (lf 10268844169) (lf 4228358177) (lf 68727664771132) (lf 10268844169)) (node (lf 17593863929864) (lf 15906480325) (lf 3227955) (lf 17593863929864)) (node (lf 10846892702916925472774) (lf 14967070875) (lf 9664512016) (lf 10846892702916925472774)) (node (lf 3288702993) (lf 61029808365607) (lf 14227767363) (lf 3288702993)))) (node (node (node (lf 1089541) (lf 29140413874196) (lf 68727060930637) (lf 14227783764)) (node (lf 7674638256168252833928) (lf 14295801989) (lf 3219847) (lf 7674638256168252833928)) (node (lf 14966546575) (lf 62128917192721) (lf 3244363) (lf 14966546575)) (node (lf 483373) (lf 15101305045) (lf 10201579544) (lf 483373))) (node (node (lf 1543577607) (lf 4228341811) (lf 69826438291535) (lf 1032278)) (node (lf 10182836929063844724740) (lf 972891882010476680) (lf 3227927) (lf 10182836929063844724740)) (node (lf 15100813457) (lf 51132995510293) (lf 3277151) (lf 15100813457)) (node (lf 7315234853) (lf 12913288357932669026382) (lf 16912769148) (lf 7315234853))) (node (node (lf 9740061023700435124228) (lf 12685058221) (lf 679987) (lf 983147)) (node (lf 117110136283269) (lf 1925327) (lf 3260711) (lf 117110136283269)) (node (lf 10773132750418740527108) (lf 51682885550102) (lf 3309935) (lf 10773132750418740527108)) (node (lf 7449600047) (lf 9445746397716005191840) (lf 12080144436) (lf 7449600047))) (node (node (lf 11611021453) (lf 4161241120) (lf 140754468831420) (lf 11611021453)) (node (lf 972878685320454292) (lf 5436465223) (lf 3211583) (lf 972878685320454292)) (node (lf 11342766215) (lf 68725987057755) (lf 138548129792016) (lf 11342766215)) (node (lf 62125695639569) (lf 495453140528414758) (lf 15033172035) (lf 62125695639569))))) (node (node (node (node (lf 155655) (lf 97318457409704) (lf 62129454243881) (lf 1925187)) (node (lf 13892722831) (lf 581699) (lf 69827243532351) (lf 13892722831)) (node (lf 1532059) (lf 7449862223) (lf 3227973) (lf 1532059)) (node (lf 468396903785332744) (lf 68725718556749) (lf 10201096216) (lf 468396903785332744))) (node (node (lf 2483200005) (lf 103366241058964) (lf 13429734148749316948012) (lf 14227996756)) (node (lf 3422740499) (lf 56630687883271) (lf 3318163) (lf 3422740499)) (node (lf 1318945) (lf 123709085573265) (lf 3244369) (lf 1318945)) (node (lf 1433773) (lf 16980353237) (lf 14228414548) (lf 1433773))) (node (node (lf 4765048839) (lf 1548349) (lf 62129856946225) (lf 15033368672)) (node (lf 14295408787) (lf 647245) (lf 3293473) (lf 14295408787)) (node (lf 303139) (lf 121510599237781) (lf 3228003) (lf 303139)) (node (lf 15906250925) (lf 53332690051153) (lf 13087604776) (lf 15906250925))) (node (node (lf 11342520455) (lf 1564735) (lf 8523833435) (lf 1925246)) (node (lf 1253401) (lf 5436448837) (lf 3244331) (lf 1253401)) (node (lf 99517413499013) (lf 123159866671256) (lf 10939924496) (lf 99517413499013)) (node (lf 8781505959783715618958) (lf 15839592644) (lf 12080431156) (lf 8781505959783715618958)))) (node (node (node (lf 1335429) (lf 11289668610479358230546) (lf 1925227) (lf 1597552)) (node (lf 1187857) (lf 1630403) (lf 69827176415294) (lf 1187857)) (node (lf 14832328845) (lf 8781650092566125265038) (lf 3162439) (lf 14832328845)) (node (lf 128104984289447) (lf 123709890978005) (lf 123155503644696) (lf 128104984289447))) (node (node (lf 11074084997) (lf 12416622761) (lf 1135037413930401964) (lf 15033172054)) (node (lf 29138736029715) (lf 113263053914246) (lf 3211529) (lf 29138736029715)) (node (lf 6509830161) (lf 15101206673) (lf 3195229) (lf 6509830161)) (node (lf 1925307) (lf 69825498701915) (lf 1335398) (lf 1925307))) (node (node (lf 1122313) (lf 4094074925) (lf 508967238012370992) (lf 1925222)) (node (lf 14295441557) (lf 745551) (lf 3227941) (lf 14295441557)) (node (lf 1351843) (lf 120960574849172) (lf 3244397) (lf 1351843)) (node (lf 12684992653) (lf 436900847076114464) (lf 11275124776) (lf 12684992653))) (node (node (lf 10268778629) (lf 1564859) (lf 68727731888189) (lf 16912449656)) (node (lf 17593863946260) (lf 7315497029) (lf 3211569) (lf 17593863946260)) (node (lf 1368103) (lf 8255152219) (lf 116557896908816) (lf 1368103)) (node (lf 7583703087) (lf 129757942939812) (lf 12080578612) (lf 7583703087)))) (node (node (node (lf 1335443) (lf 33538661720085) (lf 1007723) (lf 16913031292)) (node (lf 7674566190327676371080) (lf 14295867589) (lf 3162371) (lf 7674566190327676371080)) (node (lf 990879889287708812) (lf 62128917192781) (lf 3342663) (lf 990879889287708812)) (node (lf 8560118009301034123400) (lf 16980353243) (lf 10201464856) (lf 8560118009301034123400))) (node (node (lf 13221798021) (lf 101716906541208) (lf 62129856897071) (lf 917590)) (node (lf 46730922074117) (lf 15638143185) (lf 3277077) (lf 46730922074117)) (node (lf 1843361) (lf 6107619411) (lf 3342685) (lf 1843361)) (node (lf 4094042157) (lf 69825364451415) (lf 1335408) (lf 4094042157))) (node (node (lf 22541666164741) (lf 12685107381) (lf 1007667) (lf 1032294)) (node (lf 12147925125) (lf 1679555) (lf 3162407) (lf 12147925125)) (node (lf 29139809902597) (lf 51682885648454) (lf 3211631) (lf 29139809902597)) (node (lf 7449485359) (lf 141302345490653) (lf 11275272232) (lf 7449485359))) (node (node (lf 11342585993) (lf 4228259873) (lf 563017030879117372) (lf 11342585993)) (node (lf 101715094446217) (lf 15906611405) (lf 3277107) (lf 101715094446217)) (node (lf 10847144907794593103878) (lf 122060556427418) (lf 15771762704) (lf 10847144907794593103878)) (node (lf 7583703085) (lf 56631493189671) (lf 14228676692) (lf 7583703085)))) (node (node (node (lf 1409359877) (lf 32988905898004) (lf 68727060930605) (lf 123159530176596)) (node (lf 1204243) (lf 1613957) (lf 3227907) (lf 1204243)) (node (lf 104464343318670) (lf 12396644407632502292496) (lf 3260747) (lf 104464343318670)) (node (lf 876589) (lf 15101305037) (lf 11275624488) (lf 876589))) (node (node (lf 2617319431) (lf 8254906427) (lf 69826438291503) (lf 15033221216)) (node (lf 10268876947) (lf 1044949476048404616) (lf 3277079) (lf 10268876947)) (node (lf 10805780625) (lf 50583239802948) (lf 3293535) (lf 10805780625)) (node (lf 7315365933) (lf 15101321435) (lf 1032227) (lf 7315365933))) (node (node (lf 84122371432583) (lf 139100905971885) (lf 67076786634802) (lf 1925240)) (node (lf 47830433718291) (lf 1794243) (lf 3309863) (lf 47830433718291)) (node (lf 99517413531813) (lf 15101272277) (lf 3252619) (lf 99517413531813)) (node (lf 11879702695) (lf 9445746397716005126304) (lf 13087703092) (lf 11879702695))) (node (node (lf 13758505101) (lf 4161142816) (lf 140754468700348) (lf 13758505101)) (node (lf 972878685320454280) (lf 6376005711) (lf 3277119) (lf 972878685320454280)) (node (lf 11745419399) (lf 68725718605909) (lf 9664708624) (lf 11745419399)) (node (lf 7583703057) (lf 468430992672604198) (lf 15033983072) (lf 7583703057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a235c41708d5 0x120233ac2a50762 0x2e40774677874e 0x59c12e82288cf3) (w 0x1184247416781ae 0x19ee19883588453 0x86a33ec455091d 0x10cc246467f8172)) (q (w 0x1a0e22e83588d03 0x1372342c3310681 0x4ec07f44dd8ab6 0x1a261b186288d0f) (w 0x1a2e2cc83650c8d 0x1542346c5630a35 0xd8c30f45518ab6 0x1014227468f86ca))) (q (q (w 0x1a4e1b2862e8d23 0xd2234ac4550915 0xd943254297852e 0x1a6609980fe8d2f) (w 0x48234dc4bb01c5 0x129c260469d8266 0x13ac2a08520894f 0x13b2260c1a505aa)) (q (w 0x8b2276c1a50956 0x98423f469f82fa 0x1a8e09980fa8d43 0x178225ec55f0979) (w 0x170a352c0cd019e 0x130a353c2310466 0x1aa607184c38956 0x6a355c1c30361)))) (q (q (q (w 0x1742309c5bb0c26 0xcc41a146ad8466 0x1ac613082228d5f 0x652359c1790459) (w 0x123a35ac14f02a2 0x11741a146b788ce 0x13ae27581a48d73 0x3ea35dc29b0699)) (q (w 0x118423a46bd80ea 0x1b0606581008d7f 0xc341bac3750785 0xfaa186c125023e) (w 0xe8c14b46c38536 0xb543468556852f 0x157c24f46c58882 0x1b2600684e70d8f))) (q (q (w 0xf9c1f581cd085d 0x96412f81b08d97 0x34363851c84b3 0x127434d425f85aa) (w 0xd5a24ec00d0936 0x1fc04b46c78766 0x96c13181b08d9b 0x1b3e0b183e884b7)) (q (w 0xa52254c4ab0951 0x1464255c4990a06 0x31411146d185aa 0x1b5623084708da7) (w 0x87236bc12d07a1 0x9f236cc0b908ba 0xa0236dc251025a 0x4b40fd86dd84a2))))) (q (q (q (q (w 0x1b8620f84728dbf 0x32371c31d07a5 0xd0224fc4a1093e 0x48a250c21d08ba) (w 0xcc436346e5820e 0x1ba612884748dcf 0x109a375c2ef08e1 0xb5428c84990a96)) (q (w 0x1b2636481a48ddb 0x86a377c1690441 0x94405c86f188ae 0x139c0d246e98dd2) (w 0xd0422a847089cf 0x147628e82d48de7 0x95e12e82570361 0x1bd619f845508e9))) (q (q (w 0x88a37bc1350139 0x2e410e41c98392 0x1bee21684808df3 0xd0a37ec42d07d1) (w 0x115c24746ff8522 0x126424b800c8e03 0x3425584968933 0x12ae37f83ea892f)) (q (w 0x1ba2381c0b90d09 0xcc41ad46e98706 0x1c1e0fd82808e0b 0x11d2384c0b501e9) (w 0x1312385c21b08ae 0x6341f444c58ac2 0x1c3614d8348831b 0x31c055c1050155)))) (q (q (q (w 0x1a603480968e1f 0x492388c1090231 0x95423947138266 0x1a3429c4715883e) (w 0x1ec034468d85aa 0x2360f1808c80d3 0xa02080c0790201 0xc741ea471783f2)) (q (w 0x1c6e0b582248e33 0xfa238ec0b90d5d 0xfea17ac3eb05ea 0x26a38fc35b08b2) (w 0x10cc2454721810a 0x14162b185048e47 0x1c9621e843f0981 0xf8a393c45307f5))) (q (q (w 0x118424547298652 0x1b0603786c08e57 0x9120f3c08503cd 0x41c08c472d820e) (w 0x1cc620d83ec8e5f 0x1882399c47d0cc5 0x1aaa39ac6270866 0x12a400641e183c2)) (q (w 0x1aae04281248953 0x8b20e4c1c90449 0x1ce60b7873784ce 0x49239dc4330899) (w 0x1cf6138822d03c6 0x123239fc39b0695 0x1074368474188c2 0x236025808c8e87)))))) (q (q (q (q (q (w 0x602147c28f055d 0x1064217415182a2 0x5b60a7816c8303 0x108a0f0c14f03c1) (w 0x104421442af8822 0x109e20884268847 0x5d2212c4110849 0x5240bb41758292)) (q (w 0x52e0a5820e82ef 0xaa2107c2850529 0xa1c1554295850e 0xaae20984408553) (w 0x56a1f2c41507c9 0x51c0ae415b828e 0x1a609f8068828f 0x1c9209fc4110e85))) (q (q (w 0x1294006415d8826 0x10be24d800c8853 0x692006c4a30019 0x13940d2444189c6) (w 0x69627481a48937 0x52a251c4f50295 0x13cc0a544a589ee 0x139627c814a89c7)) (q (w 0x52a274c4f10295 0x146416a414b89f6 0x13ce28d82d489e3 0xb5227ac51f05a9) (w 0x148c16a44f78a42 0x13e62a383e485ab 0xf9227dc54907c9 0x159423543e58a8a)))) (q (q (q (w 0x135e2b084d688d7 0x1102287c5610a1d 0x158427444418ac2 0x13c62b084f089d3) (w 0x13321f2c56107c9 0x158c29744cd8ac6 0x146e2b1854c8a33 0x126a217c563085d)) (q (w 0x158c271449b8ac6 0x13ce2b184f289c7 0x136a267c55f099d 0x157c28344db8abe) (w 0x14462af85108a0f 0x13e2251c55f0945 0x156c26844f98abe 0x14262ad850889a3))) (q (q (w 0x14a2289c55b0a25 0x156c006451f8ab6 0x6962ad81a4801b 0x12c227ac55b09e9) (w 0x150425c44b18a82 0x131e2a084c68973 0x1452285c5410a15 0x150429545158a82)) (q (w 0x148e2a085348a43 0x10a2294c5410a7d 0x150427b44298a82 0x135628084d489ef) (w 0x12ca270c50109c1 0x140426444b38a02 0x52e280814a8993 0x6a280c60b0035))))) (q (q (q (q (w 0xa3400d42db85b6 0x14ae304801a851b 0x6a141c2830035 0xb7c00d42d785ae) (w 0x14be2e3801a85bf 0x6a29ac5f70035 0x186c00d453f8c2e 0x1516307801a8a83)) (q (w 0x6a2a3c5fb0035 0x162400d45498c06 0x156e2ff801a8a9b 0x6a2afc5df0035) (w 0x64171401b8ada 0x4600882e28033 0x140200ac01505c5 0x16c429542e38b66))) (q (q (w 0xa0e2d282828a03 0xf9227dc14d09f5 0x53427c43e5829a 0x14ae2cf852e89f3) (w 0x14fa297c5a70a69 0x17042a045358b7a 0x15062db85448a7f 0x15222a2c5a90a8d)) (q (w 0x16042a645478b5e 0x15362d5855a8a93 0x6a2adc5a10abd 0xa1409f401b8ace) (w 0x157e22d821c827f 0x1b222b0c73108f1 0x55c2b1c20d0416 0x184a2b2c21f0436)))) (q (q (q (w 0x197c00880150032 0x15b60b182248acf 0x16262f684330bcd 0x8922d9c1ff04fd) (w 0x1640c5416182c2 0xcc11041fd83fa 0x177e35c821a8b8f 0x17de0b881730d91)) (q (w 0xb522fdc3af0d6d 0x14ba2ffc313062e 0x2940814603818a 0x17fc233848a814b) (w 0x1044209844c8207 0x39400684be8c13 0x13dc2a984228c17 0xdec1d783d08c1f))) (q (q (w 0x186e027818a8c2f 0x10e423483810981 0x17ec248848f079a 0x4400a853e8d6f) (w 0x1ac04e46b98cce 0xde41a0472580f6 0x1d1621983fa8e87 0x112a3a3c31707a9)) (q (w 0x11cc33047498866 0x11c23a5c411082e 0x119423a474d882e 0x10dc0b883fc8e9f) (w 0x7540eb848c8ea3 0xa24142833e8ea7 0x105c209848c8eab 0x149627885248eaf))))))) (q (q (q (q (q (q (w 0x139a0f3c27103cd 0x1d6e11e87598946 0x1d3a3a6c4110e99 0x1141ff474f8496) (w 0x15c05b80f48ebb 0xc0c18383fa8ebf 0x1d76021875c8ec3 0x1d8e16782cb0641)) (q (w 0x1d9620b84130915 0x1d9e1348469091d 0x122a3b4c41b08f5 0x1dae1da83d30602) (w 0xa323b6c26904f9 0x37429a4037806e 0x1dc606d834e8edf 0x123201bc14f006d))) (q (q (w 0x94c364477388d2 0x1db6125876c8d93 0x1dd60f581f109d5 0x15123bbc26b04fd) (w 0x18d400c8011002a 0x1dee27f826c8ef3 0x2623bec333067d 0xebc27b409980f6)) (q (w 0x6435c43b5876a 0xc641ea46b98cce 0x6400a85408633 0x94c140477f8cb6) (w 0x1e0e064834c8f03 0x1a822e3c5c70445 0x95c111478586f2 0x36c113478781b6)))) (q (q (q (w 0x1d863b083d28f13 0x154a3c5c0470529 0x1e36213820f0a16 0xfea0c9c04f0325) (w 0x1d843c7c30105fa 0x7d60fa82808ec3 0x109a3c8c25108e5 0x88a3c9c4410a96)) (q (w 0xc8c1f04795819a 0x10cc39547978782 0x5fe0bf822c8f33 0x13023cdc4330921) (w 0x123c182843b08d2 0x14aa3cec3570922 0xa6c1a8479f818a 0x1e8e05c83408f43))) (q (q (w 0x1c323d2c4390915 0xd7c3d0470d86be 0x1e9e0ef81508f43 0x1e7a12ec25d0ddd) (w 0xa4c1a246ef81ae 0xa4e279842f070e 0xdc61b583710681 0xa1414480b90685)) (q (w 0x1ea6230845e8f3f 0xd3a3d5c3830ea9 0x22c09247ad8536 0xa2414386c68f5f) (w 0x1ece19183da8f63 0x1ed6144828706b5 0x1ede00c80110505 0x1eba3dcc3fb0c01))))) (q (q (q (q (w 0x133c0ad47af8782 0x1ef614d83ee8f77 0x32c08d802d01f5 0x1af609c86bc805b) (w 0x1ce09c807301f1 0xd423dfc1f904fd 0xa6c1f347c18732 0x1f1603280fa8f87)) (q (w 0x1e823e3c0cf0be9 0xd0c3e347c9873a 0x10cc3a047c7815a 0x1f361bc847a8f97) (w 0x1ede30380150f6d 0xf6a0e8c1d10301 0x98408c47cf8782 0xa2c14487a88fa3))) (q (q (w 0x1b8612986e08f53 0x113a1bbc39106ed 0xa1c1ab47d383f6 0x1ec42fe47d58512) (w 0x1f661c1833e8faf 0x1bee12c86fb0361 0xd323edc12f0b65 0x2ac14147dd819e)) (q (w 0x3de07b806f00ca 0xa241a180ad0d45 0x1f742fa46a3850a 0x186207bc0f70d46) (w 0x17e414482870d8e 0x1f761d986188d47 0x3f23efc6a30bf9 0x1f7c142813b0f8e)))) (q (q (q (w 0x1aea07bc0f70512 0x19407f40c38186 0x12241ab85f88f8f 0x1f7a3f0c289050e) (w 0xa6c07bc0f706ca 0x3f415a80f88fbf 0xd0c056813301ee 0x1f7c2fa82850512)) (q (w 0xad603c80fe81ef 0x1d1614582870e89 0x110422f823f04f5 0x6140aa8215042e) (w 0x2430285a302ee 0xd0c11985c50516 0x3dc11885dd050a 0x135c14487df0bea))) (q (q (w 0x10ec211844c847f 0xb243a2823f0336 0x3dc11985c503f6 0x14cc2a8860d0c32) (w 0xb44164838b0a5a 0x17d41448285067e 0x136c0bb423f8fbe 0x1b84273818505a3)) (q (w 0x9ac1348745042a 0x9ec30c87a908c2 0x2430285a303f6 0xa141a182330b8a) (w 0x94414487df0bea 0x3dc11885dd047e 0xa1c3f087b88aa3 0x7c43c947b98516)))))) (q (q (q (q (q (w 0x11cc3dc827b03d6 0x168c3d484610416 0x8cc2e282c90c0a 0x8c42ee823f04a2) (w 0x1a8c30c855101ee 0x8fc205860c847f 0x3dc11986110b8a 0x8fe1af85fc81ef)) (q (w 0x161c3cf85f50d46 0x121430c42c981ee 0x9f411d8758890b 0x2c30285a30eb6) (w 0x9fc3f0826c8aa3 0x137427e817503e2 0x15440ce84a509c6 0x260ed800b0012))) (q (q (w 0x17f41a1835f0be9 0x117c004812d01d2 0xa1c1fd83ff090a 0x161c14582850512) (w 0x8fc2fa400981ee 0x2b430c83430766 0x17141178163044a 0xd6c1ab80090812)) (q (w 0x17e41428289050e 0x2630082c90bba 0xaf2005c22f0ad9 0x64297423f80d6) (w 0xb2631280150022 0x121605f80cb0a5d 0x1b9a271c1630441 0xdac16a4551854a)))) (q (q (q (w 0x76c0ba45a385e2 0x8920edc3fb07fe 0x2ec25446a381b6 0x9bc37d47598166) (w 0xca400a46fb84e2 0x90c0d847a98646 0x196c008877e8487 0x158e2b1821a8eff)) (q (w 0x3e23dcc25508e9 0xac24e47df80ea 0xcf410d821f041a 0xbc40de8792893b) (w 0x11e23c9c47508e6 0x1f8612a8219037a 0xff23f1c2fd0551 0x5260a681490866))) (q (q (w 0xd620a6c3790d7d 0x16407a46958d2a 0x1bf60b486fc8fcb 0x12023f3c4b300b5) (w 0xa041bc841b048e 0xc7409783d508a2 0xeac39147e983fe 0x11841d987228fd7)) (q (w 0x11841d9848a8fdb 0x1fc609980f88fdf 0x11ca3f9c3830d09 0x8d403947f5884e) (w 0x33c1b186ba80e7 0x4061b281008fef 0x1e407c47f98466 0x1c8610187208ff7))))) (q (q (q (q (w 0x1b5a3fec2e90719 0xd7c39f46d78766 0x16b420281488e7f 0x4920a4c5b90b6a) (w 0x115436345ad84e2 0x16fa2dac76b05fa 0x4b414041498292 0x3de07b85868b73)) (q (w 0x13e227dc28b09f5 0xa2c1f244f98516 0x74617c81d087cb 0x30a17cc79f01ed) (w 0x10442d140c386c6 0x168e208860e8b0f 0x16fe37780610ad1 0x183e2eb80670c25))) (q (q (w 0x1e7e1bd838105a9 0x9843ffc3a708fd 0x125e0a484969003 0x1e52401c32f07c5) (w 0x37c1ac4795846a 0x18c0be8194900b 0x37c152825e900f 0x97e0a4867b06ae)) (q (w 0x202627985390779 0x202e16a837f067d 0x20360a484a9092e 0x1bae1c386eb067d) (w 0xcfc23a80290d91 0x2f2364c1490682 0x203e0a48499096a 0x1202408c1b5028d)))) (q (q (q (w 0x11543d248138742 0x113c0dc85a28f4b 0x94c23a48158896 0x206609481f4902f) (w 0x4640f281cf0485 0x73e091869d022e 0x122a0f2c29d047d 0x48211fc467076e)) (q (w 0x145c1544243827a 0x1d0e3a183da8d3b 0x5241db83b90981 0x19fe105867e9037) (w 0x20761e982e907a1 0x1ada0aec14902b9 0x5242b246b78292 0x17de0a485f68acb))) (q (q (w 0x3224cc1490931 0x524217400d8292 0x12a60a484a8885f 0x10a224fc149093d) (w 0x52427544298292 0x13b60a484ec89d7 0x1102273c14909cd 0x52424d44418292)) (q (w 0x6960a481a48937 0x1302305c1490c15 0x5243ad44c18292 0x1dd60a487748eb7) (w 0xa4a3cec1490f39 0x52424e42938292 0x158e0a48562893b 0x1d623c9c1490f25)))))))) (q (q (q (q (q (q (q (w 0x5429541498292 0x207e12886be8eb3 0x18e031817d032d 0x14ca410c507041d) (w 0x1ff63fe882389ea 0x12b2412c42909d5 0x134a413c05d0932 0x5d2414c15b0852)) (q (w 0x124226dc4e709b6 0xecc1e8482b8772 0xeb41bd83d0905b 0x11ac1d98490905f) (w 0x542a6446b88be 0x20c632180190022 0xe22419c45b07f9 0x20a241ac4f10a5a))) (q (q (w 0x20de10c821b004e 0x10e424582ff0895 0x1a6e217869a9073 0x38401081b50ac5) (w 0x20ee07780f5043e 0x8823bdc1a50ef5 0x2844074221845e 0xec41d6851c907b)) (q (w 0x21060eb82aa907f 0x1c6e06882310e35 0xa74069836306a1 0xa761d9822881a7) (w 0xd4628e85110551 0x3c23e1c4190f85 0x149418f48438172 0xecc1dc82eb0a4b)))) (q (q (q (w 0x1cec34a844f047e 0x2116303840f0866 0x8fc19f80290da1 0x181c20783310d0a) (w 0xf7c1bc87790866 0x107418883ab05fe 0x118439d844f0916 0xb7416c86670866)) (q (w 0x174c32d840705c2 0xa6c1f648478c4a 0xd7c1f048498832 0x212e20f84c087c3) (w 0x1f0e312840d0f85 0x1a72426c31d089d 0x19dc331469d8952 0x213e06580f88cef))) (q (q (w 0x214606080d105c5 0x822025c04b0e25 0x81a104c2c3065e 0x11ea161c1ad0356) (w 0x1064367447b8832 0x1154391865a8d9f 0xa8c31a864f06ae 0xd9434347138756)) (q (w 0xf5c23e485380f2 0x8a412386630902 0xeac0f4841904f6 0x1894148871c87af) (w 0x8241ec835f057e 0x8bc11985eb0b2a 0x8260d681ab045a 0x99c10481910459))))) (q (q (q (q (w 0x1b3c2f5419187ae 0x18d40c883c28413 0x64638982e105ba 0x196c24a87cb0e65) (w 0x17aa1ebc64f0832 0x204c3ca866304a2 0x91c20c81290b2a 0xfec1aa884487b3)) (q (w 0x10cc340849108a6 0x193c0f4865b080a 0x7a41ec827e88fb 0x11f413d824707ae) (w 0x8b21ebc63503d2 0x7a442243d98466 0x158a23ec64f080a 0xb8c10f801d037a))) (q (q (w 0x8bc04181050bd6 0x3a411681250246 0x101439d847d01c2 0x49c09485770cb6) (w 0x193c0f48607081e 0x99c1ec859504d6 0x1b5a23ec1e90502 0x204c240864306f2)) (q (w 0x91c20c82510cc6 0xf642ca847d0412 0x64431a83d704ce 0x91c12886768323) (w 0x64433342098832 0xf5e09686788323 0x3f20c8c1910cbd 0x13223ec0cd0462)))) (q (q (q (w 0x6ec14045638106 0x6ac0c882068cef 0x4b413f4191835a 0x81e0c182068d9f) (w 0x174a389c1ad0356 0x6460c88713081a 0x1a6a389c0bf05c5 0x63c0c6471d8166)) (q (w 0x196a0c6c1910832 0x634161418f880a 0x6460a98218831b 0x11ca161c4370981) (w 0xe0c35f473388c2 0x21161be815c8f2b 0xf3242ac153043d 0x1b0438948578766))) (q (q (w 0xcc0b646c181fa 0x216610582188e27 0x152a42dc37f0ef9 0xfe40c3485d8882) (w 0x218605c85de90bf 0xfb442482910c4a 0x91c13085eb02da 0x165420c81ab1026)) (q (w 0x218e13487729093 0x49c0c687251091 0x4a42bb8643065e 0x1e941ab48498b2a) (w 0x98440947a585fa 0x106440948658832 0x190c4248281048e 0x212632d85d303f6)))))) (q (q (q (q (q (w 0x211a222c4450e81 0x1a441d5831107c2 0x4dc32784330e46 0x2124331849308c2) (w 0x196c2e9864303f6 0x1c8c32743e18cbe 0x212619783da908f 0x11ea433c8650bd5)) (q (w 0xf141e88379092a 0x11ee2ca8663025a 0x11ec434c3b30c69 0x1cec327447b87c2) (w 0x1184423865a90d7 0xf861f0847b10d2 0x199a23dc1fb04f5 0xdac23843e187c2))) (q (q (w 0xdf42ff486d88c6 0x12a2437c3d107a6 0x11ca438c0df01c2 0x1302439c465049a) (w 0x10cc3274875870a 0x21e632d844f10ef 0x211e32d8467108d 0x1496303840f0a49)) (q (w 0x1494435c2eb10d5 0x196c09488790f4a 0x219a292c595108e 0x21ac260487b849e) (w 0xa0443c87a510f6 0x181c20788470a4a 0x9a413586430cb6 0x211e202864e8a4b)))) (q (q (q (w 0x199c32d865f0a4a 0x21ae43b84908a4b 0x198c29286670cb6 0x196c423865e8a4b) (w 0x9ec123881290ef 0xde4123848290f3 0x149629286348907 0x114c07084db07f9)) (q (w 0x193c21987230d2a 0x196c207826910f7 0x21dc2ca83e10306 0x103c3b3887a90fb) (w 0xf8443b81830cb6 0x7dc0f786670b2a 0x6dc26048778cb6 0x149443b863490f7))) (q (q (w 0x9ac370887c8a4b 0x1494333865b08c2 0x21dc114866690ef 0xfb2292c6350a4a) (w 0x17fc1e9487782c6 0x21fe14886ae90fb 0x127c15180b7057a 0x14741ab80df01c2)) (q (w 0xdec198867b06ce 0xf14303840f0676 0x1f0c31a85950a4a 0xc4c18883d1103a) (w 0xf8418e857700ee 0x196c2ca812d07a6 0x1f0c1f045258a4a 0x220605c88668f87))))) (q (q (q (q (w 0x13d627a85330715 0x181c20788838772 0x1abc34282ed0a4a 0x199c1db85951102) (w 0x220629286630c86 0x9dc41a82e9089d 0x221632d8607081e 0x206c17482f10895)) (q (w 0x9a4442828103ee 0x181c207848904d6 0x14941db83b90cb6 0xc441af83da910b) (w 0x196c0938277089e 0x221e1cd85250756 0x20ec39fc0ad0e7d 0x12041238607081e))) (q (q (w 0xa04433839b0832 0x1654244826b110e 0x120412385250cce 0x193a433c39b0832) (w 0x1cfc10d84570d02 0x91c43388650bd6 0x2204312839b0902 0x198c32d84190cce)) (q (w 0xbb427a473f8c86 0x1cfe39f863490cb 0x149431a83b30ccd 0x220620c83ec90cf) (w 0x197c42388670e7d 0xa9c327473f8cb6 0x2c405b87050952 0x219e2ca860701d2)))) (q (q (q (w 0xde4443c32f07bd 0x1bac16a88670d0a 0x124c23083b9076e 0x103c09485770cce) (w 0x11b429283ab0c0e 0x18d4198873f0b2a 0x2b40054867824e 0x21da445c3e11113)) (q (w 0x10641b5877d0522 0x190a1f0c52507c2 0x222c2f5487790ce 0x14741dc86669117) (w 0x37c0708023093e 0x1a1407780f5070e 0xf8443b888b0d5e 0x18d42928607081e))) (q (q (w 0xf862f5873f0b2a 0x1f0a43bc2e908a1 0x107441a43e187c2 0xee41db86bf08e6) (w 0x103c433866708c2 0x18d432185250c0e 0xf8439f82510cb6 0x11c4174844a8f87)) (q (w 0x221435f4867883a 0x20ec05c86670e7e 0x944140827d03de 0x165431a8607081e) (w 0x1f0c1f0865b0e7e 0xf84434852487c3 0x9a427543e18cce 0x16561da852584d6))))))) (q (q (q (q (q (q (w 0x197c32d884707c1 0x1f1c42880fc87c3 0x4ec1f0823106ca 0x1c9c340473f87c2) (w 0x214403981508e4f 0x8b4092804b011a 0xf8411882dd035a 0x1ce19886ea8097)) (q (w 0xf82046c36501f9 0x2fc1f041ad86ca 0x55c0aa85f68dd7 0x181c207818b0312) (w 0x13c37580fa8bef 0xf8404f864f0bee 0x22022fbc1fb0bd6 0x2202019c033006a))) (q (q (w 0xcc07d802f0062 0x174c0d685f705c6 0x208a018c3e10466 0x1d0c1d5838b0f4a) (w 0x103c31283310d0a 0x2b418886430c0e 0xbac3e283e1019e 0x10cc39d823f089e)) (q (w 0x9a401881ad0c9e 0x190c39f865b03f6 0x21e41f082330ba6 0x8cc2e9865b03f6) (w 0x198c32183e10832 0xf840d686c08063 0xcc0d687c68067 0xc6321803107c2)))) (q (q (q (w 0x190c018813b07c1 0x20408d40318c6a 0xd84067802d011e 0xb541bf86250262) (w 0x13b4263848b0872 0x9ac13485251036 0xb640d5828104f6 0x11840738607081e)) (q (w 0x190c1f0813b06f2 0x1234134881a805b 0xb40f784470916 0xbc4303840f0dc2) (w 0x196c23084730d7e 0x11b413285eb04a2 0xc439f81ab035e 0xb52016c6350c86))) (q (q (w 0xb43334031860a 0xb40c7865e805b 0x4e42bb402d8c9e 0x198c133804b0fd2) (w 0xb41f087990f36 0xf0c1d9864f0cb6 0x199c17082dd078a 0x1f341e64033805a)) (q (w 0x20c17187250622 0x10640978577020a 0xa0201ac02d031a 0xb420c83d10906) (w 0x49401a81228097 0x1e7418b86b6806b 0x10ec104824f0c4a 0x19f424885fb04f6))))) (q (q (q (q (w 0xb41d98607081e 0xd601a804a831b 0xdf438a843910e9 0x118412887ef0d7e) (w 0x99c13580350cc6 0x103c0fd8495031a 0xb741e283c30c0e 0x1d9c01985eb05c2)) (q (w 0x174c01686670766 0x4cc1f040338cb6 0x114c1fe40338066 0x12e2198723006b) (w 0xecc1ec816f0c9e 0x21aa0c6c3e1005a 0xb41d9818d04ce 0xb633380330cb6))) (q (q (w 0xc62019c06d109d 0x1eec273406d870a 0x7640ee83fc831b 0xb601686348357) (w 0x11d20d6c5210641 0xc4415e41af8706 0x99609787be8413 0x197c016818f0c9d)) (q (w 0x63e182880c805b 0xb6602980e101e1 0x10416ec0470311 0xbfc22742e18552) (w 0x4a42d942e3860e 0xf66022883c8643 0x3dc198867b06ae 0x414137824487c3)))) (q (q (q (w 0x21429582570362 0x916016859f0106 0xd6a207c02b0315 0x6ec27544198606) (w 0x62c21481d90472 0x38413f82810312 0x51a241c0e901d6 0x6240c280ed0cee)) (q (w 0x16ce24b833e8aef 0x1a4422682eb0b0e 0x12a4269857707f2 0xd6c17182a70852) (w 0x2dc19884830cf6 0x174e0fd86090162 0x21c425482a706b5 0x83c1b5877c8bd7))) (q (q (w 0x1c122fbc50d05aa 0x5cc1538189007a 0x181e292882a82e7 0xa1410786d10a16) (w 0x8f411d827a8c4b 0x129422f463589ca 0x202a321c4170346 0x1caa327c50d041e)) (q (w 0x196e1dc8357060a 0xe2a32fc12900b9 0xd5c43883710a6e 0xd0c176828506b6) (w 0xe2a331c3310682 0x1f8c1ab4667859e 0xd6c02982dc8cef 0x1dca16ec8710952)))))) (q (q (q (q (q (w 0x1054321467d9082 0x156433e84e68c87 0xdfc23184748ab3 0xbf41bd851c8cfb) (w 0xf4c1ab881d07a2 0x8f427246b78662 0x62c0e98176847b 0xc0c27846c1830e)) (q (w 0xdc41c586630a5a 0xcc41a0834305da 0x3bc438879e8cc7 0xcc41a083c90762) (w 0x1c1602381868dd7 0x1c96070805306b6 0x139239fc52d0715 0x125a3a1c147033a))) (q (q (w 0xa1c070877d81be 0x1eee17683570f3b 0x7ec13b84910cd9 0x1d7c0c3818b07f2) (w 0xa1c24b80230056 0x145433382a88f7f 0x4b426c84df0a32 0x8c015875f0d82)) (q (w 0xd5c23687bf0f76 0xbb407080df0662 0x1f0e23287f48f7f 0xdfc27884c10a96) (w 0x12443a586730f8f 0xfe40fd81f104ee 0x61c0c5827902e2 0x125c011802b0ebe)))) (q (q (q (w 0x1f361768287054a 0xe2c3f4c46508e5 0x109c154849b059e 0x146428d85150c86) (w 0x137c26e81fb03e2 0x4b413c81d309b2 0x1d7c0c386c10316 0x1f343dd80230056)) (q (w 0xd041a182ed0f7e 0x37c19883570422 0x5da28cc67b01c2 0x20440a381890336) (w 0x1dd424147bf8d82 0x37c07084290ece 0x190c3df85d30cda 0x10a400684d909a6))) (q (q (w 0x146405b80eb085e 0x19ec07080df0422 0x14661988357050e 0x1f3606f8285092d) (w 0x19b41dc875709e1 0xe2c29681fb04ee 0x117a3abc3c908da 0xfd611d877307ea)) (q (w 0x1cfe27887c70e7d 0x131422080a50481 0x114c23984270a96 0xee41fd867308b6) (w 0x9dc3a5873f060e 0x1d5c13c81fb03e2 0xa140e983c906aa 0x8c015818b030e))))) (q (q (q (q (w 0xb6417687cd0ebe 0xcc41a0834306e2 0x7ec33640a58a32 0x137432184f30772) (w 0xa1405286c109b2 0x8c015818b01be 0xb641a082ed0f9a 0xd0c108851906e2)) (q (w 0x112c32c40a58662 0x104c2838527063e 0xf24368820f0822 0x3bc181805700b2) (w 0xbb4052835b01e2 0xd041a18371050a 0x1f0a052c5190662 0x1dd40f882418496))) (q (q (w 0x20fc1c585d30906 0x12642968553093e 0x1efc198800d0c86 0x10bc26c842909a6) (w 0x84407080b70162 0x9f2262c0eb06d6 0x61c134846907ea 0xef424188110eea)) (q (w 0x1314163838107eb 0x14e4074851906d6 0x1efc198800d0c86 0x10bc26c842909a6) (w 0x29405b80eb0162 0x1f32262c21101c2 0x3a41fa452781c2 0x1efc00686430a72)))) (q (q (q (w 0x10bc26c842909a6 0xf5410880e101d6 0x149c16382cb05ce 0x146419884c5067e) (w 0x29407480b1016e 0xcfc17383d487eb 0x4243e844c58f3e 0xca419187b70926)) (q (w 0x4dc00483dd07b6 0xde43ee83ab0bfa 0x2b428c83f50eaa 0x20443924009814a) (w 0xb7626a82dd0952 0x134400681470e49 0x12320cfc19f0c86 0x61c1fac46907f2))) (q (q (w 0x134c408877504ee 0x6ec243827a8a4f 0x18d41fb814708be 0x134c29381890316) (w 0x6ee18184290d3a 0x9dc0fd84cf0ab1 0xb840da81eb1022 0x3cc0dd82a70e4a)) (q (w 0xb7428b835b0606 0x8ec22f41bb833e 0x11a43b9827d07e6 0x149e0f887750a4a) (w 0x18d424383f708bd 0x134c293827f0aee 0x14c07684290d3a 0x150c1de84878376))))))))) (q (q (q (q (q (q (q (q (w 0x2c43da82dd033e 0xd6c1818211016e 0x14641b583310012 0xc0c0cf879f014a) (w 0x1ed416e851906b6 0x29405b80b10012 0x17da293c3310422 0x121a2acc3bd0596)) (q (w 0x1ed40cf835b0606 0x156419880b70162 0x150c1ad8303033e 0x2dc05887b505ba) (w 0x29400485190662 0xb9c107419f8422 0x14340cf812d07aa 0x2c400487b505ba))) (q (q (w 0xcfc10880a5016e 0x622004c3310a4e 0x125a052c1871022 0x38406f819f85da) (w 0x20c3668014890f 0xb42b486ef0b7e 0x41403f87588a33 0xf0428c81190236)) (q (w 0x15a41978137077e 0x42c04b4519805a 0x1bbc2df80830242 0x9142d645278ad2) (w 0x4640b481070362 0x14642938245844e 0x3d40948569065e 0x984243801d0046)))) (q (q (q (w 0xde42cf85c50bb2 0x121e01685cd026e 0x1b8422f83f30555 0xb5426085570296) (w 0x8a418281dd0526 0x121c230837f0e56 0x17442e282110ece 0xd5c1a0834305da)) (q (w 0x19ec07080df0662 0x52e00485db0012 0x52a149c023092d 0x38414980f5025a) (w 0xbb42e2867b01be 0x2419883410686 0xbb42e284968297 0x37c19883410686))) (q (q (w 0x912243c00901c2 0x1aaa122c02d0b3e 0x149c122825704e2 0x3d40948569065e) (w 0x167c243801d0046 0xcc41a083790686 0x2409b814b0756 0x8c3684487805a)) (q (w 0x14661ad80f10606 0xf24293c02301e9 0xcc41a183410dd6 0x156424385cc8ab3) (w 0x17140a583710a32 0xd041a182ed0ba2 0x14620a5c0090662 0xd0c176867b06e2))))) (q (q (q (q (w 0x1752243c3310682 0x15de34e85db0e92 0x83c16382e705de 0xcc41ab850d0b8a) (w 0x1754391869c8b5b 0x17141c582cf06de 0x16fc0c7872a8b7f 0x176c2e885c50662)) (q (w 0x15da0c7c33106ae 0x63c16382e905e2 0xcfc19883570b8a 0x63e29b83310b5a) (w 0x5ac0b482450101 0x91613082270236 0xef436a85d90742 0xb1c16582e505de))) (q (q (w 0x15de1d585cd026e 0x150c056833d092e 0xee42ed45ad8b8a 0x16fe2e885c50bee) (w 0xb941c382450bb1 0x16b419f83790b7e 0x173409b818f0756 0x20fa0c7c0ad0662)) (q (w 0x63c35b83b1098a 0x3840748871093e 0x2dc2e885c50662 0x63e004814b0162) (w 0x171424b82a70b9d 0x150c2f585ce848b 0x19ec12285c50aee 0x2b419e833106b6)))) (q (q (q (w 0x63c0a580b1016e 0x124c1ef42458012 0x4a42b48543865e 0x10423680f3024e) (w 0xb5429684a90716 0xeac2e885c509e2 0xde42e6835b0606 0xc9c187457786d6)) (q (w 0x6c42188089002a 0x41c040844b0a56 0x46c2ea8109020a 0x5ac0b481370232) (w 0xbc42ec8261044e 0x15dc172838705d2 0x1734122833f06f2 0x2c405b80ad0b3e))) (q (q (w 0xa8c33d83ab0296 0x24198818f06b6 0x131416a4245805a 0xeb407980410952) (w 0x17442e28245025a 0xc0c0a580b1016e 0x63c33d833106b6 0x105c3c840098012)) (q (w 0x1eec33d414b8822 0x63e19883410686 0x7ec13c821f0bd9 0x8c015875f0316) (w 0x9161988343031e 0xc3e24181fb0bd9 0x91405c80b70bd2 0xd5c143867b01be)))))) (q (q (q (q (q (w 0xe2a122c0090662 0xc1426042d385a6 0x120e143872b0eca 0x1462262c2a50981) (w 0xa1416c85e90f9a 0x1054106845e8a33 0x3c42438293082e 0xa1416c877c8aef)) (q (w 0xdc416c85190aee 0xd041a182ed050a 0x146612280090662 0xc3a2bbc42909c9) (w 0x17b2187c5e90bba 0x6ec02982a90ba6 0x177416e85170be6 0x2c4187835b0606))) (q (q (w 0xb520ddc3310172 0xedc1dc846100e6 0x240dd8244861f 0xee439f41bb8a32) (w 0x7c40fd82790be6 0x1d7c1b880050bd2 0x74c1a082ed048a 0xd0c01581870316)) (q (w 0x15c0048331016e 0x9e410f40058376 0xd0c015818b000a 0x6ec05b80570ebe) (w 0x4b43af40058662 0xb9c24b418f831e 0x1e7c19f83cf0377 0x136426987bf054a)))) (q (q (q (w 0x3ac438842f0852 0x17a40c780b701d2 0xa1c33d80e101be 0x3d2075c33106ae) (w 0x916149818f825a 0x2e41a083430702 0x37c070828701d6 0x3ae198867b06ae)) (q (w 0xcfc173812d07a9 0x2c416e82d50f3e 0x17742f48559016e 0x3ac1d683b10662) (w 0x156216ec0050012 0xb7417c80b90cca 0x2400280eb0766 0x12441b78030800b))) (q (q (w 0xc62148525091e 0x1c02075c2ed0f39 0xac37c821f04ea 0x176c14980f501d6) (w 0xd041a182ed0b8a 0xcc41ab85c30172 0x2433d80e101be 0x77424140eb800a)) (q (w 0x197a16ec72b0452 0xd6c07880ef0082 0xe2a1e7c4b310e2 0x14b4015821f04a2) (w 0xee416a84f110e2 0x17442e284870bb6 0xcc41a0834305da 0x170c05c80eb06e2))))) (q (q (q (q (w 0x912075c009000a 0x156433d80df01c2 0xd041a182ed01d6 0x170c2e285d10172) (w 0x261988009000a 0x3ae1b2813b08f9 0x8fc15483f308bd 0xe2c122c2cf06de)) (q (w 0x141c287853108fb 0x125c10780a70a06 0xd5c02282ed01ee 0x165a241c67b0662) (w 0x8c015818b03f6 0xfe40bb45198906 0xb540de84e1030a 0x7c4129830508e6))) (q (q (w 0xb7439584610336 0x3dc3b3851906fe 0xcc41ab804505da 0xd041a1859d0cf6) (w 0x217c1a843f98662 0xc1436880230056 0x1ac228cc37f0e56 0x1312296c0cd0462)) (q (w 0x139c2518177048a 0x1dd428a849b09b2 0x61c0e9876703e2 0xc011802b0316) (w 0x11417680f70906 0x146433d833106ae 0xd5c02282ed01ee 0x17ca0bbc67b0662)))) (q (q (q (w 0x38a075c64b01d6 0x129c0714483897a 0x117c28a84fa8947 0x1316167836f0552) (w 0x612075c17701d5 0x1cfa0bbc1d9028e 0x14661bf84c10496 0x90628d82410935)) (q (w 0x146415286c109b2 0x61c0e981f103f6 0xbb4011802b0316 0x14c61b286bc8a37) (w 0xcc41a080eb0685 0x1efa075c00907f2 0x140c28684d709aa 0x142c10743f9841e))) (q (q (w 0x18222d6c4d309af 0x8c411145bf83f6 0x182606685d3848e 0x3ac31ac5bf0cb1) (w 0xc6254803081d7 0xf141bc84950d41 0x20aa32fc3830b36 0xbf418283d304ee)) (q (w 0x1a863b381eb0982 0x1af615281710981 0x1a82168c2d109cd 0xc07146a183e2) (w 0x130e3cf86d10986 0x130a366c65f0b09 0x130e1bd82ed01ee 0x83c1fc87e70a19))))))) (q (q (q (q (q (q (w 0xfe4011840e87f3 0x19d417e83d3025e 0xdec02286a10986 0x19ec198835705da) (w 0x14b433943f981ee 0x1f4c2f6440f8706 0x103c26182fd060a 0x11400486cd07f2)) (q (w 0xfe633d833106ae 0x164c2f4852d0cc1 0x3ac1c183f9081f 0x2419883410686) (w 0x12c39c879a81d7 0x7c013818a87f3 0x1b36118859a8d43 0x1a84251c4a30ee9))) (q (q (w 0x1bae34d80450142 0x2407b87650ece 0xd5c02280eb0142 0x1672377c67b0662) (w 0x199428c47258a5a 0x19cc1c38657054a 0x7ac0fd81f10e4a 0xd5c07b83e10d42)) (q (w 0x105422f473f8662 0x1bbc39f4755882e 0x19ca3abc0eb0012 0x8443ab47598e4a) (w 0xd5c022869a8eaf 0x1dce07b867b0662 0xcfc1ab802907b1 0x2407b83310cf6)))) (q (q (q (w 0x1d5c10883d981d6 0x554127821e8eaf 0x62c13987008efb 0x8c015821d043e) (w 0x1c7605d871c8f3b 0x1e7401847b581ee 0xc61a1877d05da 0x28402280f70dd5)) (q (w 0x2407585e90ece 0x19ec19883570eae 0x1d5e0dc818a8dd7 0x1143cec0f70d35) (w 0x10cc11f86d08f6f 0xc1427a47bb854a 0x1efe247849108ce 0x1f0e3df84d70a49))) (q (q (w 0x1f3602280bb0d35 0x1f4605980bb0ee5 0xd0c17687c306ad 0x1f0e3b283310682) (w 0x1f0c1bf824d05b9 0x5543b9820d0436 0xbb41ab80f702ae 0xb7619883410686)) (q (w 0xc610e820d0061 0x11407b876505ba 0xcc41a0867b06ae 0xd5c02280f70e3a) (w 0x24375867b0662 0x8f418284f685bb 0x1d9422b87010916 0x1dce33a86d08dd7))))) (q (q (q (q (w 0x11a62348239091d 0xe041bd876506a1 0x1f0c18286248f87 0x3dc0ab81550ee6) (w 0xd0c33d8357008a 0xcc41a0838106f6 0x3dc1a080310eca 0xcc41ab80450eca)) (q (w 0x11407b871d0cf6 0x1bbc33d833106ae 0xf4a018c2dd0012 0x55c34d42dd85fa) (w 0x62a312c04501ee 0x82c3db80230946 0x128e0228625043a 0x67e1a0819f0685))) (q (q (w 0xcc41ab84a30685 0x113433646258cf6 0xfb420d84c507e6 0xcc41b7845f0522) (w 0x83a262c1eb02a6 0xbb41c585330a12 0x1bbe41084e68a67 0x9241288533098a)) (q (w 0x87410d815505da 0xd0c3128003041a 0xcc41ab80450682 0x2407586350cf6) (w 0xb3416944c58062 0x7cc0f684e6859b 0xe1c1bf851c83e7 0x14ce126885885a7)))) (q (q (q (w 0x1f32312c2c70ccd 0xd5c07b86678142 0x131400487d08e3b 0x1e76050879c8ee7) (w 0x19ec1988357008a 0x1614298856a8f6f 0xcfc0fc873f0bca 0x243db80290d42)) (q (w 0xcc426280ad0062 0x18942d944c58ee6 0xcc40cf4531858e 0x12a429b85308b67) (w 0x1cfe17784788a63 0x11aa3b9c45708e1 0x1424124827507ca 0x83c10d83d30a06))) (q (q (w 0x83433a82fd060a 0x11425184c30006 0xdec33d833106ae 0x11ae31a833d0702) (w 0xd0a251c3310e39 0x11ae198846b0fa2 0x2ec24b82e70799 0x11ac1a0833f0142)) (q (w 0xcc41ab804501ee 0x11ae00484c50cf6 0x52417e82e70c9d 0xcfc3a683cd0176) (w 0x11423583830682 0x3dc198867b06ae 0x17b2235c4c50012 0x9c0c581fb0eb2)))))) (q (q (q (q (q (w 0xc400483e1003e 0x11ac07584c50706 0xc423583d88063 0x3ae02087048063) (w 0xd6c021803d030d 0x196427a40eb81d6 0xf661a0834305da 0x4c21f0c0bb0da1)) (q (w 0x149413d827d03f2 0x1eca235c155042e 0x1316172877f06ca 0x19140a0865907c2) (w 0xcfc26284f48a13 0x5040e781090a12 0x165c2db86450742 0xf6405683ab0cb2))) (q (q (w 0xc41d983b70772 0xcc400480f70cda 0x13d21ecc66b005a 0xbb42d18451078e) (w 0xd041a183710efa 0xf1e0fd82e30b7e 0xb9c262c2ef08a1 0x21da31ac6d10a13)) (q (w 0x14fa327c4f505e2 0x1a5c01d80fb00de 0x4ec0e78105092e 0x2b407b859d0b82) (w 0x192c01680b30176 0x1c141d0864a8e0b 0x13ca382c3ab0596 0x1c141de85390a12)))) (q (q (q (w 0x14260fd82e301ee 0x193e171836b0c9d 0x193c19f85090ce5 0x14260fd80f70662) (w 0x13162ff84c505a9 0xf2c22882ef0b45 0x3ac0aa82170502 0xb8c2df84c50292)) (q (w 0xeb419883c703f6 0xa0410b80ea8797 0xcfc3cf83c90292 0x7ec17185bf0796) (w 0x9ea1e5c331078e 0x122417785a3049e 0x7ec17187d308a2 0x52423580ea898b))) (q (q (w 0xb9c16a84f70992 0x142419f83b7098a 0xb8c1e383cb0c9e 0x3dc19881fb0b7e) (w 0xf1e1ec80310012 0xf2e1dc83b70da1 0xf6616a82e3084d 0x126425481eb0a96)) (q (w 0x87c0ab877d0aca 0x1102235c21b041a 0x109c0c4854b03d6 0xd6c3e9803d0086) (w 0x1b4418182ff060e 0x115c105847308d6 0x87c10d874b02ae 0x55e23682510efa))))) (q (q (q (q (w 0x11ae107850b09f5 0xd0c1b8838702ad 0x55e19880f70682 0xcf423b82ef092d) (w 0x854075821308ae 0x3dc05980bb0662 0xb4c34d841888ef 0x2ec19880eb093e)) (q (w 0x1d2c262c0f70166 0x8541098477067e 0x84e0ab833108da 0x1f8423c82ef07b1) (w 0x9443a787750cfa 0x10a42aa83310eaa 0x2cc05d80f70292 0x8560ab833d0426))) (q (q (w 0x11940f9842708f1 0x141c1f2855308be 0x100410785030a16 0xd6c01e80430312) (w 0x3dc4048303060e 0x55419e87550176 0x1cfc19880eb042e 0x3ac10b86bf0cfa)) (q (w 0xcc4109833d042a 0x2401883c702ae 0x11e417786d087b3 0x85c1ec83b1075a) (w 0x3dc19e821501d6 0x84c3aa81570176 0xcc40048031078e 0xc0c071835a842b)))) (q (q (q (w 0x3416a84bf07b3 0x2ec07b83310292 0x7ec3e3400d8166 0xef223bc38703d6) (w 0x14e423b827b0a4a 0xdac1c184f709e6 0x9b413e4477870e 0x69426384ff0262)) (q (w 0x13e42a741a589d6 0x1fa422f84c7884e 0x7e40f581a508ca 0xf402181890802) (w 0xc1c1dc835b0fa6 0x3dc23b830305fe 0xe1c1c183310eaa 0x117c263847288ef))) (q (q (w 0x85c23b800c898f 0xdac1c384c502aa 0x84c3aa8215067e 0xf1c018800902ae) (w 0xfd41ad400d8662 0x14e425d80e3077a 0x13dc26f86c109e6 0x9f20abc18701ee)) (q (w 0x8f411d81570792 0xc015802309ca 0x13dc2788503041e 0xd0c176837101ee) (w 0x1b020abc3310682 0x12fc015802309ba 0xfec05380e30d36 0x55c181830706b6)))))))) (q (q (q (q (q (q (q (w 0xcc41a1845b01ee 0x135c269874282af 0x55c003800101d6 0xcc41a0834305da) (w 0x55e00680310012 0x55c0068009081d 0x61e176880882af 0xbfc18387d30cd9)) (q (w 0x3dc44180f7030e 0xdc40ab87550012 0xd041a182ed0062 0x16b405241578662) (w 0xc0c1ad803d0086 0x436881878002 0x19cc39285f28427 0x55c10bc3b3042b))) (q (q (w 0x55e00680310012 0x8f635080f70c69 0x7ec11e864f067d 0xcc42f485ed047b) (w 0x8541dc83b701ee 0xa407b86d0878f 0x8940a980ea87eb 0x1d5411880a30aee)) (q (w 0x2b407b81a30b26 0x103e29685968347 0xf1a046c13b0119 0x16fc11e43c7881e) (w 0xedc07b8331078e 0x23210ac2150772 0x17c42cd86490d9a 0xc400480ad042a)))) (q (q (q (w 0x2410b8157001a 0x6c20abc00d0062 0xb412d41b1805a 0x85e0168256842b) (w 0x78211ec02d0d95 0xb412c41e1805a 0x46016801084af 0x6200ac02d0029)) (q (w 0xb43c34019805a 0x96e01686fa84b3 0x73a1e3c02d0f51 0x11b40ab402d805a) (w 0x1d3433041cf8306 0x11de0de8146881f 0xf9422f823b0949 0x19f423b84cb09a2))) (q (q (w 0x1d341fa837310da 0xa419e8157000a 0x340c380eb000e 0x8ee19881830062) (w 0x28c28183e508bd 0xfd41b9880d041e 0x1407b80310662 0x8ec014818302ae)) (q (w 0x68e0d185e887cb 0x8ec1f2879d0831 0x3401481a30062 0x8ee1988183000a) (w 0xd6c021803d0149 0x3ac40882e10087 0x1e74154835a87cb 0x14f4266851307ca))))) (q (q (q (q (w 0xbbc36a83bd0a72 0xcc411d82c70596 0x55c0068031000a 0x8ee014833d0306) (w 0x13c426883030085 0x2f40d184b5096e 0x10e07b80070002 0x1e741ad830306a1)) (q (w 0x129c1ec43e581ee 0x1b0426c84df09e6 0xf94001801f004e 0x204200fc04301ee) (w 0x12dc075817309a2 0x3419880bd101e 0x5ce0c1800501ee 0xc0c0c3879d06b5))) (q (q (w 0x442ad4187858e 0xb860b882e0858f 0x12bc256849b0a1e 0x62c3ce805b06b6) (w 0x6221ecc0eb030a 0x28402d835b05c2 0x12c425c80bd000e 0x132c269850f0882)) (q (w 0x94c13c83d9028e 0xbbc1ea8479025e 0x3400283f505ce 0x103c01883ad0762) (w 0x60c1c1874f039e 0x1e19887d90052 0x1d3c40b80730981 0x51c0b88184817b)))) (q (q (q (w 0x1dd423c82530936 0x14e429482ef099a 0xc411d83bd1012 0x1c00280f7001a) (w 0x60c19f80290e9e 0x7ac0c242e18662 0xfdc26a84ed08ee 0x205c1ad845f0bee)) (q (w 0xdcc43680a10146 0x8ec17081730596 0x1407b800d0062 0xcfc014874f000e) (w 0xa40c383310306 0xc40028331067e 0x20220c3c183001a 0xcc441e835b0606))) (q (q (w 0x1c00280f7001a 0xe1c0c1803106d6 0x38c12084ba8477 0x1464181835b0483) (w 0x1a840f581f103f6 0xe1c021823b0006 0xc4198818706d6 0x60c00280f7001a)) (q (w 0x174c3a54187800e 0x140c385930bd2 0x2b40c181cf001a 0x1b843c98184830f) (w 0x9a429281f904a6 0x2943a0805b04d6 0xd6c22f83f707e6 0x10c0b9883d0146)))))) (q (q (q (q (q (w 0x1cc00f83b909ee 0xcc400683b708c2 0x61c18784b309aa 0x60c018800501ee) (w 0x7c40fd8518803f 0xcfc00f86a103d6 0x1407b833107ea 0xc41dc83b7000e)) (q (w 0x60c0c3846100e6 0x1d0413986a0800f 0x1c20981a30e96 0x73c00680050662) (w 0x117a003c1870306 0x1bba00fc46f08d6 0x29c00f840102e2 0xc0c183835b0d36))) (q (q (w 0x92c07b82131012 0x7e40d2401f84a6 0x16b40a3404383d6 0x764168405b830a) (w 0x1194021827b00b6 0x1e342394043898e 0x10e02183fb08a6 0x9b427e8505041d)) (q (w 0x6740cd81f104f6 0x1f4c34d80a70086 0xc0c17f830706b6 0x7c07b82131012) (w 0xdc41a18005001a 0xd041c387f30062 0x7e0c18331000e 0x7ac0f881fb0481)))) (q (q (q (w 0x8c28d818b06b6 0x84c3f980030056 0xdc41a083870686 0x3dc018800d000e) (w 0x10e1988183000a 0x10c00f83b90da1 0xdc41a1800501ee 0x1c1a083870062)) (q (w 0x1d2a003c1830662 0x1c2c985e90c12 0x60c0e7800d000a 0x1ae2002c18302ae) (w 0x160a003c3290646 0x1672006c0050012 0xb1a00fc5f30f46 0xa442b04031802a))) (q (q (w 0x4400c852a8087 0x179c05885ea80b7 0x32051c3310b0a 0x6441f740a5845e) (w 0x51e23a841b08ae 0x11e20abc75d03b5 0x1041ad417384a2 0x2c443880f30952)) (q (w 0x8620c3c331025a 0x8c4052418b88ae 0x1400585da814b 0x4020c8c685015a) (w 0x1dc15f41018276 0x92412784ea8347 0x73e0c58474834b 0x84e0b18261044d))))) (q (q (q (q (w 0x65211dc14f0449 0x2e42f6424182f6 0x1fe42ea426d8b2e 0xb2e09987fa858f) (w 0xd0405682d18466 0xcc40c885db003e 0x2dc0c3401f800a 0x6460b18220830f)) (q (w 0x10341f742e184c2 0xf1c037852a86e3 0x4241b283db01f6 0x2521b9c02d020a) (w 0xdac4044095810a 0xf660c38558877b 0x7a028c05101e5 0x32c2a643bd877a))) (q (q (w 0x41c0d843e5817e 0x85408d811900fa 0x6f4265815a87eb 0x115c01584730932) (w 0x37c430821b043e 0xfde00280b901c2 0x6c2207c3651091 0x974235c27104de)) (q (w 0x195c200816f045a 0x11de2e08303060e 0x18642f980a5077a 0x11e600f8383070e) (w 0x106215ac6970569 0x186419883bd07ee 0x94400f83870706 0x8cc15a43bd88f2)))) (q (q (q (w 0xef42ce8141056b 0xe0c32580050bb6 0x1e434c43bd803e 0xf643cf44198d2e) (w 0xbb41a143d98762 0x1ac423b80ad09ea 0x186400f836b0662 0xf6405283bd0ce6)) (q (w 0x11de00f86190b3a 0x87c13c864f0cd9 0x198c011802b01ea 0x7c30c83d9077a) (w 0x17cc19880b90686 0x19b213cc59d08ee 0x92412784c103de 0x1a7c133827d04fe))) (q (q (w 0xb4406580bf0a7e 0xf241c0852d0be6 0x8cc30c836b0762 0x176c1de867304f2) (w 0x192a00fc01f000a 0x32e13c801f0276 0x176c13c801f0569 0xd0a00fc0cb000a)) (q (w 0xcc40c388710a4e 0x61e170859a8197 0x3d41e9804f0411 0xf4409387fa8413) (w 0x67a13cc685015a 0x42401642b58056 0x28401481ba85a3 0x3dc34283cd067e))))))) (q (q (q (q (q (w 0x19ec1988357008a 0xef629685c28377 0x1320afc15f0441 0x1b8a026c17b0112) (w 0x2c2f2417b825e 0xb6082802c8443 0xfda1e4c32f0345 0xf943fd43d984a2)) (q (w 0x11de07387b487ef 0x87c1a1820d0569 0x94423b83310436 0xd0c15a821c88ef) (w 0x126605c87b488f3 0x3dc23b44a5808a 0x87a23bc04501ce 0x5402d42b5856a))) (q (q (w 0xd9411980fe80b7 0x93c41444ad80f2 0x32c3cf44af8056 0x17ca065c12d07a2) (w 0x25a259c5db1112 0x85c1978077010a 0x2c0c8857f0226 0x97c01180f50252)) (q (w 0xd0c1a082ed06fe 0x3842e081370966 0x195c15280cb0c96 0xd5c00285db0be6) (w 0x7c30c867b0662 0x44c17086728227 0x44e00285db0be6 0x192c1b3812d0411)))) (q (q (q (w 0xa441ab82a30676 0xcc42ce80b90686 0x10340d1857e8413 0xa4401180f50252) (w 0x13d41b48007033e 0xd0c1e282ed0546 0x37c05c80050bb6 0xf641048357054a)) (q (w 0x44c19887a30c32 0x7c2ce867b01c2 0xb2c2ed40078cae 0x8d40668007000a) (w 0x44e00285db000e 0x68e10a872f0361 0x19ec00380e70945 0x44e00f81130be6))) (q (q (w 0xd0c02282a50985 0x44c07383310682 0xcc41ab80070cae 0x8cc20c801f0cf6) (w 0x1e00380050bb6 0x207443882fd05a9 0x3a405b83d30c2e 0x8b200fc2870766)) (q (w 0x95c089c17904e2 0x1734046800c8413 0x33400280070766 0xd943e242e1801a) (w 0x4ec1d0802c86cf 0xd9c07d806f0a56 0x1a9c170402d86ca 0x1762170c00d000a))))) (q (q (q (q (w 0x240dd8383077a 0x2320ddc00d000a 0x6ec2e680cd0d4e 0x6ee002800d05c2) (w 0xb8605880b70951 0x14621b3c00b0375 0xdc21b4c7cb087e 0x64412384730836)) (q (w 0xd0c148846102c6 0xdc60038331015a 0x13d21dec2850da1 0x1a1417683b306e2) (w 0xd0c14283b9076e 0xd9c0038331015a 0x10ec24643718376 0x2f436a8525084e))) (q (q (w 0x13dc2a9833d102e 0x64205ec46100e6 0xf662d7865504ae 0x9ac25e82d30d91) (w 0x1d9c230822901c6 0xcc41ab8045050e 0x88220cc0070cf6 0x6ec110c2350202)) (q (w 0x49c24186b68947 0xa1c05084a30ff6 0x19ec1988357008a 0x6ec11a80e706e2) (w 0xf4c17e84c28907 0xd0c11087fb024e 0xd5c02284830d0a 0x39c1b8867b0662)))) (q (w 0x88606681bb046a 0xdfc16a80b710e1 0xa1c23080730832 0xd0c050833f06ae) (w 0xc14003867b0662 0x1c19883570e56 0x833 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,4649124500410815144021),(4,6198651001501764984857),(5,12148088980),(6,6198790622437203173461),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,2576128492271751886428165143453717),(22,5132006769843132862674155619909672),(24,8043708269822869651508),(25,828755250907390085),(26,554003234286264358),(27,108312969494662),(33,738659064540078140),(37,4685981958661636603942),(38,891808944829300871),(40,144128933447737351),(45,981897982156013608),(49,8560118009301034016903),(52,936832844864536709),(54,563003284902903825),(57,563017029469773901),(70,123707407409300),(74,6494042131851214160008),(76,7674638256168252850309),(81,8295951232250067201960379261558788),(82,6826110525332521672789),(85,1212563),(94,21104029996756488310709195602779455509),(97,14295441555),(101,2150175606767665305973203843358743),(105,120960574496901),(117,3837314625581896466439),(123,548888),(128,1013411082570768532),(129,8275537589216073184804686313168962),(137,12349464745),(159,37783101318059662709923844),(163,70124929224335269256724533),(164,15089819494550180372486),(165,8389484597),(166,121504558719036),(168,95668787273862),(171,88859885128367218314510359),(173,1315075283132653572),(174,314470321470415540720478142508),(175,103366241132713),(176,828761848581095557),(179,101167217877125),(182,810742502202318980),(185,68726725247029),(186,1324083581899038726),(187,5922721114836959459402475278508036),(189,62128917299217),(191,104465954103431),(192,138554371571884),(195,815244451488170008),(197,67623992074276),(198,32038674249289998237212676),(199,53327991832584),(200,12617949353),(201,8560081976655523119113),(207,25692699230087530059710468),(209,76472675441738631538278548),(210,1819512527668027438),(213,468430992672546863),(214,14942367147398458343440),(215,563017030140862524),(216,102266259734690),(221,448185073570320978517477204020),(228,101167217877140),(231,563000534983155748),(232,16913375373),(237,88859885128367218314510342),(240,105015844151461),(242,7969952820925654245509),(243,1071953480082833553),(249,14610330271413866733609),(250,32988368994321),(254,4169432557562009690129),(259,97318457409577),(260,9334903782793823985826),(263,178125984538628),(265,139100369002644),(266,139100905914530),(267,103915996954786),(272,448180540098497423658072055860),(276,69827377741886),(285,101167217795220),(286,138554036027588),(287,69826371084375),(288,70124486727690471777304711),(289,1013431972284997774),(290,6612379995671306050116424070217734),(299,1139514621721690274),(300,959367887847800994),(301,1139531664823066786),(302,12349513901),(303,1182079707477549035912689670677829907248103428),(306,53330475032593),(310,810731503327289365),(316,455613017218039246647708016725),(321,80273342496835),(326,887298196832829572),(327,13826056326),(329,2804215883863232159750),(330,1468220762757849094),(331,139102718173389),(334,572025878663061566),(340,1468229558850871302),(341,13503521126143398363182),(343,1639378441600868428),(346,1724207859333240417215798782869510),(353,18777597050402363529304283675741339692),(355,8301755493232250060840),(356,981901280825409620),(357,101166412406932),(358,1567320847227289693),(360,67103500542381740973564052),(361,119688268305299409180672066),(362,15053020595190753755202),(363,923326993851793540),(364,391835709247488007),(365,932334193106534532),(366,436900846203625504),(367,986377388634980484),(368,15089819494548301324294),(369,508963938873499696),(378,15570935972),(380,5704802357),(390,1008915730689949838),(391,1010197460063806521014512951362),(396,436899746557460497),(400,62126567923729),(424,262474119257666047147430658054),(435,448179028941222905371603673140),(436,11602063193991935350354824029458288668930145239084),(440,448170868138529172266330791988),(441,4564091872696187468714668601802792),(442,123160269275291),(443,123709958086810),(474,122408425186410819356295234),(478,3911115110478942609412),(483,123709689569415),(484,8560302668982196183185),(485,314468810017979606455976214532),(487,1012661249297580970707716833284),(491,436895896656093206),(492,815247201408090214),(496,2150158272886700134585768392171541),(498,1008890439170834528),(506,76472675441733133845823633),(507,67706635061434667123130464),(508,6788973838407178182750),(519,8302034753243592204433),(524,309521583738566580927873065028),(529,1639378441399271468),(530,1639378441600868396),(531,1639371844329504812),(532,1823994134176776196),(535,1769950938648330244),(544,1751958533056086060),(546,4686036006805369921598),(564,69825297096763),(565,12819202210),(571,46246024678137894910992407),(572,210474592093025682629977063430),(573,62126568210473),(574,3880773413854803019972561787611271158955393030),(578,954847243642388564),(579,32039744336098752479805460),(587,2804215883863232135172),(588,382835106928304134),(589,1769972931565568044),(590,1886474563802689492889026456379398),(591,1787965337157812228),(592,414377898519330836),(594,382845004546236437),(595,3318039),(596,1842008532686258180),(597,1044925279208357908),(598,123706400833689),(599,170855674948147609082993459206),(600,3318025),(608,262470492037476332793191841836),(609,2150175606465360032563103698968582),(612,3350817),(614,3219749),(615,3252517),(618,3350821),(621,32038674249289998237229062),(622,3285287),(624,3350823),(625,103366442524841),(627,1783483730447679532),(628,1751932144374407186),(629,1819512527466643500),(630,1842030525603495980),(633,14499618272979467206722),(634,307041169819187842248950251586),(635,14942340130748496445506),(640,80273342496875),(643,3252549),(645,3318085),(648,3252551),(650,3318087),(654,14610298737421724516418),(655,3285329),(656,3318097),(657,3318109),(658,1819524075560099884),(659,310765968152494085),(661,756685010740740136),(662,16980025497),(663,954843394345042004),(664,2515256501033049214241853774282756),(665,68723436593188),(666,1134987379439861884),(671,80273342496894),(672,80273342496880),(673,9298172445126328320145),(674,80273342496854),(675,80273342496870),(676,684627416702812184),(678,1008886589873487968),(680,4685936918815998386255),(685,810728206269186100),(687,54429382639636),(689,891803995416363143),(690,2150098844208105591415721020260358),(691,119860593524856),(694,101167217844372),(699,19949416080169151068422148),(707,15053034108739421585474),(708,98964570234932),(714,314468810091802611547632033836),(721,37480722203628425615786028),(726,161083554308100),(729,26297272820359286904373252),(730,4685909891720273322016),(732,53330340872217),(735,62129588469801),(739,103366442524805),(751,382843355748802580),(757,1012666085185398941849200246788),(765,69825498669118),(767,123314603042287727034376258),(769,7822234720708013883476),(771,122106193749526507837579308),(773,3173137230899041058820),(775,657600871001948200),(777,80273342496888),(779,572010485097603104),(781,617050326775963684),(786,1567320846489067599),(801,1801498680323637266),(813,572025877991931983),(815,6678405955158773768216),(819,25692293401736050794225685),(826,463924093772251215),(827,98531217857769513719308294),(828,382835107532316694),(829,51682885672982),(831,382838957635182617),(832,572024230469492798),(833,51682885394454),(834,50583374045204),(835,1013428675763445896),(836,119307280253012),(837,119305065463832),(838,12950091770787864870978),(839,119307280056404),(840,4464621033075656753200),(841,119307280056406),(842,572017632124526614),(846,30830486412040401280090116),(847,104465954054279),(848,468400752277233669),(849,117110337872036),(850,84122639433780),(851,101715093651496),(852,1841985443277717510),(853,999903582626250897),(854,101715094102056),(855,47834460618772),(856,139100570427540),(857,104465954103465),(858,1044936279962443912),(861,14497259668),(862,144296839210555928168030771995941166981159),(863,69827377725500),(865,15571001508),(866,2271904730338006202848682145497134),(867,572010484829143110),(868,170161456337568176345753891790966115942406),(871,53330475089945),(872,32039854985043497856811012),(873,103366442524819),(874,69827377856604),(875,572010485164728345),(876,382851601616109593),(877,563003283896442905),(878,68723033899040),(879,4612194978515151822873),(880,68727664943149),(881,508960090515308561),(882,122058542899360),(883,572010484829167686),(884,563003285439946777),(885,2576098779594782961553203148513298),(886,277331515939624790701357154348),(888,67623992074260),(889,563009333223923732),(890,563000536661000252),(891,936845489248239752),(892,382835108740366361),(894,139103791653037),(895,108307600261140),(896,69825297104947),(897,414379000178581529),(899,62126433837088),(900,238708374114467845),(901,563000534983155732),(902,15101296853),(903,1745043),(904,990912327162527892),(905,810742502202318997),(906,563017031214342189),(907,32988100558865),(908,508960090381090833),(909,12147957893),(910,232759024658543926704322306069),(911,4058752127208035762198),(912,7674633757517434462344),(913,572024230469492830),(915,38387564232378275183771710),(916,9445746396616225038496),(917,69827377872990),(918,12752224443),(920,13154680941),(921,69827377856572),(922,116556756279380),(923,12349390911),(924,12348547111),(925,4685981960860727042096),(926,122058140147872),(928,69827377872958),(930,572019282063188035),(931,508960090381459488),(932,4685981960860727042128),(933,16912310332),(936,4169432591651031081001),(937,69827176046639),(939,4021858607171692167176),(941,32038858743756181790359570),(942,468430992672219143),(943,382828510462550021),(944,3837386691975785865248),(945,1513271053555212304),(946,8523702366),(947,8523595835),(948,140754468700269),(949,572024229395554336),(950,69827377455136),(951,76170185763930494244798588),(952,120960574849205),(953,68726725247027),(954,1819512527466668073),(955,69822209974304),(956,119860593524822),(957,4649056922773817245740),(958,29140078370836),(959,119860593524848),(960,68722698330144),(961,972894630655205523),(962,140754468380765),(964,117110606307492),(965,1468220762757849127),(967,468430992672694351),(968,68727664902197),(970,572025878663045180),(971,1153045214162182304),(972,572025879736934494),(973,572019281996005438),(975,123314344747336099095494722),(976,123709823819924),(977,414377900465627161),(978,4685981953163004616783),(979,97318054715526),(981,68725986992195),(982,14765695124),(983,1013423728363954336),(984,69825498636355),(986,3136185196506557620230),(988,563017029805056045),(989,21103786607845173499537319535644786692),(990,129757943079076),(991,21104009714348698306058638328865505342),(992,8302007727800557535380),(996,15101239444),(997,572025879736934462),(999,8302025743848535875744),(1001,508967238012370985),(1002,6308945987),(1003,123153825849411),(1005,62128917037073),(1007,828750302635262097),(1008,563000534513369133),(1009,1468229559052197894),(1010,184665178586120209),(1013,1004372544080191591),(1014,4686036006804967399511),(1015,572025879535558743),(1016,101165338624136),(1017,563003285574426644),(1019,1745049),(1020,1013402835629580436),(1021,828755250907390100),(1022,2515281262251981731508037960171586),(1023,140754468643004),(1024,140754468642997),(1025,9445746396616224669841),(1026,423386199231766547),(1027,8560118005452407775367),(1033,139104060448956),(1034,2515298598550982996049172416266306),(1036,32988368936977),(1037,2576128491667288936085707345477676),(1038,53332622811168),(1039,69827377725493),(1041,12876304794493026664514),(1042,262463237744553761983627837444),(1043,19948751844240868136501252),(1046,572010485164728352),(1047,436899197473169440),(1048,1008926177124515936),(1049,495453140528029734),(1050,262472305979671137239970709570),(1051,163426221028544491710826299398),(1052,4686022496006420889679),(1056,13503521126143398363185),(1057,382835107062530056),(1058,21104030009139818081447655068085469228),(1060,8302034753247350358161),(1061,20771479616327491572077834781940203566),(1062,4169459613798484017169),(1063,828750302635163781),(1065,123707407540377),(1066,90713736257556),(1067,572010485164728400),(1069,68725584339012),(1070,1643872141999194156),(1073,8523726907),(1074,307041169819187842248950194242),(1075,4612235519711716900941),(1078,68726725271643),(1079,1010196855158174857030877593632),(1080,15089828501747556081668),(1081,68726724976693),(1085,2150158270771006118243477641109550),(1086,1010193228122421062065237540896),(1087,108307734503444),(1091,9445746397716004733073),(1092,12148088853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610652,get4 s2610652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c1b3c0ad06cd 0xcf436444838662 0x29c37544a38142 0xdfc1a883f308be) (w 0x9ac18284a30d0a 0x1184114872b00e6 0xd5c02282870ece 0x29e003867b0662)) (q (w 0x16bc1ec825b0d65 0xabc0e0425b8caa 0x117c274875b0a96 0x119c11f872307e6) (w 0x13d4135827504ee 0xa940c380f50f7e 0x8c015802504b6 0xde414387670662))) (q (q (w 0x14dc23e402585da 0x1d9c25485770a2e 0xcc41ab8045050e 0xd5c01281ba830f) (w 0xbb40c382210662 0x19ec05383670d0a 0x96241800706e2 0xa94391846709e9)) (q (w 0x9605280248377 0x37c2c887bb0b2d 0xd5c14380250006 0xdc4110867b0662) (w 0x1c1b3868505da 0x63c32f40258906 0x197c06f85b30046 0x120c1b38685004a)))) (q (q (q (w 0xd5c02282870442 0x961b8867b0662 0xc3a0c7c6a70201 0x161405b85dd0146) (w 0x7062c4844a8147 0x13d417882e90bda 0xcfc056818f0146 0x170c2ee83310686)) (q (w 0x17941dc83b7000a 0x28e01280070766 0x142e186a710a5 0x9400383b30bca) (w 0x4a42a1856a831f 0xde4011813701ea 0xc3c05e8685079e 0xeac2ee833108da))) (q (q (w 0x63c2c283b30bca 0x141db83b90146 0x15aa05ec025000e 0xbbc0e0418f8792) (w 0xee42ee86d105ce 0x17b40038025076e 0x70601280a30052 0x2f40e088650d09)) (q (w 0xecc1db83b90146 0x28e01285dd000e 0x17942a886a90f3d 0x39c35381010bce) (w 0x11400285c30bba 0xd0c05080ad06ae 0xcc4003833f0cf6 0x17b205ec0250146))))) (q (q (q (q (w 0xbc417481c18e92 0x189434e824504be 0xb842bb85170a6e 0x2f42c2801f016e) (w 0xd0c19f84190142 0x1143b380250bba 0x28c33d833106ae 0x9e42f240a1800e)) (q (w 0x170c056833d0202 0xc4440a40bd800a 0x17b42c482bd047e 0x88603c85dd06ca) (w 0xbb411084c30bc9 0x179c15280bd0d0a 0x11415180e70d4e 0xd5c05382910cf6))) (q (q (w 0x142e180070662 0x2f605180a1004a 0x3d4094840d031d 0xa8c2f281870046) (w 0x170c19883570522 0x61e176833d01be 0xd5c065812d05b9 0xbbc0e040cb8662)) (q (w 0x14c4107869d05ce 0xd0401482e10a1a 0x161406f80cb030e 0x11405080a7017a) (w 0xcc4051867b06ae 0x1401285dd000e 0xa609987f8804b 0x1e41a180ad0fe1)))) (q (q (q (w 0x862050c2330662 0x111c13d40a3837a 0x11cc38a8525091a 0x9ea053c46104a2) (w 0x165a05ec48d1082 0xedc1dc84f7014e 0x1c01280b905f2 0x28419883870686)) (q (w 0x63e05c8596830f 0x70622584330b21 0x13d417882e9031e 0xcc417c83430172) (w 0xee41db83b3004a 0xcfc0508187000e 0xde41b940a18662 0x4ec1a1833f015a))) (q (q (w 0x2842cf800d0b9a 0xecc1d580050662 0x1b940d840a1800e 0xda405e418788d6) (w 0x6cc12880a7091a 0x6ce09d84ac817b 0x11aa110c75304f5 0x1a1434f8267017a)) (q (w 0x155c3fd80ad07ca 0x1cc27984f70266 0xee41db802508c2 0x16ac11980a1050a) (w 0x2f600383b30366 0xa141dc83b710c9 0xb2a122c0070766 0x914342825b815a)))))) (q (q (q (q (q (w 0x2f60508233017a 0x87c0de802b02b5 0xcf412fc25108e6 0xa1418784d504f3) (w 0x1c01280a108c2 0x4fc2cb42af800a 0x1e8c34286d50176 0x2841dc83b7055e)) (q (w 0xcc40128007017a 0x4fc12280a0827f 0x28414283ca827f 0x1c09f86850176) (w 0xbbc0e042af804a 0x1a140c782af05ce 0x4fc3d180070142 0x2f605e8331004a))) (q (q (w 0x135413c83e10681 0xcc42308073061e 0xa141dc83b7004a 0x1ce00280070142) (w 0x9141a080ad0059 0x173409d80730bb2 0x28405e859f001a 0x1419883ab0766)) (q (w 0x127c169402d800e 0xd0c19f80b30176 0xb4c267825e80e7 0xc140398461067a) (w 0xbe41ab80450e56 0x2ec41240738662 0xd043dc84690166 0x1140ee80730d7e)))) (q (q (q (w 0xbe433d83570e56 0x1419884610452 0x1ce0168025000e 0xd0c1ab80b90ccd) (w 0x9419882f90cf6 0x9d410f40a1805a 0xa4c0cf80f50056 0xcf4142833101be)) (q (w 0x165c05ec04505da 0xf1417682850f7e 0x63e31282a8827f 0x136c28a85230096) (w 0x2f424e824f0a4a 0x1d9c3df813f04d6 0xa140128007000a 0xd5c02283c505da))) (q (q (w 0x1cc016867b0662 0x18fa09fc1b30142 0x57424841c187a6 0x93c24e42458a4a) (w 0xbb414284f7048a 0x4cc34f83f6848b 0x8cc1bd87bf04ce 0x114152824484bf)) (q (w 0x86c13a81c0848b 0xc14245849108ae 0x97c122835105fa 0xbb419e82850ece) (w 0x7820e0c04501ce 0x201c03181e184de 0x7041ab40638d3e 0x9400383310cf6))))) (q (q (q (q (w 0x4fc0508073005a 0x163c05e87be8383 0x127205ec2ed050a 0xc141e9849104ea) (w 0x916122835105fa 0x1d9c05e837b0196 0xd5c02282ed050a 0x94039867b0662)) (q (w 0xb4050813f0382 0x1d9c1224073800e 0x1141bd82ed050a 0xb438e867a817b) (w 0x1cc19883410f46 0x1ed41a14073804a 0x1454291818e8197 0x93c2ea85250376))) (q (q (w 0x32c17687bf093a 0x24012800708ee 0xd5c022800d0b8a 0xf14016867b0662) (w 0xd02006c073000a 0x9400680cb8f6a 0xcc41ab80450012 0x3601680730cf6)) (q (w 0x2400380bd0141 0x1734016867b06ae 0x1cc0128331001a 0x2401280cb000a) (w 0x19ec1988357008a 0x1932003c02d00e6 0x13740ba800987fa 0x105420981a10c86)))) (q (q (q (w 0x140406b8160801b 0xa9c3264025813e 0x9400680e106b6 0x190434f88530b26) (w 0x122c24683b304ce 0x174420984170662 0x1c2f480a5000a 0x104c0b78008801b)) (q (w 0x343324009882a 0x334080400d800e 0x199439b848c804b 0x260048413082e) (w 0x1a016c3b30cc9 0x122c33240098012 0xf3c29b82cc80e7 0x27e30280f10046))) (q (q (w 0x27c1aa83fb0c99 0x2e41a187a30826 0x243c886ad0b26 0x3400284150662) (w 0xb40038411082e 0x104c20b8073000e 0x74401c4005800e 0x260ff884c800f)) (q (w 0xcc433d801f06ad 0x11ac10b815e801b 0x142dd822d04e2 0x31406b861302fa) (w 0x20b200fc0050016 0xe6096802d8706 0x7e002801f0bdd 0x16ec33782090321))))))) (q (q (q (q (q (q (w 0x7c11785ee80e7 0xcb42b3401f800a 0xf042b3409f864e 0x77c12b84e28143) (w 0x58c35a81950332 0x2f60338240814b 0x62065c41d1095 0x159a080c391073e)) (q (w 0xc04226413f8212 0x404018415f88a2 0x9ac11040318722 0x63e378879082c3) (w 0x504163419984a2 0xfba0d0c0ad04da 0x1c2068165053e 0x177a003c165053e))) (q (q (w 0xe0c40f41658056 0x1e03880068383 0x8261c3837f0981 0x1c62110c85d084d) (w 0x214c32342418256 0x142cc80050466 0x9443ca8670848b 0x97e33b83cc84af)) (q (w 0x1433782570489 0x106c3c84245803e 0x87c0a984aa84df 0xcc400f80b904a2) (w 0x7fc1404279881a 0x9e4337429f8252 0x184a122c005048a 0x1fec01980bf00c6)))) (q (q (q (w 0x1420680338266 0x9e61c086d080c7 0x11e41a183410006 0x140318598854b) (w 0xabe043809a80c7 0x86c10e824f02b5 0xb2e1688566858f 0x21f213cc00104f1)) (q (w 0x93c13a84ed105e 0x16641198062859b 0x21941a04063800a 0x11b419882d18686) (w 0x7c03180b90c22 0x91433883b70772 0x12bc37c4245800a 0x19c2169c0b90436))) (q (q (w 0x91600282450766 0xe2c21c85230c0d 0xb4c1a142dd90ca 0x7c05c81830662) (w 0x18c07080df0c22 0x1c8c329401f800a 0x19a433d801f08ae 0x7e00282450ce2)) (q (w 0x3d407080df0525 0xd0c1a082ed0c22 0x18e19880b9025a 0xf5a122c2b50bbd) (w 0xa9c38f406380c6 0x4ac3f2429381c2 0x67e3af819e8257 0xad60e581c30ded))))) (q (q (q (q (w 0x184a169c06f109d 0x52428b406580ca 0x526198834104be 0x97e2e7840b0ca1) (w 0x125a170c0790d69 0x37c173c6af0a4e 0x1bc03242e981c2 0x1be39681b080cb)) (q (w 0x123c245826902b9 0xbbe3be856482bb 0xf4a180c325012d 0x4a407a430f862a) (w 0x11ac037431580b2 0xd0a037c481085a 0x9e6152834104f2 0x19ea152c1550431))) (q (q (w 0xedc168433f81be 0xa9c1ab42d18772 0xcc43da835886cf 0xda61b383b30172) (w 0xbe41d9826b0599 0xbac2d142cd8492 0x14e02980f286e3 0x11fa079c1bf0899)) (q (w 0xdc43e94373842a 0xe2e244844e86e3 0xb0a1e4c1ef0349 0x1fc17d42c3886a) (w 0x10ac14c83a90656 0x9ac16682ee8533 0xecc32983670f36 0x19a4308865d0662)))) (q (q (q (w 0x11b419882d0859b 0xbb40dd835685df 0xcc417783430682 0x1974166865308da) (w 0x19c42f785d70c22 0xda432941bb8cd2 0x6ec33883310766 0x186c07d42cd8bde)) (q (w 0xbbe05c8599015a 0xf6c19483230595 0x50417742cb8756 0x1e6a177c0b90b32) (w 0xb2c1b384290a4a 0x194c20382ef02aa 0x191c34583a10282 0x2ec0598599059a))) (q (q (w 0x19c40dd80ad0172 0x16ec308865d0662 0x175c33481fb0bde 0x6ee06784848167) (w 0x92165c40b0b7d 0x5142074025846a 0x8d6202873a828b 0x1ca166c28706a1)) (q (w 0x10440654073845e 0xb0e20982c28197 0x1e92177c2870d79 0x85403742fb85fe) (w 0xd4609d879680df 0x18e2cc80630c8d 0x4fa050c3bf0141 0x28409281230116)))))) (q (q (q (q (q (w 0x1bc13888130856 0x16ec12383a1026e 0x19ec19f80e1048a 0x19c416886110662) (w 0xf14308833108da 0x17bc2cc80630cba 0x7c201803280c7 0x18c05982330cba)) (q (w 0x12543c283d0803f 0xecc00f8599025a 0x7a019c6710c8e 0xce01980638a5a) (w 0x61a045c0df033d 0xfb2091c46b0d56 0x5a421686fd0566 0x2841ed85bb0246))) (q (q (w 0x4fe1d0832f0532 0x61e09381290af6 0x10cc14983310115 0x61c32980ef080e) (w 0x184423680730bae 0x19a40198671003e 0x166200fc0630b32 0xecc32e801f001a)) (q (w 0x3429680b2801b 0xc02006c6470ce2 0x4dc1ef4033810e 0x1ce19383de80c7) (w 0x4fc040842b1025 0x4dc08d813704c2 0x5a40b582610742 0x7c0568261044e)))) (q (q (q (w 0x8cc006c0b3001a 0x7c2f780b90b32 0x2e412d85988103 0x3400f85ef0102) (w 0x204117800c8103 0x3400f80ad0ada 0x102431f400d8102 0x1752040c5cd003f)) (q (w 0x1bc2045c4050812 0x122c248849904ea 0x11417e830507a6 0xcc41d983590d8e) (w 0xe041bd82cc8167 0xcc41ac80450292 0xcc41d986c70166 0x115c24c8278827f))) (q (q (w 0x1141f8823f0916 0xecc36380b30cf6 0x4fa059c0050662 0x1f3a09fc3b30eca) (w 0x22c12f41498646 0x340b5c00502d3 0xb741db8700830f 0x4fe09f8656833f)) (q (w 0x101432c80b30cd9 0xba2059c005027e 0x19342c88487025a 0xcc41a082ed050a) (w 0x4b4293413f8d5e 0x19d432c8597077a 0x141bd813f080a 0x1abc198834105da))))) (q (q (q (q (w 0x101431f413f801a 0x1409f825b8c8a 0x2e42c8413f801a 0x4fc13684050bce) (w 0x2ca09fc00d000a 0x2ce00680e701ee 0x97e2f684050bcd 0x3409f80050166)) (q (w 0x4fe20286448167 0x3400280b304b5 0x9d416887008167 0x11e417382450cda) (w 0x11b424380e101be 0xd0417682f9078a 0x96e32c86af0662 0x61c12d81b30b2d))) (q (q (w 0x34002825f0166 0x9d4127819e84b7 0x11e417382450cae 0x11b424380e101be) (w 0xd0417682f9078a 0x101432686af0662 0x16420cfc00d000a 0x96c202819f0366)) (q (w 0x1412f80b3030e 0xa42c8419f801a 0x2b405c81a1080a 0x34002825f033e) (w 0xa605981870306 0x1bfc059c16307d5 0xa40c384030662 0xa4444800d000a)))) (q (q (q (w 0x83410e400d830e 0x1f8c1b683568053 0xd620c3c51509ee 0x61c1b6819f81c2) (w 0x686189818789ee 0x189a0d9c32707b5 0x16d41e94245801a 0x9b620d848084b7)) (q (w 0x9fa13cc1eb0eed 0xa16292827d0792 0x492159c35f1005 0x26a166c3c1010e) (w 0xb4604381250616 0x64a16ec1350e41 0x64e14080f503d2 0x64a173c1f70a49))) (q (q (w 0xb9c140419390aa 0x66c0d242e984fa 0x86a0cdc28505d2 0x6d414042858416) (w 0x66a174c24f043e 0x4b440e87650342 0xecc36b83d30766 0x41429741a1825a)) (q (w 0x46608c811b00f6 0x1dd2029c0e100a5 0x46e140827d04d2 0xbb61db833706b1) (w 0x15a2180c13507e9 0x25a182c1fb03fe 0x132409843278106 0xcc61c983488263)))))))) (q (q (q (q (q (q (q (w 0x49219fc45906ad 0x214168811f06ea 0xfb4389834e824b 0xa5e1b1829685a3) (w 0x33c1b3c3630695 0x33c1d3836686d3 0xdb611f84f686cf 0x207429285b50359)) (q (w 0x7c40fc827d07a6 0x196412383b30502 0x17c2a041ad8baa 0xf0c1858069012e) (w 0x1c3c08f8109021a 0xdcc042812308d6 0x165c2bc83a704c6 0x6b4093812d025e))) (q (q (w 0x16a086c5b70cda 0xcc429582bd055a 0x30c0698075052e 0xde4188829b06c6) (w 0xa0418283d107a6 0x16e12383b30e0e 0x7dc025826909b5 0x10cc13e829303de)) (q (w 0x170c0d082810116 0x160c1d985d10b8a 0x176c02d88010e0e 0x16e08682470e0e) (w 0x1672045c3670b05 0x1642061c12d06ce 0xd9c400823707f2 0x22c20580c30766)))) (q (q (q (w 0x1ffc086805b025a 0x8d2045c64b00b7 0x22c31f80c38ed2 0x16c2e6864503f6) (w 0x8d431f405b874e 0x34e411838c8117 0x21c202fc05f01f1 0x15c384410d80ae)) (q (w 0x98e3b28664835b 0x96a165c2cb0cb1 0x83407143058766 0x16e24a805a81c7) (w 0x10cc11f4375878a 0x6940fa876286f7 0x12fc253849b0a3e 0x103416241f58976))) (q (q (w 0xb1614d836300f2 0x34a013c02702b5 0x12a21c6c44b05e2 0xaba1c9c0b5015e) (w 0x36c10942af864a 0xc961c683d48427 0xafe206829b057d 0x1140fa80e308bd)) (q (w 0xd641ab826b07e6 0xcdc1b785fb047e 0xf441e980f70ffa 0x38e3b3825b103a) (w 0x38c0cd843306d9 0x164440e859d04b6 0x164c07b800d08da 0x103405240e386ce))))) (q (q (q (q (w 0x16141098374814b 0x292071c36701c6 0xd4c1fd40a580ee 0xecc2ce41f588b2) (w 0x38e1b380e30427 0x12543cd82770185 0xf142c8859d0b2e 0x84c1b380e3074e)) (q (w 0x1c42a040c386ce 0xa8c38782bf00ce 0x1d843fe40e38622 0xdd2109c459066e) (w 0xdca071c3d301c6 0x15fc03b81350e42 0x1ff41b787230b82 0xd5c071831d092a))) (q (q (w 0x3423682130cea 0x20743ea8375078a 0xf441bc83d30622 0x1c8403740e384c6) (w 0x8fc13582aa8427 0x61c2ae87fd0bf6 0x179c32b83050342 0xf4440e80e30c9a)) (q (w 0x3423687d507a6 0x157c0ab40e38186 0x3d41aa88710042 0xec4069415781de) (w 0xec41924187875a 0x13840ab41a1875a 0x2d405785ea82af 0x17fc0d0415782ae)))) (q (q (q (w 0x55e0fa8157075a 0x68607183b30cd9 0x112427b81a50501 0x5e40f341f5862e) (w 0x7a40ff806f0afe 0xde40c382f108a2 0x55c21885c107aa 0x340c1866508da)) (q (w 0x55c21b81f50766 0x60c006846d0cca 0xeb41d883b306ea 0x17cc0d080c301c6) (w 0x195c07183b30c32 0x1b0a071c0e30766 0x38c0b18157881a 0x30e061812d06ea))) (q (q (w 0xcdc11f83f10d8d 0x1644202859681c7 0xa3c14b8014830f 0xb1419882c10612) (w 0x61c14d836300f2 0x207406941a18806 0x53c0ab40d387a2 0x64c123847e83cf)) (q (w 0x5e409687ad015a 0x79c1e2849506e6 0xa6c059825f074e 0xdd406184030342) (w 0x30e1cd870c8167 0x16a0bcc45b0355 0x30c31f405b8186 0x6860fb82348327)))))) (q (q (q (q (q (w 0x6ae05780b50851 0x79e07082a706b9 0x18320f4c3391009 0x108411a41f58e8a) (w 0x136c26c81f709e6 0x10341f3425b82ea 0x15cc03b82dc84c7 0x8d422581ff0622)) (q (w 0x98c20d86450866 0xe9c325829b00de 0x2cc09f80b30b56 0x8d202dc05b0186) (w 0x28e0fb824f0146 0x16e02d80b30325 0x1c5a059c0db0f59 0xf040d94193825e))) (q (q (w 0x1e3c17f833e8367 0xa3e202862684c7 0x178a14bc13d110d 0x14ba151c5e1001a) (w 0x1232155c05b001a 0x3416442bf806a 0x95415242c18ef2 0xb161be82d4854b)) (q (w 0xb2627685550845 0x84412386a50445 0xbfe128827a85bb 0xc2635f83b90b0d) (w 0x54c22b826f07dd 0x9be128821f0436 0xc96006805b0c3d 0xcc623a837906d1)))) (q (q (q (w 0xa8e2f1805b0545 0x9442d086a5044d 0x20d219cc14f048e 0x1a341dd433f85e2) (w 0xb8611982e086a7 0x156c10d84570661 0x3c00b80ad01aa 0xce41b186bb0026)) (q (w 0x16f420180050a5e 0x4c00780170556 0x3540a786c281ab 0x1024170859e8663) (w 0x16bc19885a7000a 0x15142c085bb01aa 0x3560098017001e 0x1ca2170c3350681))) (q (q (w 0x1e242d043318732 0x6040a782f48673 0x53c35142f587d2 0x53c0d482f486ab) (w 0x1304439833885eb 0x11cc2388247070a 0xce62d885a5029e 0x3c30982ab0a89)) (q (w 0xfea1aec013002e 0x1eb21b3c3fd0f16 0xa6c1f6818105ee 0x6a405c852f05ef) (w 0x53c009800f002e 0x6a417b4369815a 0x10c37a42f7829e 0x91c17b85a70706))))) (q (q (q (q (w 0x3541b485a1044e 0xd742de814f015a 0xa4439884708087 0xe0c1a0834508aa) (w 0x36c17b4369829e 0xd742de83690a5e 0x10c0098017001e 0x115c237821a85ef)) (q (w 0xc4c0f6833886d3 0x1c54161844b089a 0x21cc0b9837d06d2 0xfb420d818105ca) (w 0xa6c2a3852b0806 0x53c0d481570d86 0x10c1ae85bd0b4a 0x5c00782f70ab6))) (q (q (w 0x7cc17141a98026 0xc4c283852b079a 0xef41078403081a 0xccc148802b07de) (w 0x53c2508341068a 0x106c385824d0b62 0x169c1c186f3083a 0x10c17b855b0352)) (q (w 0x16f40098017001e 0xe741ee404386ba 0x6a620182f4829f 0x1f220f6c38f07b9) (w 0x6a4002852f01b6 0x10c2d585a90556 0x4c00b800f0c26 0xcdc1db819e8353)))) (q (q (q (w 0x2e405783890852 0xaca0cfc523016a 0x16ac09e83790926 0x170435f829f0036) (w 0x16f406a82510086 0x184c0d4855b0556 0x7ce0098017001e 0x141d584430e55)) (q (w 0xde40f985a7052e 0x124c23086bf08e6 0x94414f801b0b82 0x156c02185ab01aa) (w 0x184c15585bd0352 0x10e0098017001e 0x151201fc03f01e1 0x5c00780130086))) (q (q (w 0x2c405b8428801f 0x14bc0dd86ba802f 0xb6c3bc840b000a 0x10e00782df05ae) (w 0x14bc058c39d0e19 0x1de4309840b000a 0x3c16f82d705b6 0x14bc1b180428353)) (q (w 0x1de4309840b000a 0x3c16f82d705b6 0x14bc14683488087 0xb6c3bc840b000a) (w 0x6ee00782df05ae 0x1de415581730a69 0x3c16f82d705b6 0x54c128821e83e7))))))) (q (q (q (q (q (q (w 0x2b40f9841b07da 0xde414682ab0a6a 0xb6c3bc86130376 0x1aec00782df05ae) (w 0xb6c3bc80050a5e 0x102c00782df05ae 0x1d442a341bb8c26 0x2bc075849f09ce)) (q (w 0x8742298455016a 0xde43b984710fc2 0x10c2a482830a02 0xaac29a840b10e6) (w 0xb7c16b82db0ef2 0x14bc3d68613001e 0x184c2058779000a 0x3c16b82db05be))) (q (q (w 0x90437b801a81d7 0xaec0c081d1038e 0x1b0c1f68379056e 0xaac14681530f5a) (w 0x1429781a91062 0xb7c16b82db0ef2 0x1524309840b001e 0x1bda0f9c1bb0086)) (q (w 0x72c0e182b70576 0x106c1f6823d02da 0x7cc0fe80eb0036 0xaac0c18211051a) (w 0x1524309840b0ef2 0xb6c16f81bb0086 0xfb2075c00f05ae 0x1bda0e1c2d1056a)))) (q (q (q (w 0x70c0c081d1038e 0x6c11e82b70576 0x3ac05683470256 0x14bc02185490376) (w 0x184c155840b000a 0xa340c181a91062 0xb5c16d82df0ef2 0x184a021c211001e)) (q (w 0xa34206823d0556 0xb5c16d82df0ef2 0x10c29580eb801e 0x4ae1bc87708087) (w 0x14bc14680db0699 0x1b5c29f4181800a 0xd7c1b188310a92 0xb5c16d82df0ef2))) (q (q (w 0x10c2ad8181001e 0xb6c3bc80050a5e 0x159c00782df05ae 0x3c16b82db05be) (w 0x14095852e8303 0x1de414681810c26 0x3c16b82db05be 0x159a021c0430ab6)) (q (w 0x3ac29580430816 0x3c16b82db05be 0xb8c21c872a8087 0x304068854481d7) (w 0x4ae057842e8183 0x1dfc008c0110085 0xca41e380190303 0x6ee03083268353))))) (q (q (q (q (w 0xbfa0e1c38507a9 0x6e414041c783f6 0x161c23941cb837e 0xd6c2f58303039e) (w 0x11741068683016a 0x73e10c821f08ae 0x9ba0e8c1d90ef5 0x1435784030522)) (q (w 0x4940ef856283e7 0x1f02092c083061a 0x5341ef41fd8542 0x41e0838114829b) (w 0xde418888570bc5 0xc208ac5f30bca 0x1c3408a82f30646 0x45621987268063))) (q (q (w 0x1eb2091c1350245 0x2d40954241818e 0x98e17e82628257 0xa0e37084570549) (w 0x1092146c32b0375 0xaca14bc4410a96 0x17d214fc143073a 0x16da150c61500b6)) (q (w 0x10c2a0400f801e 0x4241df82428087 0xaae1d184808487 0xace06280d70085) (w 0xad62c5800d0b19 0xb0e2e687d30c89 0x17842f780050bc5 0x18a4006863885a3)))) (q (q (q (w 0xc1c1b586c485bf 0x123c24681d7088e 0xbc4236874b04f6 0x94435f84610f22) (w 0x8a40ee872a84f7 0xe3c1cc856685c7 0xbce1b2835085cb 0xb22166c13d0599)) (q (w 0x104414b42c98822 0xa60578028852f 0x195208cc1350231 0x21fc13742f5880a) (w 0xbde00284030172 0xa4419e814702e5 0x1fe40b5414784a2 0xa4617a866a82e7))) (q (q (w 0x5cc056825f03e6 0x5ac0068005004a 0xa4400240258276 0x61a0f9c00d02e7) (w 0x940f9800505ee 0x85c05e82b2804b 0x58c0c8822f0016 0x14007840304be)) (q (w 0x18a012c02502d6 0x602031c391077e 0x11d205ec109020a 0xa320b5c46306d6) (w 0x16c310418180fe 0x16c2e441f3801a 0x774200428d8bb2 0x16c31642f583b2)))))) (q (q (q (q (q (w 0x7b61df81ec85ef 0xdda17ec4070e75 0xe3c38641098212 0x5ce0b9866e8627) (w 0x3d202fc13900bd 0x70a086c0ef021a 0xec41d682d50bfe 0xecc171413990de)) (q (w 0xcec12f82d08387 0xc41ef425f8bde 0x1fac2f0839d026e 0x17b42f884610bce) (w 0xc62f782a30926 0x1792168c5890fdd 0x17c42f182d10062 0x17cc12f85ef0546))) (q (q (w 0x74c0eb84008063 0x11c212fc2f504fe 0xa8e1c283cd05d6 0x1c42064c0c90edd) (w 0x2fc05542d1872a 0x5cc31542e38086 0x1fcc0b942f58c76 0xefc084432b801a)) (q (w 0x91602d82448213 0xcce2cd88430c55 0xce62c580250b19 0xcf631e80250c59) (w 0x7f21a0c0490459 0x9431041fd86be 0x6f410f43458c62 0xd4612a8733068f)))) (q (q (q (w 0x18ba0f9c1f30c61 0xe144224325864a 0xd8e124867e86bb 0x46e13c81a50235) (w 0xda610d80af106d 0x66a0a3c1470de9 0x94c276436b876a 0xdbe086813886db)) (q (w 0x1c2a1bac0d70c05 0x51e1c18251028e 0x463bf80150021 0x4061cf81010722) (w 0x32a008c0190021 0xea400840198872 0x2cc0184377872e 0xe362e380308167))) (q (q (w 0xc206dc0db0061 0x94438540cd819a 0xe2e1c5827e871f 0xe46330805b0c45) (w 0x86a1cac40507f1 0xc412784d90256 0x9ac11784db02ea 0x12c3cd83f908ae)) (q (w 0x60c0f384050e46 0xe440f9804b8ece 0xad4006846d0542 0xdd4005412b80b6) (w 0x2e11782670d3e 0x16c19080a50add 0x34005822f001a 0x4f4109400b80b6))))) (q (q (q (q (w 0x15bc1d0832f00ee 0x16c00685a70642 0x8d203bc3b3064a 0x9d41c580a585d6) (w 0x28c1b4881b04e6 0x9ac12d83fd08b6 0x2c431803100ee 0x4ac14983b9076e)) (q (w 0xa841c88433080a 0x39c310818308da 0xda2005c05b001a 0x159203bc4db1066) (w 0x1de14980770356 0x1dc13982350c4d 0x9a429285f5051e 0x1caa051c62304d6))) (q (q (w 0x1a42095c2510612 0x206c175807704e6 0x4ac14b84050a4a 0x1de135826909da) (w 0x1dc1fc804b046d 0x28c0958297080a 0x9ac10880e709da 0x12e31185f504d2)) (q (w 0x189c11f84210a39 0xc0c15382f7093e 0xd641ad81cf0666 0x83405a80e901da) (w 0x6f410c821f08ba 0x188c2fa80e70396 0x6843134077849e 0x6d40c5407780ee)))) (q (q (q (w 0x93c0e582810f22 0xbec09882d48147 0x1a4411f80770842 0xa0431087350342) (w 0x7dc12786230bea 0x23c1e2861d0c4e 0x1f4c05282ee80ef 0xff400585c903f6)) (q (w 0x218c34784530672 0x1cd420281150d02 0xf1431180770c42 0x2e316861d0c4e) (w 0xc0403e81bb0565 0x4f42d3827108d6 0xacc08c408f8742 0xb341218010814b))) (q (q (w 0x20c1978181011e 0x4f40188261014a 0x12c005408f8742 0x18743108735047e) (w 0x18a403b83650672 0x42005c08f0c5a 0x4f41d081b30532 0x2c424800b077e)) (q (w 0xc2005c13d0742 0x59c018404b844a 0x23e111803080ef 0xc2052c2270061) (w 0x31401840d781ae 0x3460688030818b 0xc206ec0dd0061 0x8c40184115845e))))))))) (q (q (q (q (q (q (q (q (w 0x4ae0b180308233 0x5b2098c211046d 0x984018413d8422 0x59e358803082c7) (w 0xc20b6c2170061 0x96401841758392 0x68612e80308317 0xc20d5c8010061)) (q (w 0x14b401841b58e36 0x7263698030837b 0xc20c8c1910061 0xb7401841cb8476) (w 0x79e1aa8030839f 0xc20fbc7830061 0x30401842118566 0x32606480308183))) (q (q (w 0xd0a018c3750061 0x8e01180210db2 0x1234114830706a5 0x59410f421388c2) (w 0x1d4c43d40bb8176 0x20e4226886d0472 0x219c39587410e66 0x794309416588c2)) (q (w 0xc8c0d4406180c2 0x79603580968353 0x50c0ef81e30135 0x3741a6409b82da) (w 0xdb206ec1f70c26 0x340b941438496 0x5560aa875682e7 0x1e440efc2f1084d)))) (q (q (q (w 0x13020f1c25108ea 0x33404741f78ed6 0x3340254217848e 0x1c1c31b42198256) (w 0x88e10c85cb042e 0x1f7a02fc0cd00bd 0x17c0604225824e 0x3f202fc223044a)) (q (w 0x15c40c980cd0d26 0x85c111812700be 0x21ca02fc2190b96 0xc92060c19d03be) (w 0x2b41a840fd8736 0x44608887ac833b 0x6cc00882990925 0xd7c189839d053e))) (q (q (w 0x4b409486470af6 0x6ce09387f70b32 0x1a52063c0c70d75 0x64c2bd41df8866) (w 0x103415885d700c2 0x19bc11e82510572 0xe741d283a70c8e 0xa6c1a480c70536)) (q (w 0xe941d3823c80c3 0x60c3078241018f 0xf9c01781cd027a 0xa6c03082bb0d86) (w 0xaec14d80c680c3 0x1aec03080db0f5a 0x372030c06101b6 0x6a415e82e5055a))))) (q (q (q (q (w 0xd7c030829b0626 0x191c4168670818f 0x18e406381b306f2 0x36c3d040b38166) (w 0xe743868646818f 0x14c1c940dd8c8e 0x20b431c410d821a 0x19c41bc80dd0366)) (q (w 0x18440868138827b 0x19a433781b30cba 0x175c2cc80dd0c72 0x55a086c0b30fee) (w 0x184a0abc10d02a6 0x87c0568241000e 0x4f433780b304a2 0x1b72003c157021a))) (q (q (w 0x19c4214827d05ce 0xec128821f016a 0x19a432e8611000e 0x55c3fb85990052) (w 0x1e0d980b30cde 0x9c4186811108fd 0x12541b9804d0112 0x3741e28061001e)) (q (w 0x9043098007074e 0x7600e8007074e 0x742eb805701e9 0x166405980b50366) (w 0xecc0ef401d8fee 0x37431c86530ce2 0x66c33840298cd2 0xa407080df0852)))) (q (q (q (w 0x740d9865d0c22 0x166405986390cd2 0x5cc146401d8fee 0x1361ae86d68053) (w 0x59202bc4330ba9 0xee42ea81690196 0x17142e8872b047e 0x15c134826b0052)) (q (w 0x15c3e585d480af 0xa62ed85cf0052 0xdf40dc876d03ed 0x4b40b08281070a) (w 0x118412886bf0f22 0x175c01485ca80af 0x11e02384da8053 0xd2030c2490509))) (q (q (w 0x11aa01ac75303a6 0x24c14040898342 0xf0403940918122 0x24e005856e80e7) (w 0x3760d684290235 0x5b40e4838d0c25 0x45434f85bb0226 0x1b8429287ca821b)) (q (w 0x219c1db83b909ee 0x446219846107f2 0x219c431826b1035 0x1b8421987cb0f32) (w 0x61c2c8813d88c2 0x165c2ce859301ee 0x16c15a41578b36 0x12540d5415782ae)))))) (q (q (q (q (q (w 0x61e0c8802882d3 0x686316800d0c79 0x6a62b7800d0ae1 0x172095c12b0051) (w 0x17a02ec0e50006 0x102c002405f8232 0x6b620480048357 0xa20d9c4050009)) (q (w 0xbac1644195832a 0x15ec012856e8373 0x33404641cd8ae2 0x5d4235408d8232) (w 0xbc02541d38682 0x46409380d101f2 0x74c055854c805f 0x35408c80cd01f2))) (q (q (w 0xbc046812701ce 0x34608c87de811b 0x3440e980ab0035 0x23409780cd01f2) (w 0x39c06a8119024e 0x5fc01b401b805e 0x1c3c1a7804b04e2 0xe7406d81e70316)) (q (w 0x8a413b8184805f 0xa41d5816f0812 0x49c359873d045a 0xbd40b6815308d6) (w 0x23c02581750396 0xbc19e834502ce 0xc40128544806f 0x2360ab858c8063)))) (q (q (q (w 0x54085832d064d 0x8ac02482cd023e 0x8b200ac0830212 0x4a40e680150112) (w 0x314018808d0026 0x49c017803701ae 0xe7406340138036 0x17f40888644805f)) (q (w 0xc94324863f0c82 0x234096862f0c96 0x642018c0130036 0xc4040811302da) (w 0x4c046812d0b56 0x4b42cc40138036 0xc600d80130c8e 0xde042832f0131))) (q (q (w 0x166400981290af5 0x184a024c0130036 0x11ac0b680770392 0x184a03bc5bb04e2) (w 0x5443d380ab006e 0x84403b822d021a 0x5404d808e806f 0x27c044822d0682)) (q (w 0x16ec01b80830486 0x49c00980310092 0x6c04685988027 0x69c1d0806e802b) (w 0xc612286368037 0x943bc842b0901 0xb34091800b077e 0x11ac1d081cd05be))))) (q (q (q (q (w 0x4421582aa8017 0x36c16881a30f5e 0x11ac1d081630016 0x5409481270036) (w 0x1ac16d400b801e 0x41408780970376 0xf0404380730242 0x79416b401b865e)) (q (w 0x84408b8105023a 0x441ef807f0302 0xcbc031801b0202 0x2c249800f024e) (w 0x4406d81fc8037 0x73201bc3bf039a 0x40401b83dd06be 0x6c0058493024e))) (q (q (w 0x1b5201bc0150252 0x5341bc8275088a 0x126093831107be 0x1243e984330ae9) (w 0x15f420580370782 0x6c2bd85790afe 0x454014800b0926 0x2e00a81290026)) (q (w 0x6e32284330c7d 0xd4a01bc3250c8d 0x9ac13a816b1036 0x107c3a0872b01d6) (w 0xb0c17580370c92 0x19042fe801b10c6 0x192c322808103f6 0x54096800b0c8e)))) (q (q (q (w 0x22c00981150052 0x454014864503f6 0x4c00586470c96 0xa82005c015025a) (w 0x5cc1c8401382e6 0x6e0168172802b 0x882016c35f0661 0x9440e740378822)) (q (w 0x18e20886ec8093 0x6201ac1d70069 0x11840b040198876 0xe601c817280d7) (w 0xa2011c0b70045 0x1034014406f840a 0x1de101802880e7 0xa203cc0790051))) (q (q (w 0x8cc014406780ce 0x20608a802880ff 0xa2038c0710051 0x65c014408382fa) (w 0x21e0c181308053 0x22612a81550e65 0x872029c05301b9 0x8605a80f10042)) (q (w 0x10a2045c20d058d 0x8b200bc01705c2 0x1ccc31e408d8106 0x16c2c5408f8c76) (w 0x9c10d40978b36 0x9e126820b0a66 0x3c204cc4cd0936 0x187a020c041008a))))))) (q (q (q (q (q (q (w 0x4fc32380050fee 0x4ac025409b8c8e 0x26e04d863e8097 0x1d0204fc24d0509) (w 0x42055c26b087e 0x53a008c1ed0782 0x26c31740b786be 0x316107885a8137)) (q (w 0x31e0ad84cf0a9d 0x78a068c07f01fd 0x16b416340c7818e 0xcd417083430702) (w 0x8c01e860b041a 0x4b405c867901ea 0x119406385328047 0xdc0cc40c78ef6))) (q (q (w 0x2d406340d5813e 0x13bc100806d01aa 0x16e413e81d50132 0x1b6128812d0146) (w 0xd940a0807901a1 0x86c0bc877a8133 0x101431b40c7813e 0x35e04d858e81a3)) (q (w 0x4d403e806f0139 0x135401384ec80df 0x16e409c80a303de 0x1132013c251025a) (w 0x57c18f407d84da 0x3761c28746813b 0x13540a186a102ed 0x16e409c836f04a6)))) (q (q (q (w 0x102c0fd86cf025a 0x94c00587068213 0x2c13f410b8506 0xe04107410d838e) (w 0xe1c01b410f8686 0x1e02088c47508e6 0x1224004411383e2 0xda004c17b04ca)) (q (w 0xac1de4115854a 0x3fa015c5df043e 0x1dc04a40ff80f2 0x25600781b080ef) (w 0x5b208bc00f0429 0x3c235411d801e 0x4c600783728243 0xc02091c00f0245))) (q (q (w 0x41c04a400f801e 0xb7a03bc077022e 0x1caa00ec66f003a 0x1a04ac4390772) (w 0x944015400788da 0x18a41c3837f0172 0x742cc865d000e 0x19c4334801d012a)) (q (w 0x1c0c314402b8c72 0xac31c8599000e 0xcfc2394007803a 0x10a200ec4610d7e) (w 0x2064292402b80aa 0xe9c007409584fa 0x33c03280fa801f 0x4cc31486890e1e))))) (q (q (q (q (w 0x19412b817280cb 0x1a1a083c0070c72 0x4e61b2811780f2 0xf741f183290141) (w 0x3424982f30202 0x18e40a0836500ca 0x1e0838647000e 0x10cc1bd837105f9)) (q (w 0x19c021400d83f6 0x206c391406580e2 0xda033c461070e 0x1ac2b2407184d2) (w 0x3ce0db80f28143 0x17d2080c1f30ca9 0x1dec0e3410785f2 0x19fc0c6821e827f))) (q (q (w 0xfec02383fc8287 0xbfc0f78447008f 0x154a063c45b018e 0x21cc06082f1033e) (w 0x1494178819e8183 0x9ec35f80890e66 0xbc4038414d84a2 0x104c3f7864080e3)) (q (w 0xd413586ce829f 0x55e02d809282a3 0x56e12a8347031d 0x276164809d08a1) (w 0xf6077803d01e9 0x7fc371831d0715 0x3d401e805c82bf 0x40c225405d81de)))) (q (q (q (w 0x218c27682c906d6 0x39402a808a8207 0xed4187405580ba 0x24a02ec1a50982) (w 0x36403b408b8252 0x4d4387804300f6 0x1ee054810e80ef 0x14a054c101000d)) (q (w 0x3661d9812d03d2 0x15200ac0150c65 0x139c25884a7099e 0x3bc07a803d09d6) (w 0x156096806105d2 0x1da04ac1a50129 0x15c401d800f034e 0x17e40cd815f0852))) (q (q (w 0x2bc31b800700b6 0x54402a80ad016a 0x16c3878065025a 0x1c02d80d1000e) (w 0x187405c8054801f 0x34c1bd82448077 0xec0b983b3060a 0x3c083812d02a2)) (q (w 0x8c30e403b800e 0x38c0694055820e 0x1540b983b3060a 0x4b400781070076) (w 0x3e00380150152 0x684003805b0c79 0x40a007c00f0077 0x1c1c348824f062e)))))) (q (q (q (q (q (w 0x1c20481fb0866 0x4b413c80d90c6e 0x17e202ac007002a 0x1c02a80138026) (w 0x1f202ac00f0152 0x93c124877b03ba 0x7ec383827f048e 0x68402d83a70c6e)) (q (w 0x1c204812d002a 0x3e054800f00aa 0x10fc0b8826b057d 0x10f414a40558812) (w 0x8422d804703b6 0x129c001800101ca 0x126c26c84eb0a2a 0xffa000c63300c2))) (q (q (w 0xe020875d007e 0xb1c22d820d0852 0x13ac22084cb0002 0x3c2000c0610c66) (w 0x564001860b104e 0x86c10f845b041a 0x4174824f0252 0xeec288853a8003)) (q (w 0x119c1fd830306ce 0x9ac246849108a6 0x30c30e4003887e 0xaa010c007064a) (w 0x3bc07a803d01be 0x10a407080508057 0x25401580b5015e 0x8402d80930116)))) (q (q (q (w 0x860038325002a 0xc13f805b0115 0xc94010803504d6 0xc0004021800e) (w 0xc9401080250172 0x6054800f000e 0x1c00084050061 0x4c00340018152)) (q (w 0x1a44175809c8007 0x10240fd843305fa 0x4c0ab86368027 0x1ce413f4021864a) (w 0x16409481f90312 0x18427585210042 0x102402a80150efa 0x22c0294021800e))) (q (q (w 0x2b405787a10c3a 0xc00a83a10042 0x18da010c007064a 0xc5427585210026) (w 0x9405c83630efa 0x15400a83250042 0x3c0018001010e 0x601d80070152)) (q (w 0xc14069837b0cd5 0xecc3308615025a 0xe05480010c76 0xe400086150045) (w 0x1ec214400f8006 0x46c01e850b002e 0x3c09686790ebe 0x198430a80030172))))) (q (q (q (q (w 0xb400840038002 0x124c007c35f016e 0x18ac3248011826e 0xbd2001c0010006) (w 0x19cc00080030676 0x9c03640018002 0x106c03987bc8007 0x52c2fc80568027)) (q (w 0x4e0a98012802b 0x1dec316853310e6 0x16e405181d5002a 0x4b437486db0296) (w 0x15a00bc00104a2 0x861e287b1029e 0xa011c3850589 0xa2c22f40038296))) (q (q (w 0x82c23280030512 0x16e405181d50ef6 0x94409686db0296 0xe00080170042) (w 0xbb41ab80e10551 0x5e16783b7066e 0xe2405c80bb0285 0x107428a8523002e)) (q (w 0x1afc39980a70e2a 0x52c128846100d6 0x664009821e804f 0x18b412887c9015a) (w 0x9c31f8007004a 0x52c0fa813c8027 0x1f22013c007080a 0x31c10d402b815a)))) (q (q (q (w 0x9440cc806102b6 0xb600384050296 0x18b4016802b0c95 0x1c00981b3004e) (w 0x1afc1bc87a08027 0x189c016c0ad04a2 0xc60098007004a 0x145c29b80170711)) (q (w 0xc4030815b09da 0xbc4035814b004a 0x1c12886bf0e66 0x4c33680130c8a) (w 0xda00bc0010006 0xbc4055806102b6 0xd612886bf0e66 0x4c01a80310c89))) (q (q (w 0xd6015862c8063 0x4c00b80310cd9 0x1872009c0010006 0x18bc00980b90056) (w 0x50a00bc0130006 0x2ec0ad863300d6 0x4430e402b84a2 0x5c009802b08da)) (q (w 0x4c001862f0002 0x3a001c0130c7a 0x124c0fd8281024e 0xc23682510c6e) (w 0x7ec075400f8002 0x1ac06a82090816 0xe1c0ad863300c2 0x1c05c82f9071e)))))))) (q (q (q (q (q (q (w 0xc007861d04a2 0x54317400f8002 0x282007c00f0002 0x56c06a401184a2) (w 0x1ac178802d0027 0x118412886bf0f22 0x1c5416c8010802b 0x54016801788c2)) (q (w 0x102c3a28600802b 0x52c00a80070c1a 0xb640ad8010802b 0xbb432d801c8023) (w 0x46c08a80e908ba 0xbc4008819f0182 0x94435f879100d6 0x188c08383c508c2))) (q (q (w 0x532008c007004a 0x944013870701da 0x5c00ec0070816 0x943118107078a) (w 0x3c00380150022 0x1912008c0010006 0x53c00e40158042 0x540a780170fae)) (q (w 0x1f5c0a780d90fae 0xc000800f0022 0x3c05c8034801f 0x116c1fe86568023) (w 0x86c09f81dd03b2 0x56c319825108f6 0x44003840b013e 0xc31b800f0002)))) (q (q (q (w 0x18bc36f86368023 0x4600180010022 0x18b200ac00f0cd9 0x3c00880250162) (w 0x1b7c3254011800e 0xc00a800f0022 0xe2c680018002 0xa6c13780ad0d75)) (q (w 0x9404b833906be 0x1cc00380030002 0x1672007c0010b1e 0x164400780118fda) (w 0x3e00085970006 0x3c00ac173012d 0xe00380010006 0x102c2c980f70279))) (q (q (w 0xc2c680150b2e 0x16740008591000e 0xe04c80018002 0x2007c7f70001) (w 0x129433d401581fe 0x5e37383b30656 0x18b432b81b30cd9 0x188200ec007001e)) (q (w 0x67407c4017802e 0xe141be813302ba 0x5c03c82510d7e 0x3c07380f70766) (w 0x74230800100fe 0x5c09c809a802f 0xa200bc00100fe 0x86116819503c2))))) (q (q (q (q (w 0x1fc1d983950489 0xbd4080801d0002 0x76003800f002e 0xbd400e81390649) (w 0x1fc0078007002e 0xc31740178002 0x118430e8251035e 0xe00b800f0c7a)) (q (w 0x1bc31b87db0351 0x841338121056e 0x2fc0218083045a 0x5403c82d301f2) (w 0x3c17a80170266 0xe000800300fe 0xc3178693022d 0xe000807f002e))) (q (q (w 0x8a00ac24f00b9 0x1b1c32d80450d52 0x45422e820d0d06 0xa8c134837d0032) (w 0x1fbc1d986bf0e66 0x3dc0e18461053a 0x944001800101ce 0x66007861c802f)) (q (w 0x92400a83810631 0x4bc0c9861704f2 0x26c00180e701ee 0x1a402140158002) (w 0x47c05e81050616 0x9c404281250246 0x81a00ec001034e 0xddc1578033038a)))) (q (q (q (w 0xa6403a801d0262 0x6a424a80030002 0x68400a801d8266 0x18ec00c833b0c66) (w 0x9b417e40158002 0x861d0800303f6 0xc6c04881550591 0x8443187d3048e)) (q (w 0xd1402a843305fa 0xc0fd80070342 0x5241df82c08043 0x5041b281450532) (w 0x6a419d83a10002 0x6419d86370042 0x18f200ac0150c76 0x26c007861d0382))) (q (q (w 0xd2a00cc0150002 0x64067839d06c2 0x1a4c07d40238002 0x4c04480ad009e) (w 0x9a423081410222 0xdfc1c3806b0426 0x3dc30e82510d7e 0x18cc00a800301ce)) (q (w 0x6419e8001078a 0x32a009c0070046 0x9a400981fb01d6 0xdfc1c3806b0426) (w 0x187419e808f0d7e 0x641e282510046 0xc00080e701ee 0x542368633000e)))))) (q (q (q (q (q (w 0x1400786268027 0x7200ac0070026 0x18b4000809b0012 0x4c002800f0c56) (w 0x260018015000e 0x1400780210c55 0x2400a80070026 0x14007862b02ae)) (q (w 0x2600480070026 0x18b400080170135 0x4c002800f0c46 0xd1200bc009000e) (w 0x2400b8015004e 0x4c002800f0c5a 0x102c31b4009800e 0x4e00380030012))) (q (q (w 0x3c17a840b0489 0x18dc00480070006 0x1c00180090816 0x242058626802b) (w 0x51c003800f0006 0x5600a80090806 0x102c00980250c4d 0x3c00080150136)) (q (w 0x60048003000e 0x32413e80830e6d 0x2040c3804b048e 0x32001c0010016) (w 0x10cc0df844f04c6 0x1c1c33981fb05fa 0x40414880030cd6 0x430a863b0016)))) (q (q (q (w 0x41e281688007 0xa6c03983ea800f 0xa004c0010256 0x3f43864007800e) (w 0xc02d80070c5e 0x1912001c0010166 0x18a003c001005e 0xbc31f400d85d6)) (q (w 0x1fdc2c6400f8002 0x402f858c8027 0x16440088596802b 0x4c06b80030fee) (w 0x3742ca40118162 0x2c3e587990216 0x2c431785f90c62 0x18f400086330006))) (q (q (w 0x132009c0090c6e 0x183433687ef0eda 0xc00581130ca2 0x97c3bd40178002) (w 0x92c14386010f62 0x7ec3838109021a 0x2c08982cb002e 0x4400480130006)) (q (w 0x1f2432240118002 0x36c00781f5027a 0x7440c2400f8002 0x91c12580a502a6) (w 0x1c0fd8707021a 0x44c00882cb001e 0xc00980090016 0x1942001c00101b6))))) (q (q (q (q (w 0x24001840b0812 0x32001c0010166 0x1dac1e883d5075e 0x26000811c800f) (w 0x6d2006c00102e9 0x40de400f8002 0x4e00081188023 0x84200bc0010199)) (q (w 0x400540198002 0x7600080808017 0x12a010c001030d 0x206c39540018002) (w 0x189a011c471083a 0x9c404640278006 0x7400080090032 0x3cc0dc40018042))) (q (q (w 0x9e4431869105fa 0x101c0fd800b0e0e 0x1b52004c4330002 0x1eac2308383000e) (w 0x195c0d68670800f 0x66001862d0002 0x1afc0f581f100e1 0x124140873304fa)) (q (w 0x18b4009801105ea 0x2c00080030b16 0x16440d685988023 0xd04171401d8002) (w 0x5c00680f90242 0x2c00d809b0276 0x7400c8013001e 0x7a006c6370022)))) (q (q (q (w 0x2c0028113000e 0x18dc01381730002 0x1401c8646800b 0x1631b8027001a) (w 0x18dc00280250cd1 0x1631b8019004e 0x1074065875f0189 0x14940b280eb0a16)) (q (w 0x24085824b04d6 0x101c140827f0866 0x17e431886390c7a 0xc00a861d0c66) (w 0x400281fb0016 0x101c09e8008800f 0x18a43168001000a 0xc31185f50c42))) (q (w 0x19c0114003800e 0x9fc13582690dc2 0x7ec005843308c2 0x194c32e861102e6) (w 0x1400380030356 0x380190002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h32 h44 h58 h59 h64 h75 h78 h79 h91 h96 h100 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610652 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1205,(R (R Z2619 u59 59) u179 179),(R Z4089 u115 115)⟩,⟨(R Z296 u69 69),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z3209 u122 122) u125 125),(R Z296 u69 69)⟩,⟨Z617,(R u37 Z1961 37),Z3613,Z617⟩,⟨(R Z985 u115 115),Z2340,Z3921,(R Z985 u115 115)⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1336 u89 89) u122 122),Z2769,(R Z4117 u115 115)⟩,⟨(R u1 Z408 1),(R u114 Z1755 114),Z3322,(R u1 Z408 1)⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z2034 u36 36),Z3668,(R u79 (R Z772 u75 75) 79)⟩,⟨(R u21 Z1052 21),(R u78 Z2371 78),Z3984,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1470 u157 157),Z2829,Z4135⟩,⟨Z488,(R u100 Z1868 100),Z3428,Z488⟩,⟨(R u78 Z816 78),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3756,(R u78 Z816 78)⟩,⟨(R Z1102 u150 150),(R u79 Z2417 79),(R Z4016 u127 127),(R Z1102 u150 150)⟩⟩,⟨⟨(R u100 Z174 100),(R u78 Z1545 78),(R u57 Z3106 57),Z4158⟩,⟨Z521,(R u101 Z1901 101),Z3506,Z521⟩,⟨Z923,Z2262,Z3866,Z923⟩,⟨(R u85 Z1157 85),Z2486,Z4039,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R Z1232 u96 96) u120 120),Z2656,Z4093⟩,⟨(R u79 Z343 79),(R u37 (R u1 Z1677 1) 37),Z3231,(R u79 Z343 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1985 101),Z3637,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2351 u14 14),Z3927,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1340 u122 122),(R Z2778 u50 50),(R Z4121 u124 124)⟩,⟨(R u1 Z421 1),(R Z1787 u36 36),Z3327,(R u1 Z421 1)⟩,⟨(R u32 Z794 32),(R u100 Z2048 100),Z3692,(R u32 Z794 32)⟩,⟨(R u85 Z1061 85),(R u78 Z2375 78),(R Z3998 u107 107),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1501 32),Z2869,Z4139⟩,⟨Z495,(R u37 Z1874 37),Z3475,Z495⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2164 u105 105) u122 122),Z3773,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1107 85),Z2439,Z4023,(R u85 Z1107 85)⟩⟩,⟨⟨Z178,(R u32 Z1557 32),(R u57 Z3118 57),(R (R Z4162 u120 120) u124 124)⟩,⟨Z566,(R u37 Z1907 37),Z3522,Z566⟩,⟨(R u114 Z927 114),Z2276,Z3900,(R u114 Z927 114)⟩,⟨Z1182,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z4044,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1288,(R u37 (R u21 Z2710 21) 37),(R Z4097 u124 124)⟩,⟨Z371,Z1712,(R (R (R Z3236 u59 59) u64 64) u191 191),Z371⟩,⟨(R u78 Z709 78),Z2011,Z3645,(R u78 Z709 78)⟩,⟨Z1032,(R u78 Z2359 78),(R Z3933 u115 115),Z1032⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1423 91),Z2806,(R (R Z4126 u107 107) u115 115)⟩,⟨Z463,(R u100 Z1854 100),Z3357,Z463⟩,⟨(R (R Z799 u14 14) u15 15),(R u57 Z2067 57),Z3745,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2387,Z4007,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z146,(R u32 Z1513 32),(R (R Z2885 u64 64) u184 184),(R (R Z4150 u115 115) u120 120)⟩,⟨Z499,(R u37 Z1882 37),Z3493,Z499⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2169 u122 122),Z3814,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4028,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u91 (R u79 Z1596 79) 91),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z4166 u124 124) u127 127)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1913 37),Z3553,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z943,(R u37 Z2287 37),(R Z3908 u107 107),Z943⟩,⟨(R u32 Z1193 32),Z2600,Z4048,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R Z4101 u127 127)⟩,⟨Z403,(R u114 (R u100 Z1750 100) 114),Z3318,Z403⟩,⟨(R u78 Z720 78),Z2026,Z3661,(R u78 Z720 78)⟩,⟨Z1041,Z2366,(R Z3937 u124 124),Z1041⟩⟩,⟨⟨Z87,(R u21 Z1449 21),Z2814,(R (R Z4130 u107 107) u124 124)⟩,⟨Z475,(R u100 Z1863 100),Z3418,Z475⟩,⟨(R u79 Z808 79),(R u57 Z2080 57),Z3752,(R u79 Z808 79)⟩,⟨(R u21 Z1080 21),Z2399,(R Z4011 u124 124),(R u21 Z1080 21)⟩⟩,⟨⟨Z158,Z1533,(R u57 Z2926 57),(R Z4154 u120 120)⟩,⟨(R u78 Z503 78),(R u101 Z1892 101),Z3500,(R u78 Z503 78)⟩,⟨Z900,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3821,Z900⟩,⟨(R u21 Z1140 21),Z2466,Z4032,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z187 100),(R u32 Z1620 32),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u100 Z187 100)⟩,⟨(R Z612 u75 75),(R u101 Z1941 101),Z3560,(R Z612 u75 75)⟩,⟨(R u91 Z967 91),Z2329,(R Z3914 u120 120),(R u91 Z967 91)⟩,⟨(R u32 Z1199 32),Z2613,(R Z4083 u107 107),(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1214,Z2647,(R Z4090 u115 115)⟩,⟨(R u79 Z331 79),Z1659,(R Z3210 u122 122),(R u79 Z331 79)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1969 37),Z3632,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z989,Z2341,Z3922,Z989⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1337 u89 89) u122 122),(R Z2774 u50 50),Z4118⟩,⟨(R u1 Z414 1),Z1765,Z3323,(R u1 Z414 1)⟩,⟨(R u79 (R Z773 u75 75) 79),(R u100 Z2042 100),Z3670,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1057 21),Z2372,Z3989,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1475 85),Z2860,Z4136⟩,⟨Z489,(R u100 Z1869 100),Z3430,Z489⟩,⟨(R u78 Z818 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3757,(R u78 Z818 78)⟩,⟨(R u85 Z1103 85),(R (R Z2429 u107 107) u127 127),Z4017,(R u85 Z1103 85)⟩⟩,⟨⟨Z175,(R u78 Z1546 78),(R u57 Z3111 57),Z4159⟩,⟨(R (R Z533 u15 15) u27 27),(R u101 (R Z1904 u69 69) 101),Z3517,(R (R Z533 u15 15) u27 27)⟩,⟨(R u114 Z924 114),(R u100 Z2264 100),Z3868,(R u114 Z924 114)⟩,⟨(R u85 Z1167 85),Z2487,(R Z4040 u107 107),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u57 Z1242 57),Z2665,Z4094⟩,⟨(R u79 Z346 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z346 79)⟩,⟨(R u78 Z702 78),(R u101 Z1986 101),Z3639,(R u78 Z702 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2353 u14 14),Z3929,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R u123 (R u91 Z1385 91) 123),(R u114 Z2796 114),Z4122⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R Z1788 u36 36),Z3328,(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨Z795,(R u100 Z2050 100),Z3694,Z795⟩,⟨(R u85 Z1064 85),Z2382,Z4000,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1504 32),(R (R Z2880 u64 64) u184 184),(R Z4140 u127 127)⟩,⟨(R u78 Z496 78),(R u37 Z1875 37),Z3488,(R u78 Z496 78)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2166 u105 105) u122 122),Z3810,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1108 85),Z2444,(R Z4024 u107 107),(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1562 32),Z3129,(R Z4163 u120 120)⟩,⟨Z567,(R u37 Z1908 37),Z3524,Z567⟩,⟨(R u114 Z929 114),(R u37 Z2278 37),Z3901,(R u114 Z929 114)⟩,⟨(R u32 Z1187 32),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z4045,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1294,(R u37 (R u21 Z2716 21) 37),(R Z4098 u124 124)⟩,⟨Z372,Z1730,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),Z372⟩,⟨(R u78 Z714 78),Z2019,Z3647,(R u78 Z714 78)⟩,⟨Z1038,Z2361,Z3934,Z1038⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1428 91),Z2811,(R Z4127 u107 107)⟩,⟨Z469,(R u100 Z1858 100),Z3359,Z469⟩,⟨(R u79 (R u78 Z804 78) 79),(R u57 Z2070 57),Z3746,(R u79 (R u78 Z804 78) 79)⟩,⟨Z1076,Z2388,Z4008,Z1076⟩⟩,⟨⟨Z149,(R u32 Z1515 32),(R u57 Z2923 57),(R (R Z4151 u115 115) u124 124)⟩,⟨Z500,(R u37 Z1885 37),Z3495,Z500⟩,⟨Z883,Z2181,Z3816,Z883⟩,⟨(R u21 Z1130 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4029,(R u21 Z1130 21)⟩⟩,⟨⟨Z184,(R u32 Z1608 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4167 u127 127)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3555,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z946,(R u37 Z2290 37),Z3909,Z946⟩,⟨Z1195,Z2606,(R Z4049 u127 127),Z1195⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2753,(R Z4102 u127 127)⟩,⟨Z404,(R u114 (R u100 Z1752 100) 114),Z3319,Z404⟩,⟨(R u78 Z723 78),Z2027,Z3663,(R u78 Z723 78)⟩,⟨(R u21 Z1044 21),Z2367,Z3938,(R u21 Z1044 21)⟩⟩,⟨⟨Z88,(R u21 Z1452 21),Z2815,(R Z4131 u107 107)⟩,⟨Z479,(R u100 Z1864 100),Z3424,Z479⟩,⟨(R u79 Z810 79),Z2117,Z3753,(R u79 Z810 79)⟩,⟨(R u21 Z1081 21),(R Z2404 u15 15),(R Z4012 u124 124),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z163 u36 36),(R u78 Z1536 78),(R u57 Z2927 57),(R Z4155 u120 120)⟩,⟨(R u78 Z504 78),(R u101 Z1894 101),Z3501,(R u78 Z504 78)⟩,⟨(R Z906 u50 50),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3823,(R Z906 u50 50)⟩,⟨(R u21 Z1142 21),Z2483,(R Z4033 u127 127),(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z3205 u122 122) u125 125),(R u78 Z284 78)⟩,⟨(R Z613 u75 75),Z1957,Z3561,(R Z613 u75 75)⟩,⟨Z968,Z2330,(R Z3915 u124 124),Z968⟩,⟨(R u32 Z1200 32),(R (R Z2615 u59 59) u179 179),(R Z4084 u107 107),(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1220,Z2652,Z4091⟩,⟨(R u79 Z334 79),(R u37 (R u1 Z1666 1) 37),Z3225,(R u79 Z334 79)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1970 37),Z3633,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2343,Z3923,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1338 u89 89) u122 122),(R Z2775 u50 50),Z4119⟩,⟨(R u1 Z417 1),Z1782,Z3325,(R u1 Z417 1)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u100 Z2044 100),Z3689,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u78 Z2373 78),Z3991,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1496 u89 89) u125 125),Z2862,(R Z4137 u120 120)⟩,⟨(R u78 Z491 78),(R u100 Z1870 100),Z3441,(R u78 Z491 78)⟩,⟨Z821,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3765,Z821⟩,⟨(R u85 Z1105 85),Z2435,Z4020,(R u85 Z1105 85)⟩⟩,⟨⟨(R u100 Z176 100),(R Z1548 u96 96),(R u57 Z3112 57),(R Z4160 u127 127)⟩,⟨(R (R Z538 u15 15) u27 27),Z1905,Z3519,(R (R Z538 u15 15) u27 27)⟩,⟨(R u114 Z925 114),(R u100 Z2267 100),Z3870,(R u114 Z925 114)⟩,⟨(R u85 Z1169 85),(R Z2511 u50 50),Z4041,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1245 57),(R u114 (R u100 Z2689 100) 114),(R Z4095 u120 120)⟩,⟨(R Z349 u69 69),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z349 u69 69)⟩,⟨(R u78 Z705 78),(R u101 Z1995 101),Z3641,(R u78 Z705 78)⟩,⟨Z1016,(R Z2354 u14 14),(R Z3930 u107 107),Z1016⟩⟩,⟨⟨(R u65 Z62 65),(R u91 (R (R Z1388 u75 75) u89 89) 91),(R u114 Z2797 114),(R Z4123 u127 127)⟩,⟨Z459,(R u100 Z1798 100),Z3351,Z459⟩,⟨(R u32 Z796 32),Z2052,Z3742,(R u32 Z796 32)⟩,⟨(R u85 Z1068 85),Z2383,(R Z4003 u115 115),(R u85 Z1068 85)⟩⟩,⟨⟨(R Z139 u75 75),Z1507,(R (R Z2881 u64 64) u184 184),(R Z4148 u115 115)⟩,⟨(R u78 Z497 78),(R u37 Z1876 37),Z3489,(R u78 Z497 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2167 u105 105) u122 122),Z3811,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1109 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4025,(R u85 Z1109 85)⟩⟩,⟨⟨Z181,(R (R Z1579 u15 15) u27 27),Z3158,(R (R Z4164 u120 120) u127 127)⟩,⟨Z576,(R u37 Z1910 37),Z3525,Z576⟩,⟨Z930,(R u37 Z2281 37),Z3905,Z930⟩,⟨Z1189,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z4046 u120 120),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1296,(R u37 (R u21 Z2719 21) 37),Z4099⟩,⟨Z400,(R (R Z1735 u36 36) u50 50),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z400⟩,⟨(R u78 Z718 78),Z2020,Z3649,(R u78 Z718 78)⟩,⟨Z1039,(R u78 Z2362 78),Z3935,Z1039⟩⟩,⟨⟨(R u65 Z70 65),Z1434,Z2812,(R Z4128 u107 107)⟩,⟨Z473,(R u100 Z1859 100),Z3412,Z473⟩,⟨(R u79 (R u78 Z805 78) 79),(R u57 Z2074 57),Z3747,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1077 21),Z2390,(R Z4009 u120 120),(R u21 Z1077 21)⟩⟩,⟨⟨Z152,Z1518,(R u57 Z2924 57),(R Z4152 u115 115)⟩,⟨Z501,(R u37 (R Z1888 u5 5) 37),Z3496,Z501⟩,⟨Z894,Z2188,Z3817,Z894⟩,⟨(R u21 Z1131 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4030 u120 120),(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z185 100),(R u32 Z1609 32),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u100 Z185 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1937 101),Z3557,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R Z957 u27 27),(R u101 Z2317 101),(R Z3911 u115 115),(R Z957 u27 27)⟩,⟨(R u32 Z1196 32),Z2607,Z4081,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2767,(R Z4114 u107 107)⟩,⟨Z405,(R u100 Z1753 100),Z3320,Z405⟩,⟨(R u79 Z765 79),Z2031,Z3665,(R u79 Z765 79)⟩,⟨(R u21 Z1046 21),(R u78 Z2368 78),(R Z3939 u127 127),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1458 21),Z2823,(R (R Z4132 u107 107) u127 127)⟩,⟨(R Z480 u14 14),(R u100 Z1866 100),Z3425,(R Z480 u14 14)⟩,⟨(R u79 Z812 79),Z2135,Z3754,(R u79 Z812 79)⟩,⟨(R u21 Z1083 21),(R Z2406 u15 15),Z4014,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u78 Z1543 78),(R u57 Z2928 57),(R Z4156 u124 124)⟩,⟨Z505,(R u101 Z1896 101),Z3503,Z505⟩,⟨(R Z908 u50 50),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3824,(R Z908 u50 50)⟩,⟨(R u21 Z1144 21),Z2484,Z4036,(R u21 Z1144 21)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z3206 u122 122) u125 125),(R u78 Z287 78)⟩,⟨(R Z614 u75 75),(R u37 Z1959 37),Z3608,(R Z614 u75 75)⟩,⟨(R u91 Z970 91),Z2332,Z3916,(R u91 Z970 91)⟩,⟨Z1201,(R (R Z2616 u59 59) u179 179),Z4085,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1230 u96 96) u120 120),Z2654,Z4092⟩,⟨(R u79 Z335 79),(R u37 (R u1 Z1672 1) 37),Z3227,(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1972 37),Z3635,(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2346,Z3926,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1339 u89 89) u122 122),(R Z2776 u50 50),(R Z4120 u120 120)⟩,⟨(R u1 Z420 1),Z1785,Z3326,(R u1 Z420 1)⟩,⟨Z777,Z2046,Z3691,Z777⟩,⟨(R u85 Z1060 85),(R u78 Z2374 78),Z3996,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1500,Z2863,(R Z4138 u124 124)⟩,⟨(R u78 Z492 78),(R u37 Z1873 37),Z3473,(R u78 Z492 78)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2156,Z3769,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1106 85),Z2437,Z4021,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1553,(R u57 Z3117 57),(R Z4161 u127 127)⟩,⟨Z565,(R u37 Z1906 37),Z3521,Z565⟩,⟨Z926,(R (R Z2272 u107 107) u124 124),Z3899,Z926⟩,⟨Z1180,(R (R u114 (R Z2588 u113 113) 114) u122 122),(R Z4043 u115 115),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1256 u27 27),Z2700,(R Z4096 u120 120)⟩,⟨Z353,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z353⟩,⟨(R u78 Z706 78),Z2009,Z3642,(R u78 Z706 78)⟩,⟨Z1022,Z2356,Z3931,Z1022⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1422 91),(R Z2803 u120 120),(R Z4124 u107 107)⟩,⟨Z462,(R (R Z1817 u107 107) u115 115),Z3352,Z462⟩,⟨(R u32 Z797 32),(R u100 Z2055 100),Z3743,(R u32 Z797 32)⟩,⟨(R u85 Z1073 85),Z2385,(R Z4004 u115 115),(R u85 Z1073 85)⟩⟩,⟨⟨Z141,(R u32 Z1511 32),(R (R Z2884 u64 64) u184 184),(R Z4149 u115 115)⟩,⟨(R u78 Z498 78),(R u37 Z1879 37),Z3491,(R u78 Z498 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2168 u105 105) u122 122),Z3813,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1110 85),(R (R Z2457 u44 44) u176 176),(R Z4027 u115 115),(R u85 Z1110 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u91 (R u79 Z1591 79) 91),Z3168,(R Z4165 u124 124)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1911 37),Z3546,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z936,(R u37 Z2284 37),Z3907,Z936⟩,⟨(R u32 Z1191 32),(R (R u114 Z2593 114) u122 122),(R Z4047 u124 124),(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1305,(R u37 (R u21 Z2720 21) 37),Z4100⟩,⟨Z401,(R u100 Z1749 100),Z3317,Z401⟩,⟨(R u78 Z719 78),Z2025,Z3651,(R u78 Z719 78)⟩,⟨Z1040,(R u78 Z2365 78),(R Z3936 u120 120),Z1040⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1446 u96 96) u124 124),Z2813,(R (R Z4129 u107 107) u120 120)⟩,⟨Z474,(R u100 Z1861 100),Z3417,Z474⟩,⟨(R u79 (R u78 Z807 78) 79),(R u57 Z2076 57),Z3749,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1078 21),Z2394,(R Z4010 u120 120),(R u21 Z1078 21)⟩⟩,⟨⟨Z155,(R u78 Z1532 78),(R u57 Z2925 57),(R (R Z4153 u115 115) u127 127)⟩,⟨(R u78 Z502 78),(R u101 Z1890 101),Z3498,(R u78 Z502 78)⟩,⟨Z897,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3820,Z897⟩,⟨(R u21 Z1133 21),Z2464,(R Z4031 u124 124),(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1614 32),(R (R Z3183 u58 58) u190 190),(R u100 Z186 100)⟩,⟨Z605,(R u101 Z1939 101),Z3559,Z605⟩,⟨(R Z962 u27 27),(R (R Z2325 u105 105) u125 125),Z3913,(R Z962 u27 27)⟩,⟨(R u32 Z1197 32),Z2610,Z4082,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2768,Z4115⟩,⟨Z406,(R u114 (R u100 Z1754 100) 114),Z3321,Z406⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z2033 u36 36),Z3666,(R u79 (R Z771 u75 75) 79)⟩,⟨(R u21 Z1048 21),(R u78 Z2370 78),Z3982,(R u21 Z1048 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1462 21),Z2824,(R Z4134 u115 115)⟩,⟨(R u78 Z486 78),(R u100 Z1867 100),Z3427,(R u78 Z486 78)⟩,⟨(R u78 Z814 78),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3755,(R u78 Z814 78)⟩,⟨(R u21 Z1085 21),(R u79 Z2412 79),(R Z4015 u127 127),(R u21 Z1085 21)⟩⟩,⟨⟨Z172,Z1544,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4157 u124 124)⟩,⟨Z516,(R u101 Z1898 101),Z3505,Z516⟩,⟨Z920,(R u100 Z2260 100),Z3854,Z920⟩,⟨(R u85 Z1156 85),Z2485,Z4037,(R u85 Z1156 85)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z3207 u122 122) u125 125),(R u78 Z288 78)⟩,⟨(R Z616 u75 75),(R u37 Z1960 37),Z3610,(R Z616 u75 75)⟩,⟨(R u91 Z979 91),Z2335,(R Z3917 u127 127),(R u91 Z979 91)⟩,⟨(R u32 Z1202 32),(R (R Z2618 u59 59) u179 179),Z4086,(R u32 Z1202 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
