import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2733717 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 15369576645) (lf 2105577) (lf 141838207991812)) (node (lf 10134659219) (lf 14966972615) (lf 3178773) (lf 10134659219)) (node (lf 121506572181645) (lf 14832853149) (lf 3490145) (lf 121506572181645)) (node (lf 3288719377) (lf 127008828350631) (lf 1474612) (lf 3288719377))) (node (node (lf 13221798021) (lf 127008023044231) (lf 1711436586065690716) (lf 13221798021)) (node (lf 10268876947) (lf 123709085524113) (lf 3522857) (lf 10268876947)) (node (lf 125906229436549) (lf 69825498701903) (lf 3309935) (lf 125906229436549)) (node (lf 1387141674136010772) (lf 128108474212521) (lf 1835104) (lf 1387141674136010772))) (node (node (lf 13355901063) (lf 745549) (lf 210015244632158) (lf 13355901063)) (node (lf 1677910023) (lf 14094467220) (lf 3359035) (lf 1677910023)) (node (lf 26940786663461) (lf 1843297) (lf 3506559) (lf 26940786663461)) (node (lf 12819341499) (lf 69826438291535) (lf 12819341499) (lf 12819341499))) (node (node (lf 110511187370117) (lf 14832738501) (lf 141304291885280) (lf 110511187370117)) (node (lf 10268893333) (lf 16846135515) (lf 3260747) (lf 10268893333)) (node (lf 7315267629) (lf 1603340847750594628) (lf 123155772080156) (lf 7315267629)) (node (lf 103915996946589) (lf 1666398938913718322) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 9798992004) (lf 15369543813) (lf 8389615675) (lf 9798992004)) (node (lf 12013723795) (lf 16040714383) (lf 3424537) (lf 12013723795)) (node (lf 157236471218190) (lf 139103322218653) (lf 3391845) (lf 157236471218190)) (node (lf 97318457409704) (lf 8781695141208057757862) (lf 123158724870216) (lf 97318457409704))) (node (node (lf 4764803079) (lf 1646665) (lf 141304224768237) (lf 4764803079)) (node (lf 10268876933) (lf 6107619411) (lf 3326251) (lf 10268876933)) (node (lf 1368103) (lf 69825364418639) (lf 3252619) (lf 1368103)) (node (lf 12148056213) (lf 68726792429645) (lf 138553766936676) (lf 12148056213))) (node (node (lf 40133852209159) (lf 1794253) (lf 141304358887647) (lf 40133852209159)) (node (lf 712727) (lf 1540282755446358038) (lf 3506497) (lf 712727)) (node (lf 1333091880732508168) (lf 193520556802128) (lf 109960827043856) (lf 1333091880732508168)) (node (lf 4094124085) (lf 140203773452495) (lf 4094124085) (lf 4094124085))) (node (node (lf 112710479126669) (lf 14832738445) (lf 3252619) (lf 112710479126669)) (node (lf 6107144219) (lf 9224371956933029675162) (lf 3359063) (lf 6107144219)) (node (lf 15906218149) (lf 128108474179749) (lf 139648446742556) (lf 15906218149)) (node (lf 851282596235411612) (lf 2056419) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 4630683653) (lf 56630687899719) (lf 17114833147) (lf 4630683653)) (node (lf 29138736029715) (lf 53331750395977) (lf 3359007) (lf 29138736029715)) (node (lf 123705863905425) (lf 139103053652125) (lf 3408231) (lf 123705863905425)) (node (lf 12550840499) (lf 15638257893) (lf 139651399532616) (lf 12550840499))) (node (node (lf 4764917767) (lf 128106595147973) (lf 1153060609606910140) (lf 4764917767)) (node (lf 12147925125) (lf 1728659) (lf 3473717) (lf 12147925125)) (node (lf 6912548903) (lf 123710025162959) (lf 3391869) (lf 6912548903)) (node (lf 170427658059798) (lf 1639378441399271468) (lf 2064508) (lf 170427658059798))) (node (node (lf 40134926016521) (lf 6241787981) (lf 9445881521099733975230) (lf 40134926016521)) (node (lf 117657945956498) (lf 999917328870719638) (lf 3293509) (lf 117657945956498)) (node (lf 8560081976655523119240) (lf 1013431976714698912) (lf 125354526933016) (lf 8560081976655523119240)) (node (lf 4094074909) (lf 131407076245678) (lf 4094074909) (lf 4094074909))) (node (node (lf 113811198713999) (lf 7449747535) (lf 3350935) (lf 113811198713999)) (node (lf 1286173) (lf 68725987057741) (lf 3539287) (lf 1286173)) (node (lf 3288719399) (lf 1044961022799544484) (lf 123156577386536) (lf 3288719399)) (node (lf 21475328048) (lf 1728691) (lf 21475328048) (lf 21475328048)))) (node (node (node (lf 10000375941) (lf 118210990497927) (lf 17114816699) (lf 10000375941)) (node (lf 29138736029701) (lf 123709085573321) (lf 3375401) (lf 29138736029701)) (node (lf 55528894308389) (lf 69825498701915) (lf 3309933) (lf 55528894308389)) (node (lf 1482805) (lf 15638257833) (lf 138552827412566) (lf 1482805))) (node (node (lf 10134610055) (lf 936859236700815496) (lf 2089087) (lf 10134610055)) (node (lf 1677910035) (lf 14832787653) (lf 3424567) (lf 1677910035)) (node (lf 127005338427527) (lf 140202699579599) (lf 3359103) (lf 127005338427527)) (node (lf 1384601) (lf 139104127393965) (lf 1384601) (lf 1384601))) (node (node (lf 110511187370119) (lf 7315628109) (lf 17249067261) (lf 110511187370119)) (node (lf 153933305790484) (lf 6376104027) (lf 3457353) (lf 153933305790484)) (node (lf 1532077) (lf 6913040483) (lf 92369446043676) (lf 1532077)) (node (lf 8389107741) (lf 1007667) (lf 8389107741) (lf 8389107741))) (node (node (lf 7674638247921714299016) (lf 7449731087) (lf 3514795) (lf 7674638247921714299016)) (node (lf 51131384569877) (lf 12839492372788972978204) (lf 3318163) (lf 51131384569877)) (node (lf 16040452263) (lf 1612349146651181094) (lf 109963242962996) (lf 16040452263)) (node (lf 1613893) (lf 2023639) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1106053) (lf 13490495621) (lf 17181884648) (lf 1106053)) (node (lf 10403094675) (lf 16040714439) (lf 3277077) (lf 10403094675)) (node (lf 8117414155484147122316) (lf 15101305037) (lf 3514795) (lf 8117414155484147122316)) (node (lf 3288703017) (lf 131407143297191) (lf 138550545711156) (lf 3288703017))) (node (node (lf 1105927) (lf 963883583378350214) (lf 1711436586065690684) (lf 1105927)) (node (lf 10537312403) (lf 941365585509941392) (lf 3195179) (lf 10537312403)) (node (lf 810742502202318980) (lf 8523620447) (lf 3342703) (lf 810742502202318980)) (node (lf 12148170917) (lf 15638012073) (lf 139653010145376) (lf 12148170917))) (node (node (lf 13356032135) (lf 745551) (lf 1720444884832075870) (lf 13356032135)) (node (lf 5838675991) (lf 14765555860) (lf 3375425) (lf 5838675991)) (node (lf 26940786663433) (lf 193520556818524) (lf 3539327) (lf 26940786663433)) (node (lf 12685107355) (lf 69826438291503) (lf 12685107355) (lf 12685107355))) (node (node (lf 110512261111941) (lf 15906480325) (lf 3162371) (lf 110512261111941)) (node (lf 10805780631) (lf 14832853147) (lf 3293515) (lf 10805780631)) (node (lf 11879686309) (lf 1603340847750594596) (lf 126454307012636) (lf 11879686309)) (node (lf 139100905971885) (lf 2056439) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1409359877) (lf 1026932878649892996) (lf 8523833435) (lf 1409359877)) (node (lf 7748434236364146507923) (lf 8781650092566125265038) (lf 3473689) (lf 7748434236364146507923)) (node (lf 157236471185422) (lf 16980353229) (lf 3457381) (lf 157236471185422)) (node (lf 434227) (lf 9076843046387410583718) (lf 125357748158536) (lf 434227))) (node (node (lf 1543626759) (lf 40136939708425) (lf 141304224768221) (lf 1543626759)) (node (lf 12147957909) (lf 6107586579) (lf 3375413) (lf 12147957909)) (node (lf 3154452519) (lf 8523604055) (lf 3449251) (lf 3154452519)) (node (lf 846776247694688404) (lf 68726792429613) (lf 139653278580836) (lf 846776247694688404))) (node (node (lf 22541666164741) (lf 1794255) (lf 140204578824415) (lf 22541666164741)) (node (lf 118207768879251) (lf 1540278906820018198) (lf 3522881) (lf 118207768879251)) (node (lf 1333091880732491784) (lf 141302345490653) (lf 1179664) (lf 1333091880732491784)) (node (lf 4094124061) (lf 140203773452463) (lf 4094124061) (lf 4094124061))) (node (node (lf 918828892453707908) (lf 15906480269) (lf 3260675) (lf 918828892453707908)) (node (lf 102265051635858) (lf 1810525) (lf 3424599) (lf 102265051635858)) (node (lf 15906349229) (lf 130307497435301) (lf 98967321215016) (lf 15906349229)) (node (lf 1135011022429847708) (lf 2056403) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 10000343173) (lf 118211393167559) (lf 16980599003) (lf 10000343173)) (node (lf 29139004465171) (lf 53331750395921) (lf 3490079) (lf 29139004465171)) (node (lf 88521156264080) (lf 9298167940976811278492) (lf 3457383) (lf 88521156264080)) (node (lf 12148170899) (lf 128108608659657) (lf 123159664394326) (lf 12148170899))) (node (node (lf 10134560903) (lf 128107132035271) (lf 1153060609606779068) (lf 10134560903)) (node (lf 6641530511650192507012) (lf 14698602707) (lf 3522869) (lf 6641530511650192507012)) (node (lf 10847144907794660253702) (lf 140202833862871) (lf 3416479) (lf 10847144907794660253702)) (node (lf 20804059158) (lf 139104127590605) (lf 2080894) (lf 20804059158))) (node (node (lf 40134926082057) (lf 7315529805) (lf 9445881521099197104318) (lf 40134926082057)) (node (lf 117657945956486) (lf 1108007568553951382) (lf 3342661) (lf 117657945956486)) (node (lf 385069) (lf 1153045214564941984) (lf 126454038577176) (lf 385069)) (node (lf 8389107765) (lf 139654017433774) (lf 8389107765) (lf 8389107765))) (node (node (lf 1187857) (lf 5436465167) (lf 3416479) (lf 1187857)) (node (lf 33537051025429) (lf 53332555702301) (lf 3178845) (lf 33537051025429)) (node (lf 7449485359) (lf 1892455) (lf 1376296) (lf 7449485359)) (node (lf 2621500) (lf 1126035161941164210) (lf 2621500) (lf 2621500)))) (node (node (node (lf 13221601413) (lf 127007083520135) (lf 16846119099) (lf 13221601413)) (node (lf 29139004465157) (lf 123709085573265) (lf 3408169) (lf 29139004465157)) (node (lf 125905692598437) (lf 53332690001999) (lf 3342701) (lf 125905692598437)) (node (lf 1387141674136125476) (lf 128108608430249) (lf 139652339056726) (lf 1387141674136125476))) (node (node (lf 11208351879) (lf 1044945627757707400) (lf 1720444884832075870) (lf 11208351879)) (node (lf 1677910023) (lf 14161584277) (lf 3473719) (lf 1677910023)) (node (lf 95668787273862) (lf 1008928926708973774) (lf 3383707) (lf 95668787273862)) (node (lf 12080971928) (lf 130307430383788) (lf 12080971928) (lf 12080971928))) (node (node (lf 110512261111943) (lf 14027432133) (lf 141304359002337) (lf 110512261111943)) (node (lf 1261021641035644936) (lf 6241869851) (lf 3162443) (lf 1261021641035644936)) (node (lf 1532079) (lf 15504023779) (lf 98966515908636) (lf 1532079)) (node (lf 103916399665309) (lf 811091) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7674638256168252850312) (lf 14027448519) (lf 3547567) (lf 7674638256168252850312)) (node (lf 88521223397525) (lf 15101305051) (lf 3375457) (lf 88521223397525)) (node (lf 16040583343) (lf 1612345298024710182) (lf 117659824472116) (lf 16040583343)) (node (lf 1459208065542299652) (lf 17114783975) (lf 1459208065542299652) (lf 1459208065542299652))))) (node (node (node (node (lf 1204357) (lf 15369609413) (lf 8523849851) (lf 1204357)) (node (lf 12013707411) (lf 16040845519) (lf 3375385) (lf 12013707411)) (node (lf 8117414157133615890572) (lf 16980386013) (lf 3539297) (lf 8117414157133615890572)) (node (lf 3288670225) (lf 9076870068535266394310) (lf 139650057355316) (lf 3288670225))) (node (node (lf 1006706695) (lf 1035941177416278150) (lf 1711436586065559612) (lf 1006706695)) (node (lf 12147925139) (lf 1008921229322190992) (lf 3244331) (lf 12147925139)) (node (lf 1026915284316102788) (lf 69825364451415) (lf 3482023) (lf 1026915284316102788)) (node (lf 12148170901) (lf 1049465172316979368) (lf 126459138850916) (lf 12148170901))) (node (node (lf 7305658333200028598407) (lf 181425459019852) (lf 141304358985967) (lf 7305658333200028598407)) (node (lf 188435) (lf 1761367) (lf 3408193) (lf 188435)) (node (lf 1333091880732508196) (lf 1585320401457348688) (lf 83572547584016) (lf 1333091880732508196)) (node (lf 16845889723) (lf 1648378493358686254) (lf 16845889723) (lf 16845889723))) (node (node (lf 6198790635083801870468) (lf 13758931085) (lf 3187075) (lf 6198790635083801870468)) (node (lf 10805780629) (lf 16846151899) (lf 3342667) (lf 10805780629)) (node (lf 11879686285) (lf 1603336999258325028) (lf 1277980) (lf 11879686285)) (node (lf 139100905971869) (lf 2023651) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 4630585349) (lf 1630279) (lf 8523833403) (lf 4630585349)) (node (lf 1220629) (lf 1712209) (lf 3490073) (lf 1220629)) (node (lf 88521223381137) (lf 14832738461) (lf 3539301) (lf 88521223381137)) (node (lf 483379) (lf 9076870068535266164902) (lf 126457259802696) (lf 483379))) (node (node (lf 2617368583) (lf 1477220814650114056) (lf 141304224653533) (lf 2617368583)) (node (lf 10537312389) (lf 1761491) (lf 3391797) (lf 10537312389)) (node (lf 56628003282983) (lf 123710025195735) (lf 3187075) (lf 56628003282983)) (node (lf 20804157478) (lf 68726792233005) (lf 1884262) (lf 20804157478))) (node (node (lf 40133852209157) (lf 14631420108) (lf 9445881521099734106334) (lf 40133852209157)) (node (lf 118207768879239) (lf 1540282755446259734) (lf 3547567) (lf 118207768879239)) (node (lf 11342766245) (lf 141302345490641) (lf 109961363914776) (lf 11342766245)) (node (lf 8389107771) (lf 131407143362735) (lf 8389107771) (lf 8389107771))) (node (node (lf 9961593105863934074886) (lf 1695823) (lf 3293443) (lf 9961593105863934074886)) (node (lf 119859250954395) (lf 68725987057755) (lf 3473751) (lf 119859250954395)) (node (lf 15906218125) (lf 1062977070778040516) (lf 109962437656616) (lf 15906218125)) (node (lf 12819316910) (lf 2056371) (lf 12819316910) (lf 12819316910)))) (node (node (node (lf 11074084997) (lf 127007486189767) (lf 16980598971) (lf 11074084997)) (node (lf 15944596496389) (lf 53331750363153) (lf 3522847) (lf 15944596496389)) (node (lf 123156108116120) (lf 1826911) (lf 3539303) (lf 123156108116120)) (node (lf 12550824083) (lf 128108608659625) (lf 125358687682646) (lf 12550824083))) (node (node (lf 11208302727) (lf 128106595131529) (lf 1139548160517701820) (lf 11208302727)) (node (lf 1237015) (lf 14430134419) (lf 3359031) (lf 1237015)) (node (lf 96218610196615) (lf 140202833862863) (lf 3441021) (lf 96218610196615)) (node (lf 1482921) (lf 139104127590573) (lf 1482921) (lf 1482921))) (node (node (lf 92918464454791) (lf 6241755205) (lf 9445881518900173848766) (lf 92918464454791)) (node (lf 1253401) (lf 1108003719927611542) (lf 3375433) (lf 1253401)) (node (lf 163831125229612) (lf 1153045214564843680) (lf 1245208) (lf 163831125229612)) (node (lf 4094009373) (lf 1007715) (lf 4094009373) (lf 4094009373))) (node (node (lf 44533509398537) (lf 7449731143) (lf 3449251) (lf 44533509398537)) (node (lf 51129237069845) (lf 68725987057693) (lf 3277149) (lf 51129237069845)) (node (lf 16040468655) (lf 61029808136231) (lf 138549740404776) (lf 16040468655)) (node (lf 2621488) (lf 2089207) (lf 2621488) (lf 2621488)))) (node (node (node (lf 11074183301) (lf 127008023109831) (lf 1144052860663316666) (lf 11074183301)) (node (lf 10182728842672787832836) (lf 123709085556937) (lf 3424553) (lf 10182728842672787832836)) (node (lf 125905424130181) (lf 69825498701911) (lf 3211631) (lf 125905424130181)) (node (lf 1387141674136125460) (lf 15638241481) (lf 125359358771296) (lf 1387141674136125460))) (node (node (lf 13355835527) (lf 1044949476249747592) (lf 210015244730478) (lf 13355835527)) (node (lf 204823) (lf 14765670596) (lf 3506487) (lf 204823)) (node (lf 126455515512999) (lf 1144037465621479630) (lf 3408255) (lf 126455515512999)) (node (lf 4094124059) (lf 138554371571884) (lf 4094124059) (lf 4094124059))) (node (node (lf 92918464454789) (lf 14832771277) (lf 17249067233) (lf 92918464454789)) (node (lf 153933305790472) (lf 14967087323) (lf 3195211) (lf 153933305790472)) (node (lf 12483674284) (lf 15436906723) (lf 109961632350236) (lf 12483674284)) (node (lf 139100906021045) (lf 811059) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1543675923) (lf 14966989007) (lf 3383707) (lf 1543675923)) (node (lf 121508719730843) (lf 139103322218715) (lf 3408225) (lf 121508719730843)) (node (lf 1450033) (lf 131407277777095) (lf 123157382692916) (lf 1450033)) (node (lf 13758963909) (lf 17114783959) (lf 13758963909) (lf 13758963909))))) (node (node (node (node (lf 1204359) (lf 13758931077) (lf 8389615707) (lf 1204359)) (node (lf 14161191059) (lf 14966972559) (lf 3408153) (lf 14161191059)) (node (lf 157236471218198) (lf 15101304989) (lf 3375461) (lf 157236471218198)) (node (lf 97318524493969) (lf 9076870068535266394278) (lf 117661166649416) (lf 97318524493969))) (node (node (lf 2617319431) (lf 1035945575865442438) (lf 1711436585126035516) (lf 2617319431)) (node (lf 10537345173) (lf 1728595) (lf 3309867) (lf 10537345173)) (node (lf 1026919682631049348) (lf 6376087639) (lf 3539315) (lf 1026919682631049348)) (node (lf 12685058197) (lf 1941613) (lf 1867876) (lf 12685058197))) (node (node (lf 1122313) (lf 1695949) (lf 141304358953199) (lf 1122313)) (node (lf 188423) (lf 1540282755446358086) (lf 3440961) (lf 188423)) (node (lf 1333088032240467976) (lf 193520556818512) (lf 92368640737296) (lf 1333088032240467976)) (node (lf 1548349) (lf 1648386740299874350) (lf 1548349) (lf 1548349))) (node (node (lf 95118293082253) (lf 15906611405) (lf 3227907) (lf 95118293082253)) (node (lf 3959660571) (lf 14698569883) (lf 3293521) (lf 3959660571)) (node (lf 11611185293) (lf 130307766132933) (lf 138548935098396) (lf 11611185293)) (node (lf 139100905906333) (lf 2023635) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 2483200005) (lf 47834058006599) (lf 8255135803) (lf 2483200005)) (node (lf 15944596496403) (lf 53331750412361) (lf 3522841) (lf 15944596496403)) (node (lf 123705863938193) (lf 16980353181) (lf 3359079) (lf 123705863938193)) (node (lf 417811) (lf 9076870067985174806694) (lf 1638472) (lf 417811))) (node (node (lf 2617434119) (lf 1477224663142137864) (lf 1153060609606910172) (lf 2617434119)) (node (lf 12147990677) (lf 1794259) (lf 3424565) (lf 12147990677)) (node (lf 2751782919) (lf 140202833862875) (lf 3219847) (lf 2751782919)) (node (lf 20804157462) (lf 1639370194458083372) (lf 139653412798566) (lf 20804157462))) (node (node (lf 22541666230281) (lf 5436448837) (lf 9445881521099734106302) (lf 22541666230281)) (node (lf 83573018345606) (lf 1108007568553951430) (lf 3227973) (lf 83573018345606)) (node (lf 11342766217) (lf 1153045214564942032) (lf 123155503644696) (lf 11342766217)) (node (lf 4094074925) (lf 140203773255855) (lf 4094074925) (lf 4094074925))) (node (node (lf 113809185431687) (lf 5436465223) (lf 3326211) (lf 113809185431687)) (node (lf 119859250946194) (lf 53332555816989) (lf 3490135) (lf 119859250946194)) (node (lf 1433647) (lf 1062977070778040484) (lf 117659019165736) (lf 1433647)) (node (lf 21475328048) (lf 1859795) (lf 21475328048) (lf 21475328048)))) (node (node (node (lf 13221568645) (lf 127008023060679) (lf 17114816731) (lf 13221568645)) (node (lf 29139004497941) (lf 12396576851988690042896) (lf 3309863) (lf 29139004497941)) (node (lf 29140078370853) (lf 53332690034775) (lf 3178861) (lf 29140078370853)) (node (lf 102266662445202) (lf 15638257865) (lf 1753174) (lf 102266662445202))) (node (node (lf 13355786375) (lf 1044949476249747652) (lf 1153060608667254972) (lf 13355786375)) (node (lf 1677910035) (lf 14698569875) (lf 3408183) (lf 1677910035)) (node (lf 127004935774343) (lf 140202699612375) (lf 3539325) (lf 127004935774343)) (node (lf 1482905) (lf 130307497500845) (lf 1482905) (lf 1482905))) (node (node (lf 110510650499207) (lf 7315497029) (lf 9408965512754617893054) (lf 110510650499207)) (node (lf 1261021641035644936) (lf 1108007568553853078) (lf 3424585) (lf 1261021641035644936)) (node (lf 1433773) (lf 1153045214430625952) (lf 138548666662936) (lf 1433773)) (node (lf 8389107757) (lf 1007699) (lf 8389107757) (lf 8389107757))) (node (node (lf 7674566190327676371080) (lf 7449862223) (lf 3482023) (lf 7674566190327676371080)) (node (lf 51131384569883) (lf 68725718491165) (lf 3293533) (lf 51131384569883)) (node (lf 12819226791) (lf 1612349146651181126) (lf 139649252048936) (lf 12819226791)) (node (lf 21475328048) (lf 2023655) (lf 21475328048) (lf 21475328048)))) (node (node (node (lf 13221666949) (lf 127007486173319) (lf 2072701) (lf 13221666949)) (node (lf 10182836931262867980292) (lf 123709085556881) (lf 3457321) (lf 10182836931262867980292)) (node (lf 125906229502117) (lf 6510338135) (lf 3285391) (lf 125906229502117)) (node (lf 1387137825643986964) (lf 15638241449) (lf 126458870415456) (lf 1387137825643986964))) (node (node (lf 11208417415) (lf 1044949476249731208) (lf 210015244730462) (lf 11208417415)) (node (lf 5838675991) (lf 14765670548) (lf 3522871) (lf 5838675991)) (node (lf 1384489) (lf 1144036915530088654) (lf 3441023) (lf 1384489)) (node (lf 11585104750433446281242) (lf 1957999) (lf 11585104750433446281242) (lf 11585104750433446281242))) (node (node (lf 110510650499205) (lf 15906513101) (lf 17249050849) (lf 110510650499205)) (node (lf 153933305774088) (lf 14832853203) (lf 3244363) (lf 153933305774088)) (node (lf 4094042157) (lf 1876069) (lf 117658213859356) (lf 4094042157)) (node (lf 139100906021021) (lf 679987) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1812111379) (lf 16040730831) (lf 3293455) (lf 1812111379)) (node (lf 103914654638229) (lf 16980353243) (lf 3440993) (lf 103914654638229)) (node (lf 3288719401) (lf 128108608413863) (lf 126455917625396) (lf 3288719401)) (node (lf 125907840344261) (lf 16577781975) (lf 125907840344261) (lf 125907840344261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fa2dac52b09fd 0xf5c21f45b7880a 0x16403080088b73 0x142629985088b77) (w 0x121423e84e90599 0xb322dec31f01ba 0xce416745bf863e 0x14ec27445c187fa)) (q (w 0x6c22e2c4d50b87 0x144c25e837b07ba 0x13b4277847708f2 0x11de1088131059a) (w 0x12142e3c53b0969 0x62c06c81af0b93 0x173619185b68b97 0x13f42e7c5330a61))) (q (q (w 0x1ac037807889fb 0xfac22645d1849a 0x20c07545d387ce 0x170c242408381f6) (w 0x10fc1ec81ae81f7 0x11e429f84bd0bab 0x175e27584ef08ea 0x222ecc3df0591)) (q (w 0xafc00f85db8146 0xfac15f45dd857a 0x6ba2f0c42f0bbf 0x179606485e38316) (w 0x14e22f3c411085d 0x175c16445e98a76 0xb441f382d68bd7 0xb5e10182c085a3)))) (q (q (q (w 0x2fc2df45ed8162 0x17be22c85e68b7f 0x13122f8c3e3085d 0x14bc26e45f38a66) (w 0x17d6208843289bb 0x14e42fbc53b09f5 0x100a2fdc3470bf3 0x14ac25745fd88b2)) (q (w 0x144c29284ec895f 0x18062e384aa8bff 0x13a2301c3a106d9 0x140c28045f78bee) (w 0xd1c302c4c90a03 0x7bc2f984ac8c0f 0x182610b82d483df 0xaf2305c3d70875))) (q (q (w 0x1044218460d83fa 0x184629d84c28c1f 0x130a22dc45b0be9 0x7f416146138b8e) (w 0x185e25a81ac8c2b 0x91425384f909c5 0x294004461982aa 0x55423884a88c37)) (q (w 0x187615682be8953 0x10ca30fc5b9058d 0xc3c15f462183ca 0xc04186824c8c47) (w 0x8ec12d823c8c4b 0x18a629984ac8c4f 0x143a308c6110a71 0x102c21f450f8a76))))) (q (q (q (q (w 0x129e25381548c57 0x93222dc30508b5 0x18be16e862d84c2 0x22318c5b90591) (w 0x7ca319c0cd0196 0x18de0d886358c26 0x1772257c4af0a69 0x11f430b45358c4a)) (q (w 0x12be25784248c2f 0x7ca30dc0b10c35 0x11ce2568473098a 0x18ee0c58639833a) (w 0x6aa31ec09703a2 0x9740f5823f002a 0x240fe82c30616 0xfc415782b1049a))) (q (q (w 0x64c17083f2802b 0x80c0fe8009049a 0x186c00a82c1057e 0x9341868614802b) (w 0x284004463f855e 0xab416946418152 0xb0431782be8c87 0xab416986410c5f)) (q (w 0x65c21583f28c8b 0x191407080cb057e 0x4ec0ad8645855a 0x192631a81ac8c8f) (w 0x7cc298c5f30a61 0xfcc21582be8be7 0x193610083708c97 0x5429a80af0c7d)))) (q (q (q (w 0x5609d815702b6 0x52257c4af0335 0x137428e4015836a 0x187a26ec3c5048a) (w 0x11d423c853f09de 0xc740d684b9097a 0x11e60e9864888eb 0xb1c29f852b09d5)) (q (w 0x11d41ec83df087e 0x14ac26b4475863a 0x104422644d789fe 0x12e629584b889d7) (w 0x10fc0d6861f8a7e 0x151602885448c7f 0xdb41b881690779 0x78e0f1815c8c9f))) (q (q (w 0x78a328c52b0939 0x82432741e383ba 0xb1e18e82c68ca7 0x6b232ac3b306d9) (w 0x79c0ae46578316 0x4641b241df83be 0x11be238846e83cf 0x13ba045c1930115)) (q (w 0x13be25e84718a06 0x18fa32cc4050849 0x7ca32dc4050646 0x1092302c3430c0a) (w 0x17dc1a145f38be6 0x100a32fc5bf0cbb 0x198e1bf866187ee 0x11e2332c5310845)))))) (q (q (q (q (q (w 0x30c16644798316 0x13be27781b08ccf 0xc74061818b059a 0x16f605f85bc8cd3) (w 0x19ae21385cf090d 0x2247c47b091d 0x8b2233c46908ce 0x16d424e446980a6)) (q (w 0x128623d84a0893b 0x12ca25fc47b097d 0x12940aa447b88f6 0x12ce26f8244894b) (w 0x137e0f081db02b9 0x16aa2dac0530ae5 0x16c2336c5a908b2 0x19c62d9866f88b2))) (q (q (w 0x12b62568533090d 0x122c26cc52509b1 0x19ce1ec843e8a67 0x12d625a8539035a) (w 0xdba29cc4c703e9 0x2f40d94675876a 0x19e62e480dc8cef 0x118e23284630001)) (q (w 0xb2a232c525093d 0xc7c32f449f89de 0x1226295848889df 0x14ae18e865d058d) (w 0x93232ec411089d 0xafc130865f85fe 0xc2c32f467b8582 0x7cc0e885808cbf)))) (q (q (q (w 0x159425a847d0986 0x165a25ac1290646 0xc3c2ee867d855a 0x83423a8043096a) (w 0x198c20f86710252 0x5610a8014896b 0x522eec41f0ce1 0xe041bf804307ee)) (q (w 0x88c156867a802b 0xf7c30b84fa8cf7 0xc74175852b0686 0x163a295c20d0b2e) (w 0x13a423e84d508d2 0xb0c15381f9058e 0x10c30d852b057e 0x87410681290b2e))) (q (q (w 0x10c30d80150cf6 0x155433184b50bba 0xb1c0da8572858f 0x13ec1a142c7896a) (w 0xafc17584ee88d3 0x155410683eb0b2e 0x12d6104837088fb 0x11f422b84610805)) (q (w 0x186c1c1837f07ee 0xa040bb8341058e 0x64c06743838446 0x98412682e107e6) (w 0x18bc15f82c105a6 0xe041fb821d055a 0x541c180430c36 0x14c06e40158086))))) (q (q (q (q (w 0x6d400a813a8707 0x10142f940158086 0x11f604c80de88af 0x19240e885350acd) (w 0x10c094818b08f2 0x1356163821d055a 0x196a274c6690b31 0xb1c26a84e90316)) (q (w 0xb1e10681290aaa 0x18e226ac3d90849 0x11e2274c09703a6 0xb1c33884ef8252) (w 0xb342fb8346858f 0x15bc18e85768a57 0x5416385808a6b 0x87432240158cc6))) (q (q (w 0x56c2c284750af6 0x6e42c1813b08b2 0xfdc0948403036e 0xe041bf8043041a) (w 0x6e432342c7802a 0x10c1fb821d0806 0x66400a838106fe 0x11d42cb42c7858e)) (q (w 0xb1e1638129041a 0x100a1c0c2b10c45 0xdfc1fb82c70ce2 0xd0421c8460858f) (w 0xfdc20182c70ce2 0x11cc0cd42c786fe 0xb1e27782c686ff 0x1602239c18503ed)))) (q (q (q (w 0xb1c00a84ef836e 0x7d430981b2802b 0x16cc22e85a0858f 0xb022bdc0150cc6) (w 0x19e433b4583855a 0x1862309c0bd0bbb 0xe2a073c0e701d2 0x3a61fb839106b6)) (q (w 0xb3a317c3cb02b9 0xcb416746458662 0xad416a46478566 0x198e15682d48cb7) (w 0x13e029804f0a91 0x16da2a4c28307a5 0xe9c21846698656 0x144e29285128cf3))) (q (q (w 0x10da285c5250a15 0xdc1c54525860a 0x19fe12f83568cf7 0xb42237c46f0001) (w 0x184422046818666 0x1a161ac83788d07 0x152a343c21b0479 0x13342654689830a)) (q (w 0x8441ac837a8997 0x34c00380d08d17 0x34e18282be81a3 0x115224ac4cd0929) (w 0x100a229c45307c6 0x3240d9445587f2 0x11b62368000899b 0x552000c46b0001))))))) (q (q (q (q (q (q (w 0x13040df41558946 0x11ae26d8244837f 0x912251c4e10489 0x139412244c189c6) (w 0xf8629383e0848b 0x6fa248c53b0921 0x140c24641bf8a76 0x124e2818492891b)) (q (w 0x552235c52d08d5 0x14a426741558a5e 0x628f8000899f 0x11fa251c51f0945) (w 0x13e4268447f89f2 0x136e27c84e689a3 0x11b2270c4f909ed 0x13e4260446d89f2))) (q (q (w 0x138e00185d08983 0x13960e881d30acd 0x6ba273c0c9035d 0x93227bc543097e) (w 0x10ca27cc32f066a 0x147e1dd850382d6 0xb0c293c26307d6 0x14a618285e1057e)) (q (w 0x13ac228817b03d9 0x7642ad452d8822 0x147c217452f83a6 0x14ee15e82630a3f) (w 0x11422adc1690775 0x2e423345678822 0x18ae18c862a8ba3 0xd0a346c1310d09)))) (q (q (q (w 0x63c0d745f98bf2 0xc641a1468f8172 0x1a4e1ef81ae8d23 0x1a42000c0010905) (w 0x2bc15f42ef85de 0xdea348c30f0907 0xc8c22046958262 0x1a6613384328d2f)) (q (w 0x183234dc2130b81 0x2c415f469d8616 0x30606085d08d3f 0x39a2e8c0bd035d) (w 0x42c083869704f2 0x12f425c84930a7e 0x17a424240e78646 0x50c1ec80d7087e))) (q (q (w 0x2340738677035e 0x2f417582f3057e 0x125408340e78646 0x17a42ea42798a86) (w 0x141427d84bf0973 0x120e15684828a7f 0x10f22eac3ff059d 0x85c16746a182e6)) (q (w 0x5841d846a387fe 0x7ec23784d28763 0x15a6348856889a7 0x27a352c15f084d) (w 0xc41bd40018002 0x5cc0b886848063 0xbe0178030813f 0x12ca018c2530761))))) (q (q (q (q (w 0x90414b4253851e 0x23c17c42418486 0x12cc251846709ea 0xec6206843e8487) (w 0x51a206c273068d 0x5843524685801e 0x1a9e05880088d4b 0x1aa616082610625)) (q (w 0x129a291c5230789 0x8ba355c17f0306 0x10fa26bc34709ae 0x10fa356c4c30bd2) (w 0x132c0f945f98bf2 0x1ab635681f28d5f 0x7d2358c3b10c31 0x60c07346838d06))) (q (q (w 0x171c25c40e782fe 0x1ace1f582bc8973 0x110c23f85210789 0x4c409583d900da) (w 0x42c33b81af005a 0x121424885c70bd2 0xdea016c0bd01ba 0x4c41ac868d04ea)) (q (w 0x9d615686a280db 0xf1633b861f0b99 0xafc16082610415 0x11fe00280a50887) (w 0xb4c1678041019e 0x19da290c3f9055a 0x132c25f81f50286 0x148606a85208287)))) (q (q (q (w 0x173615f862d0581 0x17ca316c4bf0a29 0x7ca2f9c2f503b2 0xc6426046658cca) (w 0xc6425946a38642 0x103408543198642 0x1214244849109fe 0x14e2206c0bd01ba)) (q (w 0x3740168489030a 0x1262016c0bd081a 0xbac30e440d8c2e 0x11643074539811a) (w 0x185e029858e8c1f 0x41c0f980f70685 0x122424884c709fe 0x2bc06e8565090a))) (q (q (w 0xcdc19c85cd017a 0x16ca27fc2ad062a 0x185c18a84ff005a 0xa4c1a4402d8a42) (w 0x13fe109824c8527 0x9cc14b84db094d 0xd140c683a90756 0x14040d7810b0842)) (q (w 0x150425f84950b9e 0x16dc09585430a7a 0x2f41918405078a 0x7f4180824c84e7) (w 0xab405782c10c3a 0xa5e156869b0aca 0xd0414b856908c1 0x1a442b24297855a)))))) (q (q (q (q (q (w 0xab414b843908c2 0xea601682978682 0x108626185c7035d 0x7642f981f307b2) (w 0x9ce17a827287b3 0x50c08380f301ad 0xd82079c0bd092a 0x9c41ea86b1049e)) (q (w 0x14342a18697087e 0x146c120803101e6 0x72c35584a909b6 0x60c0bf82730646) (w 0x19ba018c0e7068a 0x11241c640e787b2 0x39a079c21704ea 0xc40fa40e7817a))) (q (q (w 0x130c24284fb03e6 0x169c2d983230972 0xab41148031817a 0x50e01683a901ce) (w 0x4ea120c2ad0bd9 0x93e1c5838502f2 0x9ce11e86270549 0x8f2073c0e7052d)) (q (w 0x9ce167827304fa 0x64c052835d0c95 0x19413982170012 0x9ca14bc2ad0482) (w 0xa5c10c82d50066 0x35415680e708c2 0x10041fc813f0682 0x4c41e2407380e6)))) (q (q (q (w 0x50c039802c81cf 0x12e426181f480e7 0x9ce05282c08287 0x147408381bd02a9) (w 0x60c16783c7062a 0x7d40f9820d02fe 0x130c036868d06f6 0x12f42e385130926)) (q (w 0x4c41ac81b30976 0xfe42d385ad017a 0x5561568439072e 0x86411882730011) (w 0x100a0c1c241055a 0xf420aac3f902aa 0x1a6430741bd82f6 0xb40398154852f))) (q (q (w 0x16b407385b082ab 0x1cc20183970b66 0x39e0aa802d07f2 0xc21b0c1c70cf1) (w 0xc5405a8143030a 0x15940c182cf05aa 0x1a4415682290b66 0x100c0aa80e7055a)) (q (w 0xb601683f900e6 0x10ea018c2b50011 0xb42cb4073880a 0x39e1918682805b) (w 0xf4a0aac3f50bf9 0x98c105418384fe 0x42e05e810a8753 0xe1a1e2c337059d))))) (q (q (q (q (w 0xfd421c83850af6 0xf660e98422878f 0x10ee1be82830449 0x49225dc2fb0499) (w 0x40403544db8402 0x1ec0b2801904d2 0xc14161401980ee 0x4061b3851e80ef)) (q (w 0x19ea0b2c43b0899 0xbd42ba4269806a 0x14761eb82c88a37 0x14861a185f70591) (w 0xb5416982810449 0xad61fc82b50a7b 0x150601083690249 0xe1a26dc20309b5))) (q (q (w 0xdb200ac385002a 0xb0a2b4c39106b6 0xd6c00a457b89b6 0xdea2e6c3f70722) (w 0x85c11b45f38bfe 0x17f615682bc8bef 0x41a30bc2010579 0xd641b140f781ee)) (q (w 0xc5c15485208c97 0x1a940fb42ed85da 0xc5e06182ca83ef 0xafa337c35b07e5) (w 0x175a00fc2bd003e 0x80c1614679863a 0x8541c2467b815a 0x114a341c3fb0792)))) (q (q (q (w 0xffc16a468d866a 0x1a960b481228d33 0xb02304c3ff0c11 0x85c11d46b18402) (w 0x1ade18784348d6b 0xb5235cc47b0a19 0xb4a35dc2d30502 0xc2c30e46bd87f2)) (q (w 0x1b060c585d08d7f 0x1982361c30f0c39 0x98416046c5872e 0x1aa415f46c7857e) (w 0x12c428583648d53 0x142e10e85c08963 0x8b2210c42103e5 0xe4433046c989b2))) (q (q (w 0x11741fa84028d97 0x1b3e15682ce8d9b 0x106167804105a5 0x12f2368c3f9055a) (w 0x174408384938926 0xa141e945d1817a 0x1b4e1c583850272 0xb4413e82b30499)) (q (w 0xfe411e862705aa 0xb42313c035007e 0xe2c01f86810da6 0xb52340c3f90442) (w 0xedc09146d5807e 0x1b660c1823c8daf 0x14c11685c5062d 0xf9c1b38402845b)))))))) (q (q (q (q (q (q (q (w 0x114203bc5e100ee 0x6720dec44d037a 0x4f402245c58316 0x4f6156869c808b) (w 0xab436dc0a70c45 0xb9c17182be8dbb 0xf8c1f5804085cf 0x1b860ec81f28dbf)) (q (w 0x1ac2371c2b1057d 0xcc42ea46e58562 0x10ba2eac21d055a 0x96c12f82bd07d6) (w 0x1ba606185e28dcf 0x1b9a375c2b30081 0x189c1c546e784ba 0xe5c10b83f9049e))) (q (q (w 0x17ee2fd84408c4f 0x8da23ac13108e9 0xc7c1a146ed8402 0x1bc610085fc8ddf) (w 0xfbc1b886a506d9 0x1b9605086e48d4b 0xcf2379c3050579 0x17c11c433d8492)) (q (w 0x1bd62ec81b080bf 0xb4416982210061 0x5d41e9403187fe 0x96416c82448def) (w 0x1bee01081228df3 0x1bf615880a50115 0x1bfe14c829d0499 0x30c380c5d9035d)))) (q (q (q (w 0x572381c5c30b8e 0x10cc217816b0382 0x25c18785648e0b 0x3c23786f88e0f) (w 0x66c212819d0846 0xff415983c4833b 0x1836181860c878b 0x182c16446f987de)) (q (w 0x1c2608f86748c17 0x10f2385c2ad0d61 0xa0c111470d8c3e 0x4dc10d838a8e1f) (w 0x1c4e12f836c8e23 0xbe238ac27d06ad 0xab416b471784a2 0x1c6615680d285af))) (q (q (w 0x5235ec2ad0d79 0xfdc337401587ee 0xad600382b48e37 0x3ca14bc411052d) (w 0xf941c640f387fe 0xac423f43898712 0xa5e22c8296871b 0x79a23fc0810cb5)) (q (w 0x177c31041e786b2 0x15322efc30f015e 0x195a2a2c04f0a8a 0x512310c131097e) (w 0x27e098809f081a 0x44017807d08d9 0x171c0cf83650362 0x126c24c86290a12))))) (q (q (q (q (w 0x4c408c83590316 0x8ac12b81fa8023 0x14341b28363001a 0x134400881470c42) (w 0xd64098837b094e 0x3608c818b013e 0x4620782ab07c1 0x95c25984cf03f5)) (q (w 0xbc00884d2805f 0x8ac12b8161001a 0x1884286836506c6 0x51c014814500da) (w 0x461ac813106f6 0x1bd2017c263086d 0xc5a036c5c70b86 0x12c40cf407d81f6))) (q (q (w 0x841b4820a813f 0x516108837681f7 0xb2a06dc0c301b5 0xc7c2cd41478422) (w 0x11141f941618646 0xcac31841fb888e 0x18bc1c7422b8192 0x1c541a9425787f6)) (q (w 0xb2e22c84ea8557 0xd961ff82170c8d 0xb2202fc20300bd 0x1862193c0bf064e) (w 0x932192c3250652 0x372194c29f0536 0x9441a14369817e 0x1b742b24377868e)))) (q (q (q (w 0xfee1e085ac87c3 0x18e2206c2030475 0x4ca207c3230ce6 0x13d2099c46d092e) (w 0x125e38b84478946 0x41c084802b08dd 0x1c5c04d80f50126 0x9c4122846b09e6)) (q (w 0x12441a1834706ee 0x7cc26485010986 0x11042db862b081e 0x1abc2a1402b8646) (w 0xb2a015c02b020f 0x11bc122410987ea 0xbe130802e84e3 0x8e20cfc119033d))) (q (q (w 0x7c009834384ba 0x412009c1fd0d8e 0x7a20b6c16d02d6 0xe2a207c15702b6) (w 0x11ae1ff81370442 0x11be10180a90585 0x12461c380430709 0x51224cc1310cad)) (q (w 0x1bec1b6414587ba 0x3240a1449b86de 0x19e41664143863a 0x1a4c18b42cd863a) (w 0xc14156801e8947 0x133e02186d48963 0x1102268c6350dd1 0x30c33c85d909ee)))))) (q (q (q (q (q (w 0xdd431f44d3863a 0xc7433c82cd0bb2 0xdfa1bac0c309a6 0x82c15e44d38316) (w 0x29c18944f3803e 0x13da27ac2bd0582 0x16dc2eb84f78bb2 0x4640cd45098186)) (q (w 0x176618e86668b37 0xa4411782550691 0x8be029822e8c33 0x4be252812f08cd) (w 0xde2310c1290365 0x324380437987aa 0xbc414943d5863e 0x118c240809c8527))) (q (q (w 0x195c0a0819a813b 0x132c25f847b03e2 0x49e09381508283 0x66e0eb83ab0845) (w 0x48a178c00b0d09 0x3e40f94481876a 0x9ac0b683ba81f3 0x11320b6c105086a)) (q (w 0x73c253426b87d2 0x1a41dd41cf8392 0x19e082843500ce 0x159c32e82850675) (w 0x4160f1843280d3 0x51a317c549070d 0x11642fa45ff8bfe 0x18d608d86748beb)))) (q (q (q (w 0x3622f9c5f3062d 0xed40ae463f8186 0x191e124833e876b 0x196e1b782630779) (w 0x97c19fc33f069d 0x147c21782470492 0xa5c1dd860e8ccf 0x183e18f85208777)) (q (w 0x6ba342c19102b9 0x13b425f8513028a 0xb2c1df814709e2 0x9ec113414587ea) (w 0xe220a3c23b047e 0x362165c20d077e 0x143c00844ed890a 0x52e24e814a8023))) (q (q (w 0x143428384a10021 0x62c1ac811906c6 0x113c14285668023 0x1c3c12743638822) (w 0x144e1ce8402893b 0x12061b6848106e1 0xe2a01fc03f0715 0x7fc32a45678c5e)) (q (w 0x18be308867283ff 0x48a32ac64903e6 0x4a416546738006 0x11d610884748597) (w 0x147a1e8c3d10cb9 0xed232ec42f0cfe 0xc4421743b5882a 0x97c28f43118766))))) (q (q (q (q (w 0x10cc1da84368cff 0xd8c1e843b583be 0x7a60e081e887a3 0x121221bc67f085d) (w 0xc241da467f8e06 0x18be31786388d27 0xc9a357c3c90ba5 0x2fc30742a98552)) (q (w 0x183e22f86c4864f 0x167206dc05301b5 0x11d42d646d588ea 0x180424c46f58b42) (w 0xdee316837a8933 0x127a300c62f03e5 0x17ce06185f307ba 0xd6c1c883c9078d))) (q (q (w 0x42618a81088c5b 0x16e2317c21b0011 0x117c20145b98a86 0x1c06209851e8df7) (w 0x5a4216801d0af5 0x1934201836d0902 0x28c1c044818402 0x7600e82c28703)) (q (w 0x179a2bdc209096a 0x1932281c4110a06 0xb22387c35b0726 0xe3a2dcc31d0b72) (w 0x49a38ac18304f6 0x47425a412782ae 0x754253411d86b6 0x96c10541cb8396)))) (q (q (q (w 0x1b4165860a83ab 0xfdc37d42cb8bb2 0x12142e385e2894f 0x182e06185d98c7e) (w 0xb2a38bc5c70bc9 0xc7406185c30bd2 0xb2c0aa85848597 0x1bec2be80d9090a)) (q (w 0x30c30583f70732 0x1b142c4460b8376 0x1c7e1cc81ba8e3b 0x1782305c60b0aa9) (w 0xc3c31182c30a4e 0x188e12386468a4f 0x11a2323c2050499 0x1b2c2944469863a))) (q (q (w 0xac4004472188be 0x8fc15f821b0406 0x22391c397047a 0x5c1f782b104d2) (w 0xe5c39182bf0586 0x150c115472387ee 0x178c25e84bf08e2 0x90a115c5810186)) (q (w 0xd1c1bb802904de 0x16fc15486ef01ba 0x14041628161017e 0x139a014c48d08e2) (w 0x168c0c58029097a 0x1c8404c822b083e 0xcea014c60b011a 0x134205fc2470492))))))) (q (q (q (q (q (q (w 0x15941878433038e 0x25c014841108b2 0x5862c080298c16 0xddc1a382ef04a5) (w 0x2fe05f852c8457 0x15ca0b0c1610aa9 0x9fc12642438d12 0x1c5c261425384b6)) (q (w 0x148a137c1d103e6 0x82c37942a98952 0x199c37383eb06ef 0x2a4072839106ae) (w 0x1bec182845f0c1e 0x166a238c3f70e42 0x62c2cd41ef83de 0x134615782bc897b))) (q (q (w 0x12b42e244e785fe 0x170c1ea44ad81b2 0xabc1f943d58b8e 0x63c03f85d08a47) (w 0x55c0ac81ec80ff 0x17160f483ba8b7f 0x10bc00f83a90579 0x11ec178819e8ba3)) (q (w 0x44325850d0942 0x46098818b0232 0x62c00883610b35 0x1b603684ec833f) (w 0xbc61f183e70ba1 0x127c0d883db06f5 0xc541ef81448363 0x84409884770362)))) (q (q (q (w 0x17cc1ef81b0828b 0x147c13182c286c3 0x6821bdc4110bce 0x4c434541a18d72) (w 0x11de06184ac87b7 0xdde182801f06ed 0x4c41b0c0c306c1 0x4c41088360893f)) (q (w 0x4e410f838e86c3 0xa641a744a1879a 0x13b604080b2895b 0xda214ec29d069d) (w 0x17621b4c703090a 0x171204bc0c3012e 0xfd41b181b70b7e 0xf24084870286c7))) (q (q (w 0x51406e859f090a 0x4262b880530186 0x42404b81b50af9 0x42632f830f0ac2) (w 0x11c407284110cb9 0xdda0a2c529060a 0xfac379437787d6 0x149421983a908e3)) (q (w 0x14360d380b10753 0x167e2b680110af1 0xdda2e8c3050a19 0x10de18284370dce) (w 0x34a2ecc3e30df5 0x11c203bc30500ee 0xc14292843306ce 0xd9e18284330bb2))))) (q (q (q (q (w 0x147a238c67f0c7d 0x11ec0cf45258d3a 0x834251447b8a2a 0x12141c485c70b86) (w 0x30c2ee80dd0252 0x67e24c819e8947 0xd220e5c1cb03e5 0x7d2148c29105e6)) (q (w 0x12660e582f382fe 0x3242eb84f70c61 0x145627d86ee89ef 0x1acc21945d787aa) (w 0xcae19584f68bb3 0x5b2223c44705f1 0x12c23e416d861e 0x29c086816c8097))) (q (q (w 0xe4e1c9823e82db 0x193223ec02708cd 0x2a435244f78742 0x17ce0e881f28bcf) (w 0xfbc1f3839b0e21 0x10d42ad81aa8737 0x182e13184348ab7 0xf6a318c36b0355)) (q (w 0x74430243db88f6 0x11ee2b885350ab2 0x16be2d780110b55 0xdfa302c0110da9) (w 0x158c08c864b83a2 0x11ec2d786050b4a 0x16122b1c2c50316 0x15fc2be856b08ea)))) (q (q (q (w 0x162a2b1c5630ad7 0xbac2b1858d0b3e 0x100c1f382f10db6 0x11d42d5456382aa) (w 0xdfa1edc3db0b3a 0x11ec1ed85a50232 0x15ac1f182c50316 0x15b40cf857887b7)) (q (w 0x71c1ed858d0b16 0xbc421886db05d6 0x55420183e307ce 0x19c20cfc563074e) (w 0x67c2c785730dea 0x67e0dd83a5083e 0xe9422f82f10805 0xb320cfc19f060a))) (q (q (w 0x6dc2aa42cd8186 0x127c2b9419f833e 0x67e2d68211033e 0x30c1ba86790a39) (w 0x67c2c742f1863a 0x1440a58346833f 0x123c2e185b880a3 0x1420a5c0dd090a)) (q (w 0x1212028c185052a 0x30c06e818587aa 0x2fa14ac55500a6 0x2fe28f843303ba) (w 0x2fa14ac2950ae5 0xa542c740bf8822 0x168c08480be852b 0x58414a871d0a9e)))))) (q (q (q (q (q (w 0x2fe0cf83f7058a 0x42618783630cbd 0x92405385c500d1 0xb14281851f06f6) (w 0x10440cf83f7036e 0x29c29340698212 0x2fc03485b28213 0x177c084816080d3)) (q (w 0x4640e884d2817f 0x15cc2d385810aca 0x52a05fc19f017e 0x163c02981098186) (w 0x6dc2b9814b8aaa 0x1a62d08069017e 0x156a05fc14b0b65 0xfac1f886b704c6))) (q (q (w 0x2bc0f286910586 0x4242bb41e5861e 0x2fe2aa85b5017e 0x2fc2b6814b0b21) (w 0x71c01540bf88b2 0x464028854b02da 0xfac0f285a70b02 0x107c338831d0db6)) (q (w 0x15940e8802a80a3 0x14433885810213 0x2fc0db8573083e 0x1462c780690b42) (w 0x1c842e8814502c1 0x1440cf82c508be 0x1a6199864280a3 0x4ba05fc3970709)))) (q (q (q (w 0x102432b812b8256 0x118c06381b2825f 0xebc0df85170256 0xf64212825901ea) (w 0x171c049809b025e 0x45c08c85f30986 0x62c31c818b06fe 0x4be2f984c50b9e)) (q (w 0x19240df81170255 0x3d407c84c306fe 0x115c04d80930316 0x11742d98639080a) (w 0x15942d885a10316 0x6e42b984ef09ca 0xb0c2f382bc8127 0x15cc09785648137))) (q (q (w 0x13bc33884e50372 0x24c1a084610872 0x3d61f2864e8127 0x34c17481c30105) (w 0x10cc17e8413055e 0x20e17e83530826 0x9ec12640d3865a 0x4be00180ce822f)) (q (w 0x2e06e800b01b1 0x9c08584930999 0x1d41a34025804a 0x1c0c24284fb01ba) (w 0x11f406e40758186 0x123c34781b30016 0x9141498505097e 0x129425480750636))))) (q (q (q (q (w 0x7d40eb81cd0302 0x1d606182ed03e6 0x374149802704e1 0x1a3c0d9831b0016) (w 0x171c38184890a02 0x1d426184c70992 0xe12013c0c305da 0x1d61fb835b0722)) (q (w 0x15ba085c39106e1 0xcdc1264145805a 0x1b342a4414b8672 0xfdc1c880e9070e) (w 0x60619886ce82db 0x2cc1ab80ff0751 0x67e1828529086e 0xb3a0d9c3070905))) (q (q (w 0x74c21041bf87f2 0xf4a0f2c18b0387 0x9161c5838502f2 0x93a0dfc333037d) (w 0xe743274271872e 0xa5618382bc8527 0x102138c3f704e1 0xcb402042fd8662)) (q (w 0xd8e20b85228083 0xdc602986c90915 0x8dc1bac7130c9d 0xfa4130860a86f7) (w 0xea605482c084c3 0x3ee36380fb0581 0x18a42e784d50b35 0xf6e03b852887b3)))) (q (q (q (w 0xfac13181010805 0xafc16185e107ce 0x76010801c8203 0x8635882010d49) (w 0x6c21f2c1d306fd 0x27a0d8c1310422 0xa3c295409f86b2 0xa04323431b8636)) (q (w 0xab401882d505ba 0xa14167435987fe 0x93a218c3ff070a 0x874322403f807e) (w 0xac4139446387fe 0x27e08c809e84e7 0x11541cc82b5033d 0xad625881bb08be))) (q (q (w 0xea2085c35b0215 0xc0415f43998406 0xac405282be8753 0x1841c9822688ab) (w 0x92c18940618006 0xe743764227848e 0x38c13d82d08727 0x38e19882ab069e)) (q (w 0x1b3a23dc45d0d5d 0x76422b447d87f2 0x9ae135838e8907 0x142244c53f0689) (w 0x1c0c28a44938d8a 0x12a600180b2894b 0xf6c0cf80a309d9 0x67e22f84b1056a))))))))) (q (q (q (q (q (q (q (q (w 0xfac36f843b037d 0x4ae0c6812a837f 0x21416982e507e5 0x2241f942b58102) (w 0xafc16082e106b2 0xd6c1ff82ad056a 0xf1437582248113 0x1340248466844b)) (q (w 0xb4e2e985c08093 0xa4a170c2eb0bad 0xa4e358820107de 0x11aa172c2470679) (w 0x1a6219ec35b072a 0x20400443598442 0x12a21ffc6d10d7a 0xc64115443b800e))) (q (q (w 0x6f620b81bc8457 0x1144382817b09d5 0xffc30e417b8822 0x1aa18cc2ad003e) (w 0x1ae03c807b021a 0x1ee1ad83950c69 0x6aa20bc0a50355 0x5ae08f836f02d6)) (q (w 0x22233c4b50011 0x152a090c4670242 0x11ae2b9846788e6 0xd8e1e483630499) (w 0x11ce2a286890291 0x42a1b6c64706d9 0xd6c323836d0dae 0x18409144a98722)))) (q (q (q (w 0x1a61fe806880c3 0x7640f885310cb1 0x4761ca811c83e3 0x1da14ec3030539) (w 0x117c1b3407788be 0x2fe1fb80be86cf 0xf6a020c2b30081 0xcd423d42b388be)) (q (w 0xf6e10e8430872b 0x5b2169c33905a5 0x83c18d416d86b6 0x1b6061806c841f) (w 0x1292128c251092d 0xb64212431b863e 0x99c3274407880e 0x10f2212c35b0586))) (q (q (w 0x28c3714107820e 0x5640ad81888147 0x6ac2df81ea8863 0xd4c12e835483d7) (w 0xda6029836888f7 0x185a24bc3070cf5 0x93a252c2af05f6 0x12d61f783e70722)) (q (w 0x17da266c223049d 0x63421044d3872e 0xc54284418d839a 0x135610382c2839b) (w 0x110a0b2c40102c9 0x1a5227dc2ad07fe 0x6c41ee83df0bfe 0x5a412f80608363))))) (q (q (q (q (w 0x42c2b4864f06f6 0x5a6147834680c3 0x9320dec24b0379 0x1662020c04105fa) (w 0x31c04e42fd8656 0x18e4210800f018a 0x1352007c18b07ca 0x63c095409d8606)) (q (w 0x31e05685da818b 0xc7429083d70bf1 0x190416b80088257 0x18520c7c0cd0196) (w 0x84c0c042d78606 0xd6c32d810a8303 0x48e09182138722 0x8040d484250ad1))) (q (q (w 0xd621a3c3910e1e 0x126a1bdc221007e 0x7ca1ebc3d302ae 0x15a20e7c2f3039e) (w 0x15ec329820904ce 0x34a179c39106b6 0x117c2c940d388be 0x56420e416182c2)) (q (w 0xb7c38d43dd8e36 0x87416942df8836 0xfbc01f42d38792 0x874198846305a2) (w 0xb4626486e0807f 0xf7e191860703e9 0x182220dc02d0b01 0x189400f442587de)))) (q (q (q (w 0x5e401a86d888c7 0x5e61ad80e904e2 0x2220bc193082d 0x2c40dd449b80ae) (w 0x70a237c46f0586 0x220e1c18b0186 0x2a4319835986b2 0x16c2054c2ad0142)) (q (w 0x3540cc80290386 0x173c26481f68387 0x7de0eb8487091a 0xeb421384fd0521) (w 0x7dc06e80490966 0x1260eb82f5011e 0x70c047c1b50b01 0x7de129823c83af))) (q (q (w 0x1552007c1d3001d 0x187c2f143ad8372 0xb5418a80b50882 0x1c6a213c3bf059e) (w 0xe220cac415032a 0x10561fb8217084e 0x6ea066c0cd0011 0xc1415986cb0a1a)) (q (w 0x1a32213c45f0c1e 0x62c0a044878792 0x5fc0f783ae8283 0x130426e851902a6) (w 0x10f416c825904ee 0x150c32c84230b6e 0x119a0a9c1410a6e 0x39415941118222)))))) (q (q (q (q (q (w 0xc1421b835681cb 0x183c072c0e502ff 0x165a0f7c45f0d96 0x4441a983330bca) (w 0x12ac31485c7098a 0x9de22e85a7097a 0x74c0c5840502a5 0xf2413d826a82a7)) (q (w 0x9ae1aa847b0976 0x9ac19980c90b2d 0x44432b81af0252 0x12ac31485c7098a) (w 0xfdc13b85a7097a 0x16cc22e81d30316 0xdcc0f785b102a6 0x117436585550b42))) (q (q (w 0x16c41b981530b66 0x15cc2aa85a103de 0x3340184111875a 0x155408884ee819b) (w 0x38405083588223 0x286156861d003e 0xd6c1cb81b700c1 0x65a030c62d0402)) (q (w 0xedc33940e182b2 0x42c32784cd036e 0xd6c1c8862d0ad2 0x32c018415387ee) (w 0xc622482f3019a 0xf6c32382b50011 0x17f430e857b06f6 0xd6c1d683f7055a)))) (q (q (q (w 0x6640dd40cb8722 0x6be15783a8819b 0xd8a0f7c6fd0b01 0x1a140fd40e181c2) (w 0x9a4343426b8796 0xfdc24e83c684ef 0x3240f284ee85b3 0xf921acc5970aaa)) (q (w 0x6dc2c0818b0232 0x2ae055858086f7 0xb541c480b50c41 0xebe21286268753) (w 0x1734365803108c1 0x1554088841f0682 0xdec2d3435986b2 0xeb42aa857306b2))) (q (q (w 0x1b2c0aa803086b3 0x4442d383910b9a 0x81400380e08063 0xbcc0a982d90246) (w 0xfdc0db815500c2 0x17341c8835b075a 0x19b424940618222 0xc403085a90b2a)) (q (w 0xc621c8359075a 0xa5c0c882df0499 0x1c240f1810502ba 0x104422c83cb0376) (w 0xd6c1c885cd0c5a 0xeb401885510aae 0x19d2018c3590222 0x1a2403c806b02ce))))) (q (q (q (q (w 0xd400180e702fa 0xd6c1c880e9049e 0x9fc2d885730b4e 0xfdc1df82890506) (w 0xc42d98359075a 0x18612385550222 0x44403085cd0b4d 0x165418580a080c3)) (q (w 0xeb42d4824d00a2 0x1ae030855506b2 0xab4216826709e9 0xd04065864706da) (w 0x1b2c1c8835b0222 0x32e03580610aaa 0xc12681b70951 0xeb41fb80cb099a))) (q (q (w 0xe441ad80610aaa 0x6dc1eb406180d6 0x1182035c39106b6 0x5e4141824d03fe) (w 0xeb41ad85cd0d96 0x169c1cb81110682 0x193a030c03100c2 0x6dc12482010902)) (q (w 0x1842aa83ad07ee 0x32e2d3839106b6 0xabc0ad81970e35 0xbf4125841307a6) (w 0xc42d98359036e 0x1c08885cd0aaa 0xd6c1c880cb099a 0xeb4030824b0b4e)))) (q (q (q (w 0x10b405040cb87ee 0x184125803100d6 0x1b2c1d681110b9a 0x11842d385550196) (w 0xd0401885a70d96 0xd642d840318222 0x1ae09c825680c3 0x90a065c45902f5)) (q (w 0x130c0fa817d00f2 0xc5413e82870972 0x1aec23e85b3016a 0x93400b821d0a16) (w 0x1afc221801b05fe 0xfdc15685830142 0x184018835f075a 0x1442cb40178152))) (q (q (w 0x18401883ad06be 0x33c35d4017802e 0x5e00b85548037 0x71c1f5810d00cd) (w 0xc3c36d80a70d12 0x192c2b281430056 0xeb408885730232 0x1b1422c85b306be)) (q (w 0x15540db85810316 0xeba018c031002e 0x15540188597031e 0xd642d88017075a) (w 0xe5c0bc8074802f 0xfc37c824c8063 0xe5c1fb862706ca 0x123c05e80d6807f))))))) (q (q (q (q (q (q (w 0xe241df80730a86 0x86c11e8047006a 0x115415f8009011a 0x17b418a834b069a) (w 0x19e12182c680c3 0x8f41508073817a 0xf4c1c48129006a 0x86c00380eb02b6)) (q (w 0x12142f4843c8143 0x2bc05040a9880a 0xbec1f482bf05d2 0x183410d824d048a) (w 0x1b342d981b500c2 0x1b141fb860f0b62 0x18600b8581072e 0x18400484bb08a9))) (q (q (w 0x1862c085ed0c1a 0xe2414580710275 0x2860ec810680e3 0xefc070c4050aca) (w 0x11541a5830700e2 0x5c06a800900ca 0x183c2d886c5036a 0xa6411e86cd0b66)) (q (w 0x382032c215072e 0x165a038c3bf060e 0x23406b80e78186 0xefc0548071057e) (w 0x11c03280350712 0x18414c8215047a 0x183c2d880170bda 0xfc1cb86cd0b66)))) (q (q (q (w 0x1c8a01fc581036a 0xe5c1fb82770d4e 0x932030c2b107de 0x1841388303042a) (w 0xfbc15786ff04ee 0x16040da83f7007e 0x16f42cb403f872e 0x97411f80470b42)) (q (w 0x9c41068215049a 0xfbc1cb81b5002e 0x18615c82ad055e 0x18410d82690475) (w 0xfdc1cb83ef0572 0x19630d82c080c3 0x1c600b80d501a1 0x2412682e30dfa))) (q (q (w 0x85c10d806503fa 0x19603085ed042a 0x1a5c1d8815f0551 0x150c163865502de) (w 0xe2425f81290276 0x1a6c14283a90b66 0xc5416e824d04da 0x15bc1d78275016a)) (q (w 0x6d400b8373005a 0x7f400383f7072e 0x1592054c2730402 0xb1403840eb83b2) (w 0x416165846880e3 0x4ec20b815709b5 0xf24354838901fa 0x93408285b308b2))))) (q (q (q (q (w 0x2a4038808b05ce 0x9cc05281fd0b42 0x1b140da8017000e 0x19403082eb072e) (w 0x97402b82a480e3 0x3ca02bc2370476 0xd1c016856f099e 0x6d400b84590012)) (q (w 0x17b41fb83970d8a 0xe240fb86b48117 0x9d4267803305ba 0xb42b78009075e) (w 0x6d400b808b0062 0xb841cb83f70bda 0xfc038806500c2 0xc601f85a10b02))) (q (q (w 0x19c2030c20308dd 0x14141a4856505ea 0x364242848f0596 0x5c061808d015e) (w 0xabc129838480cb 0x1c615f82c307de 0x19600b80650059 0x16cc1a484590a35)) (q (w 0x121424782cb0a0a 0x3da054c0170c7e 0xd140f98543092a 0xefc29f84c30882) (w 0xc541c485b30972 0x9d4267808b016a 0x2a42b782ad075e 0x2bc38780650ab2)))) (q (q (q (w 0xa34038808d0352 0xfdc22a86c5036a 0x61406b4065872e 0x5c2b9802d0186) (w 0x1c8c023808d036a 0xe5c0328393047a 0x18422a80090b42 0x1154030862f036a)) (q (w 0x16040da803f0062 0x162411685928063 0xb340a2403f8ae2 0xfc00a81650b66) (w 0x7e410482810506 0xfbc15682c30446 0x1a7c05883eb054e 0x5c1fb820d0012))) (q (q (w 0x4ea00ac455036a 0xf24227838f02ee 0xc7433c82c8808f 0x15cc030c02d0186) (w 0x93402385b30b42 0xb0c12782070802 0xa9c1f782af096a 0xfdc34f80b107d6)) (q (w 0x2400a81b5002e 0x30c2f5401588aa 0x1684030856f0a6a 0x6d400b82a7055a) (w 0x1ca023c5b30722 0x4a401a803b00f2 0x56c21883d3071e 0x91c124802f083a)))))) (q (q (q (q (q (w 0x82c12d826507e6 0x110c15e81a5034e 0xc0da8017008e 0xd61fb8391002a) (w 0x3642b2848d05a1 0x30c0a240618b62 0x112c1c7406580c2 0x22e1fb847d099e)) (q (w 0x22c032c0650b41 0x2bc10583f3052e 0xaf404681a5034e 0xc0da80170886) (w 0xd41fb8391002a 0x7840ed806a8117 0x564077406b89be 0x1ac08181ab0a82))) (q (q (w 0x2bc161820b04ca 0x1772035c00308aa 0x10840298095018a 0x30c075858f0aca) (w 0x30c0304095805a 0x83c0244061805a 0xbb404a858f0aca 0xb403080c30b62)) (q (w 0x1440a240498ae6 0x168403580498092 0x22c1f882af055a 0x540da8017006a) (w 0x112417240358722 0x17f41c780618416 0xfdc156847d099e 0x100401a406b8006)))) (q (q (q (w 0x16840168572806b 0x1940da8017058a 0x82c1318401085e 0x110c15e808d015e) (w 0xe4401a83e907de 0x5400181b5002e 0x5c0da8048806b 0x15d401385468093)) (q (w 0x122c2328472804f 0x1e4013804f01ba 0x137c0d5812502c6 0x9a409481390076) (w 0xfbc10582650716 0x110c161807107e2 0x1440618049015e 0x5c06a85a1028a))) (q (q (w 0xfdc00a8003036a 0x1841c4403b806a 0xab423e84cf0bfa 0x5400183f70076) (w 0x118201dc0350cc2 0x7ec38d836f0852 0x198415f81a50352 0xaec318406186b6)) (q (w 0x6a4085406587e2 0x19421a40718586 0xd8c0ae846103ba 0x1c415d820502d6) (w 0x4e403083eb07e2 0xec1ad807501d2 0x541fb80350cc2 0xee3238070806b))))) (q (q (q (q (w 0x1e406e804f004d 0x30c0d5812502c6 0x137c1e58460804f 0x19841c38049004e) (w 0x10c01b803d07ee 0x934132825b07de 0x14400183f10576 0x51418b84f1091e)) (q (w 0xabc01d81f9007e 0x83400a8221043e 0x5c0da82a7006a 0x11c19d85d2804f) (w 0x884013837d0802 0x5401a821f055e 0x164c03e80da804f 0x2bc02485710b12))) (q (q (w 0xec01382c3011a 0x6d400b82a7055e 0xd4110821f041a 0xdc406d4027802a) (w 0x1242b885890b26 0x88410681b5002e 0xaf40fc8015006a 0x9c15f80af011a)) (q (w 0xe4403083868077 0x10c013803b06b6 0x561fb8015006a 0x55c15f81a90425) (w 0x10c323816d055e 0x11541ad8121043e 0x9e1c884a700e2 0x6a40d283dd0425)))) (q (q (q (w 0x2842af4035857e 0x30c033403b880a 0x1ca01dc4e30076 0x5ac0c4803b021e) (w 0xd4401a83f10576 0x128413f83bf0252 0x1d407486d30496 0x16c42d98027048a)) (q (w 0x1a0413484a70d9a 0xe440908071040a 0x115400b83f706b6 0x11aa013c015036a) (w 0x71c21e85430996 0x55c03c81250356 0xe1c2b383bf0dee 0x9a4122803d0086))) (q (q (w 0xc2d983f70802 0x91c12d8265067e 0x6bc1f883ef0416 0x2bc0d984430586) (w 0x16c42d98405004e 0x6d400b80d5084e 0x7d201ac003002a 0x1e40be85b70c22)) (q (w 0xb5408980330072 0x35431182ad0442 0x1b42cb4039862a 0xa04142838f0252) (w 0xb0c1f7824d011a 0x82c15e85fd09a2 0xd3c1ab83150072 0x109c2d8802707ee)))))))) (q (q (q (q (q (q (q (w 0x540da801701aa 0xc2d985810062 0x132c37085648073 0xf62db803b8a86) (w 0x109c2d8803f862a 0x10e2d9801701aa 0x15cc2cb80530945 0x76408383bf0b1e)) (q (w 0x1262b28047880a 0xe4200804309f6 0x35421385b1004e 0x16cc00a81b5002e) (w 0x160401880350006 0x17f413280408073 0x10040244041855a 0x165a021c017069e))) (q (q (w 0x10402183150a12 0x109c2d883f70072 0x540da801701aa 0x160401880350b66) (w 0x10614f81128073 0x39c033404981aa 0x128438a829b0252 0x10041a98049049a)) (q (w 0xaf426883ef0922 0x10f41df83f703f2 0x16dc18a84fb080a 0x109c2d885b30076) (w 0x126001801701aa 0x19c23980c30add 0x128438a829b0252 0xaf426883ef049a)))) (q (q (q (w 0x35400183f70416 0xd4c3288041002e 0x11c0f98401098e 0x16dc18a84fb03b2) (w 0x109c2d885b30076 0x11e001801701aa 0x157c06d8533045d 0xa34023855d0ab2)) (q (w 0xec2db831509f6 0x35421385b10b66 0x2340248003002e 0xd401c81d50586) (w 0x540da80270006 0x1ca01ac5810062 0x9ec13f838f0252 0x6d400b83f70652))) (q (q (w 0x96426e40398b02 0x173c3328407087a 0x130c26285e90972 0x5bc20281f308ae) (w 0x11e13681c709be 0x30c02381cd0085 0x16c40da801706e6 0x93401c85b30b2e)) (q (w 0xabc156809d0356 0x2c400e83f107de 0x115401a80090d3e 0x6d400b80d5084e) (w 0x762c08031002a 0x54123839509e5 0xccc27d4035804e 0x5401385970073))))) (q (q (q (q (w 0x93405780408087 0xd4c0ea84d10586 0x9c00b80d5069e 0x9e00a803508ba) (w 0xc542b983690b1d 0x6d400b8043004e 0xabc04e824c804f 0xd4013869f0162)) (q (w 0x16040188015003a 0x760ec855e802b 0xc142d8830701d5 0x16cc1758456804f) (w 0x9c18285b108ba 0xf2407085b2804f 0x44a01ac5b1077e 0x1061aa828b00de))) (q (q (w 0xa6c34481f10ac9 0x10c01f80408087 0x5c06a85b30ae6 0xfe10f80350b62) (w 0x7141f484a103d9 0xfc27c8487089a 0xfe175803507ee 0x3ec0e283ed03d5)) (q (w 0xfdc1ca8487089a 0x2405880350cc2 0x7201ac6cb071a 0x16cc01d84570cd2) (w 0x16ca00ec5b1006a 0x7418a8335007a 0xc0c0da82eb007e 0x9c18285b1060e)))) (q (q (q (w 0xc0c17d824d0baa 0x9e0a28592803b 0x186424c82ed0981 0x132428285b10aca) (w 0x122c246848f09b2 0xb406180dd041e 0x5c2c785a100a6 0x12e4242402d8ae6)) (q (w 0x2342b9804f01ae 0xc01984430032 0x9f41438115019e 0x11f405a85b3062a) (w 0xab410e86bb0a16 0xbfc1858027049a 0xfdc1c6802d00a2 0x6d400b801d01aa))) (q (q (w 0xb600e85a08033 0xdbc15c81a30cdd 0xfdc215842d0ad2 0xdb201ac39106b6) (w 0x9ac1b182af04ce 0xee1ad811f0346 0x764061866b01b9 0x16c42b2859700a6)) (q (w 0xdbc1d380170b1e 0xd6c17583f70076 0xee2e680350722 0xab400481930cdd) (w 0x1124222803b0da2 0x89c1fb802d0b9a 0xd4179801d08c2 0x6d42b980190d96)))))) (q (q (q (q (q (w 0x662c08031002a 0x193c230862d0c8d 0xb61ad83910d96 0x142c01385d70b41) (w 0xbac12680170572 0xc3423081b5005a 0xd600e830f0602 0x9c15383270b41)) (q (w 0x5c01a85830582 0xc04186802d036a 0xbac00e830f015e 0x9c175831a806b) (w 0xb4126803505a6 0x741878301061a 0x742d08017036a 0x1684061812a806b))) (q (q (w 0x110a013c017004e 0x9c15686bb025e 0xe3412680350b66 0x2bc180830d005a) (w 0xbac00e8019061e 0x5c06a83f7002a 0x560188581036a 0xc9200cc0bd01b9)) (q (w 0x2bc2c0401d85ee 0x534339813a804f 0x66414183cd01d2 0x104c337402d802a) (w 0xecc1264031855e 0xc60cb803106da 0x82a01ac2b10329 0xefc1728389072e)))) (q (q (q (w 0x2422084cf0442 0xc642fe801f062a 0xee2d983f7055a 0x6b425f85430b2e) (w 0x664014818b08b2 0xd7c00b80d5002a 0xf618783810682 0x5c06a871f0cc1)) (q (w 0xf401fc0150332 0xa42fe8596807b 0x5400b80d50332 0x165c110806a8087) (w 0x24021820b04c2 0x5c06a81990052 0xc3c1c08341002a 0x7a021c35f007e))) (q (q (w 0x540cc80290cfa 0x4ca014c01701aa 0xdfc05c80990232 0x5bc0c584210c72) (w 0x10c01181c703be 0x541b980290012 0xf41878381002e 0x60c0ba81268053)) (q (w 0x16c10d823d0712 0xe5c33d81bb0012 0x35401e81290052 0xe0400a8199002e) (w 0xd7c01f8459061e 0xa431e85648053 0x1b02014c017002a 0xc3c01d8543097e))))) (q (q (q (q (w 0x58431e85610702 0xa401f845f08b2 0x66400b80d506be 0x2243234029802a) (w 0x47401dc5fd0012 0xf6c0dd865f067a 0x1674156835b0722 0x35401f845f02c2)) (q (w 0xf600a8199002e 0x7fc01684e70499 0xe441ad870f0402 0x1c018402d80f6) (w 0x9141e9822302b6 0xd4004400786b6 0xf342b3815d026e 0x540cc83f7000e))) (q (q (w 0x47403d839106b6 0x197c01d4007805a 0x1c15683db067a 0xe442e681bb023a) (w 0xfc22c85a706b6 0x66400b80d5007a 0x18da003c029002a 0x2f40e185990a5e)) (q (w 0x7ec1e28085035e 0x2fc1c582450252 0x5c00a818b0332 0x1b141cb83f7000e) (w 0x75c2cb4029856e 0x66406a81bb005b 0x85c018c017002a 0xa61268029006b)))) (q (q (q (w 0x22016c02d002d 0xe2c09b814f081a 0x35401481bb006a 0xfdc00a8199002e) (w 0x1a0c2304029872e 0xe5c00386c50052 0x8f40a781ba8053 0x354142827d0712)) (q (w 0xe5c00b80150332 0xd61fb8217059e 0x20400484cf0829 0xb742d9861d003e) (w 0xb3c01a824d078a 0x541fb82170c12 0xa401883ef072e 0xc600385b08053))) (q (q (w 0x7f42fe825d09a5 0xa6014802d0077 0xb6202870d0bc5 0x30c01881e50029) (w 0x35401481ba807b 0xa600b80150332 0x23415f839b0011 0x11dc18384970146)) (q (w 0x74c31e85970aca 0x66400b80d50376 0x5400380290b62 0xab401a824c807f) (w 0xfc01483650076 0x1c27485b08053 0xd600b80150316 0x14001801b08c5))))))) (q (q (q (q (q (q (w 0xab400b80d507ee 0xdb413385fc8037 0x240448647049a 0xd6c156811d07b6) (w 0x3540dd833d0722 0xee00b80150332 0x234221801b0ac9 0x74c01d82ad0c72)) (q (w 0xd401880290316 0x2f40f2401b802a 0x166400b80150053 0x5c01e801b000e) (w 0x5fc07f845a800f 0x11740f285b10a52 0x5404b855c802b 0x15340da80c30b02))) (q (q (w 0x1b341d1839f0372 0x11440df8452802b 0x5e199845d07ea 0x16c429681c10775) (w 0x6e42a680bd03ca 0xccc00b808f0b7e 0x11741fa80150b0e 0x5636683a3073e)) (q (w 0x132c0f981d3011d 0x16cc18a85b70a86 0x149200bc5b1002a 0xf9c182801b8c2e) (w 0x163c1d1840307c6 0x20a00bc01708be 0xbec27f403188be 0x542d940358632)))) (q (q (q (w 0x11f43068034802b 0x74c22b4035855a 0x540da85810077 0x74c31d403d85d6) (w 0xafc021c08d007f 0x2422a82b10b02 0x8fa023c06300b6 0x12610084a50dfe)) (q (w 0x66c0c6801d08ad 0x165c2b285a70186 0x16dc26285cf0786 0x7cc26185e9087a) (w 0x14ba00ec5ad080a 0x124003801d036a 0x761d18035008e 0x18a42e7819d0a11))) (q (q (w 0xb425b809107f6 0x165c06186e908ee 0x16040c581d3080a 0x28c0048023036a) (w 0x1c01e801d092e 0x163c01a8015075a 0x12b41264015802e 0x117c1828031053a)) (q (w 0x163c00b80150b62 0x51c0018020802b 0xe7400385bb036e 0x4ba001c6e50402) (w 0xfe40c04005800a 0x761248700802f 0x1c1fa832f0379 0x7617f801c8043))))) (q (q (q (q (w 0x197c011c6470bf9 0x170414184ea805b 0x26a018c3fd0672 0x11fc00440358402) (w 0x4e15686c70026 0x4c15e80330685 0xff4126866303fa 0x4e1e282ad0d36)) (q (w 0x89201ec1b30b01 0x2ca023c24b066e 0x2942c040498332 0x1460d38580809f) (w 0x1602030c1910b01 0x186c2c040638d22 0x19e120858080cb 0x7a2035c199081d))) (q (q (w 0x664276406d8332 0x1ce139858080e3 0x160203ac199033d 0x66421d40798242) (w 0xd60cc803480f7 0xa4a03ec2b30b61 0x1f616b807d083e 0x18620c806107e5)) (q (w 0x10403783cf0089 0x18407681ef0012 0x80c15c8231046a 0xd5425683070226) (w 0x8e2020c3350532 0x174c141805f0936 0x44c02082c100e6 0x5400380d1019a)))) (q (q (q (w 0x5c1fa84030452 0x12b4183829906aa 0xb5c010824d066a 0x1f4003835d08ba) (w 0x1e41f786b0802b 0x8dc11f803700ca 0xcb418c402180e6 0xab43068017049a)) (q (w 0xbec00b824c806f 0x11e200bc0370606 0x29c35840378262 0x1161ce823e8083) (w 0x17e37285bb0402 0xd2030c25d0625 0x17c37f8061073a 0x97c1de4035855e))) (q (q (w 0x80427b86030236 0xa030c05f07de 0x1841568035014e 0x8ec12f8116806b) (w 0xfbc10083a10c06 0x17c37285bb055e 0x8ec0ff811680c3 0x80401a839d07de)) (q (w 0x1b94157805f0b76 0xd40558002806b 0x144a001c2ad00c2 0x9ec32f80f50126) (w 0x97410080410466 0x8ea01ac0030c2e 0x2402c8035073a 0x80400183990dca)))))) (q (q (q (w 0x1b940048059008a 0xe00183990402 0x1c2c033804f0011 0xb6018802c806b) (w 0x116427f85130039 0xab434e83f90026 0x761fa80ca8027 0x106350817106f1)) (q (w 0x1764219802f06ed 0x1ac219402f860a 0x172a022c41107a2 0x11b40e7404f817a) (w 0x4fc066404b8096 0x134060822a80b3 0x140406f80d90522 0x23c2b9404d891a))) (q (q (w 0x18613c843e80bf 0x11a033c53b085d 0x21c15a404787fa 0x1060b9804080d7) (w 0xe2037c01700e9 0x6e42b94039802e 0x1d61cf857280e7 0x15ca03cc3a30ae5)) (q (w 0x1742b9407d830e 0x15602a857280bb 0x15ca02dc05b0ae5 0x5442b94081826a) (w 0x107 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1918587496001439842308),(1,15369576601),(2,10201784453),(3,231),(5,153933305790469),(6,108202661339683947062591529),(7,68723033735192),(8,486445391383273513),(9,140204712845513),(10,1148541613527728276),(11,15101255881),(12,18790686728),(13,9445872513898734305481),(14,140204712902876),(15,14765670533),(16,8560320688878599569460),(17,1031445275578392782),(18,423386195406430215),(19,10537312308),(20,8389042201),(21,69825498415157),(22,77380661434350473490129106),(23,9445872501804441862332),(24,9445881522746920943823),(26,1031442525657808948),(27,68726389383209),(28,1148543264406298756),(29,69827377725493),(30,123709487816756),(31,8389042196),(32,14094924830806597050415),(33,10000244789),(34,5192928284428498097129128608366645),(35,1148544363515273416),(36,5756068780064155664437),(37,96724395984564933242273798),(38,129661980063552999189061652),(39,3556974612),(40,12684795956),(42,79723788034088),(43,574471886228703599404045074567),(44,10200981545),(45,110510113611816),(46,79723788017704),(47,426024),(48,572024229193793558),(49,139102315061300),(50,10000318516),(51,9445872513899271258322),(52,140202833797270),(53,9076816018191837995155),(54,860291444220592181),(55,9335079445721561366581),(56,5756068781163868618805),(57,1253416),(58,15638241320),(59,139103590686868),(60,15638011944),(61,702645114753835061),(62,97318524297256),(63,51678724399123),(64,96218475716648),(65,8560081975006121230376),(79,31133566403653505653219348),(99,10537312390),(105,139103322202327),(113,9445746396616157946009),(114,9445872501804441862297),(124,175928101806101),(128,140754468700308),(132,85770430586933),(158,139102650998985),(160,238048294379561),(165,140202699579596),(170,17114833128),(180,1585320401457242185),(191,9445872501804441862304),(208,1607818055877165076),(216,3800421132488621236246),(229,222122824024093),(243,13134545706772720951337),(275,1135030266232430748),(296,4575211414528773963804),(311,5838905373),(328,1585320400316342301),(330,123709152592029),(341,1153045214430617760),(345,16980385940),(375,1585336894333083677),(376,572013784035155993),(392,9445872513899338244253),(396,14899970263),(397,53332488675353),(405,1040471),(432,463918595274252313),(435,139103590686908),(442,9298203974172413665476),(448,16979828883),(449,1261048030589820950),(474,9445872502353861918877),(490,27716755543),(492,126035128835757662777286697),(495,69825498578992),(496,139102650572828),(511,122060220309636),(525,8412152194057900466201),(528,4026941462),(547,4575211414528572620828),(562,3481897),(568,51682885181460),(570,4685936918815998287913),(577,69827377725469),(580,4685909895569302224918),(582,3514649),(583,3547417),(591,463918595072925721),(594,125909182669001),(599,37783433282875301464260644),(600,139103322169477),(604,227057674731542),(608,222657145061452),(613,3547457),(619,3579091732649990455304),(624,3318109),(626,138548934582325),(631,1253428),(647,3383655),(668,14429167637),(670,74357424376962982666748038),(739,3383607),(740,2547993),(756,3383679),(759,140204713017564),(760,1153060609405583580),(761,21475270685),(762,140204712886460),(765,572017632325910608),(766,14765711556),(768,572008833749524500),(777,2550341640),(782,14765711508),(789,210015244525659),(797,4026966036),(799,153937466564628),(803,125908712800453),(805,29140413874205),(812,1711437685778513980),(815,16980353230),(817,135254360244374),(824,17248010364),(827,20804059161),(841,9445872502354197463197),(849,1824027674583752780),(852,9298167939327006572692),(853,222105241526313),(854,69827176415292),(861,1108003719927685270),(865,139102650605716),(870,17114661089),(878,139102650605721),(888,125908847091913),(893,139104731594977),(895,123709689569481),(899,1139532205316579349),(908,139103322169492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2733717,get4 s2733717 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2733717 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x17a042c13f0749 0xab4016408786c2 0x8640198662805b 0xe0405680088067) (w 0xab429e40898d86 0x23e0e984ae8117 0x22048c1d30281 0x17ea004c05500ba)) (q (w 0x156190828f0782 0x10440a5831100cd 0xab420f85b30ce2 0x13c2aa405d8632) (w 0x13e30e808d0dba 0x134264409385d6 0xee4036404d83e6 0x17d422c814b008a))) (q (q (w 0xfe400385ef003a 0x9341ae806a803b 0x1aec09e86f1008b 0x1c403d80490116) (w 0x187400f8073055a 0x24c00383f9055a 0x2f4210406b85d6 0xbac021861c80db)) (q (w 0x1b204ac5b10087 0x1ac04a406d8316 0x4640d081e680d7 0x138435583de812b) (w 0x25e22382f9051e 0x25c128825509ad 0x132c247804a812f 0x1842a180bb016e)))) (q (q (q (w 0x25c20582db0c56 0x14c01581c900aa 0x1c2d6402b8646 0x1560c5809e8097) (w 0x169a030c1e70b4d 0xac2c786f100aa 0x17f436e81f90aaa 0xbac2d8805d01e2)) (q (w 0x7408485b28057 0x14e401585b105d6 0x76025804300d6 0x1682015c0a700b1) (w 0x10e1fc80750df6 0x10e021806f0b41 0x16cc18a81d30c01 0x187404685a10666))) (q (q (w 0xbac04985b10632 0x7f40224055803a 0x12404586bb0de2 0x187400f807b00e2) (w 0xfe400382ad0bfa 0x39200fc05505d6 0x34c2fe80170c8e 0x169a022c45f01c6)) (q (w 0x7e40468647012a 0x17f430e8331065a 0x11427285ad0632 0x7c03985a1000e) (w 0x7600e82eb00aa 0x7e19683310045 0x8e03380310cbd 0x522018c3230911))))) (q (q (q (q (w 0x100a020c12d0082 0xc3c027404580ea 0x15940e8804c8093 0x1c1c30e40498092) (w 0x16cc024804d811a 0x16cc01d85b08093 0x155400e8049009f 0x104415680228093)) (q (w 0x1241fc8459008a 0x15601485b08047 0x3c4007405d8046 0xfc04686a9001f) (w 0x11c2ab8341055a 0x17401180070092 0x11c22c802c8047 0x163c02c8022805b))) (q (q (w 0xe201fc0430047 0x1a43668075000a 0x8c00e804f0b42 0x7c1ff4005807e) (w 0x1200fc4b1060a 0x8e039800580b2 0x74c04885370cb1 0x130c2f983e08073)) (q (w 0x4c42d881ad0b8e 0x1c2d6818b006e 0xc2002c023000a 0x198c11e80b5051a) (w 0x1594044821900b6 0xfe4026863b03a2 0x1401d85b100f2 0x15542d085b3003a)))) (q (q (q (w 0x1552011c005002e 0x1e4011815500aa 0xc011c059000a 0xf842d84031800a) (w 0x4640c580390c96 0x8c2d985a700e6 0x3201bc031003a 0x23c1d585110812)) (q (w 0x4c2d881d307b2 0x1cc08c818b0022 0xc401b804b0b4e 0x1600e80050046) (w 0x1594002826f0b2d 0xf8c1f3801a801b 0x20a008c0790806 0x4e03a83b500fa))) (q (q (w 0x16cc2fa81c700d9 0x16c400385ad05e2 0x168400685b1061e 0x18200dc0050b2e) (w 0x12e42c785070006 0x1cc064831d08ea 0x404161867103f2 0xc3c00d8555014e)) (q (w 0x1c2d685a10b62 0x160028597001a 0x6e01780ff02fd 0xa8c1b580090025) (w 0xaac1ab8311052a 0x2041f183e70be2 0xd9c349804501fe 0x117c18480110036)))))) (q (q (q (q (q (w 0xac15980c70702 0x3400285b10566 0x32004c029000b 0x160048005001e) (w 0xbbc35181690981 0x5c2c740098522 0x3e35d865e801b 0x13ba004c0090395)) (q (w 0x1402f4011800a 0xe74019823a8027 0xfe410080350432 0x1c0164017800a) (w 0x7c38c401b802e 0x7e0088554803b 0x132428280410011 0x123c28785e908ca))) (q (q (w 0x26242848b091a 0x1872011c0170b1d 0xe0c04680b5001e 0x16cc2d6800901be) (w 0xfe401180530aca 0x1c00d82ad00c6 0x742d04009800a 0x4c2d8801f0012)) (q (w 0x19411380568013 0xb0415e820d004e 0x3e1ba83ef093e 0x1403b805106cd) (w 0x1c17885ac8037 0x165c00f801b0b42 0x16ca00dc5b10012 0x762c7839d02aa)))) (q (q (q (w 0x6c00e8005010d 0x242cb85b1003e 0x165a004c0070b5a 0x13bc2a6400d801a) (w 0x4c4309401b800a 0x1c2d6858f00a6 0x7c2cb80170026 0x762778552802f)) (q (w 0xe7401084a50dfd 0x1552011c0050402 0x8440d840038006 0x4c001801b0192) (w 0x14003801d002e 0x84011800e8007 0x2420f8201073a 0xc1b0858f000a))) (q (q (w 0x1c2d68013002e 0x600280008007 0xf2004c0050835 0x242aa4005800a) (w 0x168400180130022 0x8a4006400f8656 0x165c002800e8023 0x1bec0088084800b)) (q (w 0xc003859707f2 0xbac18a83188023 0x10140ec84830d5a 0x142b280110b62) (w 0xcac2cb800f0026 0x11c426180f8800b 0x3e18f831b07aa 0x121403f800b0001))))) (q (q (w 0xc7c00783d508e2 0x9400c40018186 0xc7c00083d5090a 0x2e00285b28003) (w 0x400980030011 0x19da000c5a1003e 0x16b4098863f0b92 0x3400a8007011a)) (q (w 0x4005801f01aa 0x100a004c58f0026 0x1c1fa845d010a 0x42d980130006) (w 0x280090452 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h92 h106 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have good : Claims4 f s2733717 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u106 Z1752 106),(R u124 (R u92 Z3096 92) 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R u101 Z1995 101),Z3412,(R u65 Z434 65)⟩,⟨Z715,(R u106 Z2362 106),Z3762,Z715⟩,⟨(R u32 Z1190 32),Z2636,(R (R Z4046 u56 56) u120 120),(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z71 65),Z1811,(R (R Z3179 u58 58) u64 64),(R u65 Z71 65)⟩,⟨(R u106 Z489 106),Z2055,Z3515,(R u106 Z489 106)⟩,⟨Z929,Z2390,Z3824,Z929⟩,⟨(R (R Z1314 u28 28) u58 58),Z2689,(R (R Z4137 u56 56) u120 120),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1875 37),(R (R (R Z3236 u31 31) u59 59) u64 64),(R u65 Z129 65)⟩,⟨(R u27 Z520 27),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3589,(R u27 Z520 27)⟩,⟨Z990,Z2435,Z3885,Z990⟩,⟨(R u85 Z1475 85),Z2823,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z182,(R u101 Z1936 101),(R (R Z3314 u96 96) u120 120),Z182⟩,⟨(R u92 Z594 92),(R u101 Z2310 101),Z3666,(R u92 Z594 92)⟩,⟨(R u21 Z1080 21),(R (R Z2562 u52 52) u58 58),Z3952,(R u21 Z1080 21)⟩,⟨Z1543,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u106 Z1758 106),(R u57 Z3112 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R u101 Z2000 101),Z3434,(R u65 Z446 65)⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z2371,Z3776,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2643,Z4105,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z92 1),Z1818,Z3186,(R u1 Z92 1)⟩,⟨(R u106 Z500 106),(R u57 Z2076 57),Z3525,(R u106 Z500 106)⟩,⟨Z936,Z2399,Z3854,Z936⟩,⟨(R u92 Z1328 92),Z2770,Z4146,(R u92 Z1328 92)⟩⟩,⟨⟨Z150,(R u101 Z1891 101),Z3245,Z150⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R Z2193 u44 44) u59 59),Z3618,(R u27 (R u15 Z531 15) 27)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3906,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u32 Z1501 32),Z2849,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z288,(R u101 Z1940 101),Z3322,Z288⟩,⟨(R u15 Z622 15),Z2325,Z3716,(R u15 Z622 15)⟩,⟨(R u85 Z1109 85),Z2583,Z3960,(R u85 Z1109 85)⟩,⟨(R Z1547 u96 96),(R u121 Z2939 121),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1773,(R u121 Z3132 121),(R u1 Z44 1)⟩,⟨Z462,Z2022,Z3460,Z462⟩,⟨Z821,Z2375,Z3786,Z821⟩,⟨(R u121 Z1268 121),(R u124 Z2675 124),Z4113,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1847,(R Z3206 u122 122),(R u1 Z103 1)⟩,⟨(R u106 Z505 106),(R u121 (R u106 Z2100 106) 121),Z3568,(R u106 Z505 106)⟩,⟨(R u27 Z945 27),Z2413,Z3874,(R u27 Z945 27)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2777 u53 53) u56 56),(R (R Z4163 u56 56) u120 120),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨Z160,(R u37 Z1907 37),Z3260,Z160⟩,⟨(R (R Z561 u79 79) u91 91),(R Z2218 u108 108),Z3639,(R (R Z561 u79 79) u91 91)⟩,⟨Z1038,(R Z2483 u108 108),Z3932,Z1038⟩,⟨(R u32 Z1512 32),(R (R Z2855 u117 117) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z336,(R u37 Z1961 37),Z3328,Z336⟩,⟨Z671,Z2343,Z3724,Z671⟩,⟨(R u21 Z1130 21),(R Z2591 u122 122),Z4025,(R u21 Z1130 21)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u121 Z2944 121),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1800,(R u121 Z3144 121),(R u65 Z66 65)⟩,⟨Z473,Z2042,Z3508,Z473⟩,⟨Z898,Z2385,Z3816,Z898⟩,⟨Z1288,(R u124 Z2682 124),Z4131,Z1288⟩⟩,⟨⟨(R u65 Z125 65),(R Z1866 u108 108),Z3211,(R u65 Z125 65)⟩,⟨(R u27 Z515 27),(R u106 Z2148 106),Z3575,(R u27 Z515 27)⟩,⟨Z981,Z2425,Z3880,Z981⟩,⟨(R u124 (R u92 Z1440 92) 124),Z2799,(R u124 (R u92 Z1440 92) 124),(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨Z176,(R u37 Z1913 37),(R u124 Z3291 124),Z176⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z2278 37),Z3656,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1062 85),(R u57 Z2490 57),Z3943,(R u85 Z1062 85)⟩,⟨(R u32 Z1516 32),(R u57 Z2925 57),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z402,(R u37 Z1974 37),Z3337,Z402⟩,⟨Z690,(R Z2354 u42 42),Z3756,Z690⟩,⟨(R u85 Z1168 85),(R (R Z2616 u52 52) u59 59),Z4038,(R u85 Z1168 85)⟩,⟨Z1712,(R u124 (R u121 Z3028 121) 124),Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u106 Z1753 106),(R u124 (R (R Z3099 u108 108) u122 122) 124),(R u65 Z19 65)⟩,⟨(R u65 Z437 65),(R u101 Z1996 101),Z3417,(R u65 Z437 65)⟩,⟨Z722,(R u106 Z2366 106),Z3763,Z722⟩,⟨(R u32 Z1193 32),Z2639,Z4048,(R u32 Z1193 32)⟩⟩,⟨⟨Z88,(R Z1813 u97 97),(R (R Z3180 u58 58) u64 64),Z88⟩,⟨(R u106 Z492 106),(R Z2060 u120 120),Z3519,(R u106 Z492 106)⟩,⟨(R Z930 u81 81),(R u15 Z2392 15),Z3825,(R Z930 u81 81)⟩,⟨(R u92 Z1316 92),(R u124 Z2693 124),Z4140,(R u92 Z1316 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1879 37),(R (R Z3237 u31 31) u59 59),(R u65 Z130 65)⟩,⟨(R u27 Z522 27),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3614,(R u27 Z522 27)⟩,⟨Z995,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3886,Z995⟩,⟨(R u85 Z1481 85),Z2824,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z183,(R u101 Z1937 101),Z3317,Z183⟩,⟨(R u92 Z597 92),(R u101 Z2311 101),Z3668,(R u92 Z597 92)⟩,⟨(R u85 Z1103 85),(R (R Z2563 u52 52) u58 58),Z3954,(R u85 Z1103 85)⟩,⟨Z1544,(R u121 Z2935 121),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1761 u97 97),(R u57 Z3117 57),(R u1 Z37 1)⟩,⟨Z455,Z2009,Z3436,Z455⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u106 Z2372 106),Z3780,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2644,Z4106,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u1 Z99 1),Z1822,Z3187,(R u1 Z99 1)⟩,⟨(R u106 Z501 106),(R u57 Z2083 57),Z3563,(R u106 Z501 106)⟩,⟨(R u27 Z941 27),(R u15 Z2401 15),Z3861,(R u27 Z941 27)⟩,⟨(R Z1339 u122 122),Z2771,Z4147,(R Z1339 u122 122)⟩⟩,⟨⟨Z155,(R u101 Z1895 101),Z3251,Z155⟩,⟨Z542,(R (R Z2194 u44 44) u59 59),Z3619,Z542⟩,⟨(R (R Z1015 u28 28) u52 52),Z2464,(R (R Z3914 u56 56) u120 120),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u32 Z1503 32),Z2850,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1941 101),Z3323,(R Z298 u69 69)⟩,⟨(R (R Z665 u69 69) u79 79),Z2329,Z3719,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1111 85),Z2586,Z4017,(R u85 Z1111 85)⟩,⟨(R Z1550 u96 96),(R u121 Z2940 121),(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1796,(R u121 Z3137 121),(R u65 Z63 65)⟩,⟨Z465,Z2026,Z3465,Z465⟩,⟨(R (R Z824 u79 79) u96 96),Z2379,Z3789,(R (R Z824 u79 79) u96 96)⟩,⟨(R u121 Z1271 121),Z2676,Z4124,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z116 65),Z1850,(R Z3207 u122 122),(R u65 Z116 65)⟩,⟨Z506,(R u121 Z2102 121),Z3570,Z506⟩,⟨(R Z959 u17 17),Z2414,Z3875,(R Z959 u17 17)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2796,(R (R Z4164 u56 56) u120 120),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z161,(R u37 Z1908 37),Z3261,Z161⟩,⟨(R (R Z563 u79 79) u91 91),(R Z2219 u108 108),Z3641,(R (R Z563 u79 79) u91 91)⟩,⟨(R u21 Z1044 21),(R Z2484 u108 108),Z3933,(R u21 Z1044 21)⟩,⟨(R u32 Z1513 32),(R (R Z2856 u117 117) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z353,(R u37 Z1962 37),Z3331,Z353⟩,⟨Z677,Z2344,Z3742,Z677⟩,⟨(R u21 Z1133 21),Z2594,(R (R Z4030 u56 56) u120 120),(R u21 Z1133 21)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u121 Z2945 121) u122 122),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1801,(R u121 Z3150 121),(R u65 Z68 65)⟩,⟨Z476,Z2046,Z3509,Z476⟩,⟨Z922,Z2387,Z3817,Z922⟩,⟨(R (R Z1310 u28 28) u58 58),Z2683,Z4132,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1868 u108 108),(R (R Z3232 u59 59) u64 64),(R u65 Z126 65)⟩,⟨(R u15 Z517 15),(R u106 Z2152 106),Z3577,(R u15 Z517 15)⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2430 u79 79),Z3881,(R (R Z983 u81 81) u91 91)⟩,⟨(R (R u92 (R Z1441 u91 91) 92) u96 96),(R (R Z2802 u117 117) u120 120),(R (R u92 (R Z1441 u91 91) 92) u96 96),(R (R u92 (R Z1441 u91 91) 92) u96 96)⟩⟩,⟨⟨Z177,(R u101 Z1932 101),Z3293,Z177⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z2285 37),Z3661,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1066 85),(R u121 Z2516 121),Z3944,(R u85 Z1066 85)⟩,⟨Z1532,(R u57 Z2926 57),Z1532,Z1532⟩⟩,⟨⟨Z404,(R u101 Z1985 101),Z3339,Z404⟩,⟨Z698,(R u106 Z2356 106),Z3758,Z698⟩,⟨(R u85 Z1170 85),(R (R Z2618 u52 52) u59 59),Z4040,(R u85 Z1170 85)⟩,⟨(R (R Z1734 u33 33) u42 42),(R u121 Z3036 121),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u106 Z1755 106),(R u57 Z3106 57),(R u65 Z21 65)⟩,⟨(R u65 Z440 65),(R u101 Z1998 101),Z3432,(R u65 Z440 65)⟩,⟨Z723,(R u106 Z2367 106),Z3764,Z723⟩,⟨(R u32 Z1199 32),Z2641,Z4049,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1814 u97 97),(R (R Z3181 u58 58) u64 64),(R u1 Z89 1)⟩,⟨(R u106 Z495 106),(R Z2061 u120 120),Z3521,(R u106 Z495 106)⟩,⟨(R Z932 u81 81),Z2394,Z3830,(R Z932 u81 81)⟩,⟨(R u92 Z1317 92),(R Z2696 u120 120),Z4141,(R u92 Z1317 92)⟩⟩,⟨⟨Z139,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3239,Z139⟩,⟨(R u27 (R u15 Z524 15) 27),Z2170,Z3615,(R u27 (R u15 Z524 15) 27)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2459 u16 16) u64 64),Z3895,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u85 Z1488 85),(R (R Z2829 u53 53) u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z188,(R u101 Z1938 101),Z3318,Z188⟩,⟨(R u92 Z603 92),(R u101 Z2316 101),Z3670,(R u92 Z603 92)⟩,⟨(R u85 Z1105 85),(R (R Z2565 u52 52) u58 58),(R (R Z3957 u56 56) u120 120),(R u85 Z1105 85)⟩,⟨Z1545,(R u121 Z2936 121),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1765,(R u57 Z3118 57),(R u1 Z39 1)⟩,⟨Z459,Z2011,Z3437,Z459⟩,⟨Z814,(R u106 Z2373 106),Z3783,Z814⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2645,Z4107,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1842 u44 44) u52 52),Z3198,(R u1 Z100 1)⟩,⟨(R u106 Z503 106),(R u121 (R u106 Z2093 106) 121),Z3564,(R u106 Z503 106)⟩,⟨Z943,Z2409,Z3866,Z943⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2773,(R (R Z4150 u56 56) u120 120),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z156,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3258,Z156⟩,⟨Z547,(R (R Z2195 u44 44) u59 59),Z3620,Z547⟩,⟨(R u92 Z1017 92),Z2469,Z3928,(R u92 Z1017 92)⟩,⟨(R u32 Z1504 32),Z2851,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R Z323 u5 5),Z1958,Z3325,(R Z323 u5 5)⟩,⟨(R (R Z668 u69 69) u79 79),Z2332,Z3721,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1112 85),(R Z2588 u122 122),Z4022,(R u85 Z1112 85)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R u121 Z2941 121),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1797,(R u121 Z3138 121),(R u65 Z64 65)⟩,⟨Z470,Z2029,Z3467,Z470⟩,⟨(R (R Z826 u79 79) u96 96),Z2382,Z3792,(R (R Z826 u79 79) u96 96)⟩,⟨(R u121 Z1280 121),Z2677,Z4125,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1860,(R Z3209 u122 122),(R u65 Z117 65)⟩,⟨Z512,(R u121 Z2106 121),Z3572,Z512⟩,⟨Z968,Z2416,Z3876,Z968⟩,⟨(R u124 (R u92 Z1435 92) 124),Z2797,(R u124 (R u92 Z1435 92) 124),(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨Z173,(R u37 Z1910 37),Z3262,Z173⟩,⟨Z565,(R Z2220 u108 108),Z3652,Z565⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2486 u108 108),(R (R Z3936 u56 56) u120 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 Z1514 32),(R u57 Z2923 57),(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z372,(R u37 Z1970 37),Z3333,Z372⟩,⟨Z678,Z2345,Z3746,Z678⟩,⟨(R u85 Z1159 85),Z2613,Z4032,(R u85 Z1159 85)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u124 (R u121 Z3026 121) 124),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1808,(R Z3155 u117 117),(R u65 Z69 65)⟩,⟨(R Z481 u42 42),Z2048,Z3510,(R Z481 u42 42)⟩,⟨Z925,Z2388,Z3820,Z925⟩,⟨(R (R Z1311 u28 28) u58 58),(R u124 Z2687 124),Z4133,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1869 u108 108),(R (R (R Z3233 u31 31) u59 59) u64 64),(R u65 Z127 65)⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3578,(R u27 (R u15 Z518 15) 27)⟩,⟨(R (R Z984 u81 81) u91 91),(R Z2432 u79 79),Z3882,(R (R Z984 u81 81) u91 91)⟩,⟨(R u21 Z1455 21),(R (R Z2803 u117 117) u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩,⟨⟨Z179,(R u101 Z1933 101),(R u124 Z3296 124),Z179⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z2304 101),Z3663,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3949,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1533,(R u57 Z2927 57),Z1533,Z1533⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1986 101),Z3341,(R u1 Z408 1)⟩,⟨Z707,Z2358,Z3759,Z707⟩,⟨Z1182,Z2626,Z4041,Z1182⟩,⟨(R u106 Z1749 106),(R u121 Z3037 121),(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u106 Z1756 106),(R u57 Z3111 57),(R u65 Z25 65)⟩,⟨(R u65 Z441 65),(R u101 Z1999 101),Z3433,(R u65 Z441 65)⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u106 Z2368 106),Z3775,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨Z1214,Z2642,Z4104,Z1214⟩⟩,⟨⟨(R u1 Z91 1),(R Z1817 u97 97),(R (R Z3184 u58 58) u64 64),(R u1 Z91 1)⟩,⟨(R u106 Z498 106),Z2064,Z3524,(R u106 Z498 106)⟩,⟨(R Z934 u81 81),(R u15 Z2395 15),Z3841,(R Z934 u81 81)⟩,⟨(R u92 Z1326 92),Z2753,(R (R Z4144 u56 56) u120 120),(R u92 Z1326 92)⟩⟩,⟨⟨Z141,(R u101 Z1889 101),Z3242,Z141⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R Z2191 u44 44) u59 59),Z3616,(R u27 (R u15 Z529 15) 27)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3900,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1500,(R (R Z2830 u53 53) u56 56),Z1500,Z1500⟩⟩,⟨⟨Z287,(R u101 Z1939 101),Z3321,Z287⟩,⟨(R u15 Z621 15),(R u101 Z2320 101),Z3694,(R u15 Z621 15)⟩,⟨(R u85 Z1108 85),Z2579,Z3959,(R u85 Z1108 85)⟩,⟨Z1546,(R u121 Z2937 121),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1770,(R u57 Z3124 57),(R u1 Z43 1)⟩,⟨Z460,Z2016,Z3439,Z460⟩,⟨Z818,(R u106 Z2374 106),Z3784,Z818⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2646,(R (R Z4110 u56 56) u120 120),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1844 u44 44) u52 52),(R Z3205 u122 122),(R u1 Z102 1)⟩,⟨(R u106 Z504 106),(R u121 (R u106 Z2096 106) 121),Z3566,(R u106 Z504 106)⟩,⟨(R u27 Z944 27),Z2411,Z3868,(R u27 Z944 27)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R Z2776 u53 53) u56 56),Z4153,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z158,(R u37 Z1906 37),Z3259,Z158⟩,⟨(R (R Z559 u79 79) u91 91),(R Z2217 u108 108),Z3635,(R (R Z559 u79 79) u91 91)⟩,⟨(R u92 Z1023 92),(R Z2482 u108 108),Z3931,(R u92 Z1023 92)⟩,⟨(R u32 Z1511 32),Z2852,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z333,(R u37 Z1959 37),Z3327,Z333⟩,⟨(R (R Z670 u69 69) u79 79),Z2333,Z3722,(R (R Z670 u69 69) u79 79)⟩,⟨Z1129,(R Z2589 u122 122),Z4024,Z1129⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u121 Z2942 121),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1799,(R u121 Z3143 121),(R u65 Z65 65)⟩,⟨Z471,(R Z2034 u56 56),Z3505,Z471⟩,⟨Z894,Z2383,Z3810,Z894⟩,⟨(R (R Z1282 u81 81) u91 91),(R u124 Z2681 124),(R (R Z4129 u56 56) u120 120),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1865 u108 108),(R Z3210 u122 122),(R u65 Z118 65)⟩,⟨(R u15 Z513 15),(R u121 Z2109 121),Z3574,(R u15 Z513 15)⟩,⟨Z972,Z2420,Z3879,Z972⟩,⟨(R u124 (R u92 Z1436 92) 124),Z2798,(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨Z174,(R u37 Z1911 37),Z3263,Z174⟩,⟨(R (R Z586 u16 16) u28 28),(R Z2221 u108 108),Z3654,(R (R Z586 u16 16) u28 28)⟩,⟨(R u85 Z1060 85),(R Z2487 u108 108),Z3938,(R u85 Z1060 85)⟩,⟨(R u32 Z1515 32),(R u57 Z2924 57),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z401,(R u37 Z1972 37),Z3335,Z401⟩,⟨Z681,Z2349,Z3747,Z681⟩,⟨(R u85 Z1166 85),(R (R Z2615 u52 52) u59 59),Z4033,(R u85 Z1166 85)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u124 (R u121 Z3027 121) 124),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1810,Z3158,(R u65 Z70 65)⟩,⟨(R Z484 u42 42),Z2052,Z3512,(R Z484 u42 42)⟩,⟨Z927,(R u15 Z2389 15),Z3823,Z927⟩,⟨(R (R Z1312 u28 28) u58 58),(R u124 Z2688 124),Z4134,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1870 u108 108),(R (R (R Z3234 u31 31) u59 59) u64 64),(R u65 Z128 65)⟩,⟨(R u15 Z519 15),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3579,(R u15 Z519 15)⟩,⟨Z989,(R Z2434 u79 79),Z3883,Z989⟩,⟨(R Z1470 u31 31),Z2806,(R Z1470 u31 31),(R Z1470 u31 31)⟩⟩,⟨⟨Z180,(R u101 Z1934 101),(R u124 Z3302 124),Z180⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z2307 101),Z3665,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1078 21),Z2541,Z3951,(R u21 Z1078 21)⟩,⟨Z1536,(R u57 Z2928 57),Z1536,Z1536⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z1987 101),Z3388,(R u1 Z411 1)⟩,⟨Z709,(R u106 Z2361 106),Z3760,Z709⟩,⟨(R u32 Z1187 32),Z2630,Z4043,(R u32 Z1187 32)⟩,⟨Z1750,(R u121 Z3039 121),Z1750,Z1750⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
