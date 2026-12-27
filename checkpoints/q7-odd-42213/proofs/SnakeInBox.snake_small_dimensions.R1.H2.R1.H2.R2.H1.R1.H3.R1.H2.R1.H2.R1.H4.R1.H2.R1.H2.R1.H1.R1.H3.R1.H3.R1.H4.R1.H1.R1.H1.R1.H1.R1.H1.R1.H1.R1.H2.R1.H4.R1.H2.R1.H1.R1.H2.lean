import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2742109 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12550840499) (lf 1013430876934635680) (lf 117658213859356)) (node (lf 44533509529617) (lf 16980091037) (lf 62129856897071) (lf 44533509529617)) (node (lf 279240770828025870) (lf 6375989319) (lf 136905708208312) (lf 279240770828025870)) (node (lf 385069) (lf 16846119067) (lf 3260715) (lf 385069))) (node (node (lf 11074117765) (lf 846777897163456660) (lf 1062977070778040484) (lf 139649252048936)) (node (lf 7748434236364146507923) (lf 12685090977) (lf 140203773255855) (lf 7748434236364146507923)) (node (lf 15100813469) (lf 132506252353743) (lf 68727664902236) (lf 15100813469)) (node (lf 12685025453) (lf 16980353243) (lf 3277119) (lf 12685025453))) (node (node (lf 9597689991) (lf 12416622761) (lf 128108608659625) (lf 2064508)) (node (lf 188435) (lf 127008023109831) (lf 1085498367650955440) (lf 188435)) (node (lf 125906229502117) (lf 14832836805) (lf 140204578824383) (lf 125906229502117)) (node (lf 11879702671) (lf 69825498701911) (lf 3178833) (lf 11879702671))) (node (node (lf 9887797121271134789636) (lf 33538661785629) (lf 13429734148748914294828) (lf 139653278580836)) (node (lf 102814874558611) (lf 7315497029) (lf 1859763) (lf 102814874558611)) (node (lf 15503581351) (lf 9076798002144061571222) (lf 3350935) (lf 15503581351)) (node (lf 132503030849705) (lf 140202699579599) (lf 3342703) (lf 132503030849705)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 15504023779) (lf 131951865233436)) (node (lf 7674638256168252850316) (lf 9298010295745849426076) (lf 69826438291503) (lf 7674638256168252850316)) (node (lf 423372451980951566) (lf 16040730831) (lf 8389615707) (lf 423372451980951566)) (node (lf 1433773) (lf 53332555816989) (lf 3211569) (lf 1433773))) (node (node (lf 13221798021) (lf 855785096216887446) (lf 61029808136231) (lf 125356405981236)) (node (lf 1946329093) (lf 104465954111648) (lf 1144045712428351662) (lf 1946329093)) (node (lf 29140078370853) (lf 123709085556881) (lf 139104127525053) (lf 29140078370853)) (node (lf 15906218149) (lf 15101304989) (lf 3227973) (lf 15906218149))) (node (node (lf 13355901063) (lf 4228341811) (lf 136905372803301) (lf 126458199326806)) (node (lf 5838659591) (lf 126457663250566) (lf 1007667) (lf 5838659591)) (node (lf 1026919682631049348) (lf 120960776290452) (lf 1148555359906676926) (lf 1026919682631049348)) (node (lf 12819226767) (lf 8523620447) (lf 3277149) (lf 12819226767))) (node (node (lf 112711552966797) (lf 11658617006051033448476) (lf 132507057823949) (lf 138554572243056)) (node (lf 119859250946194) (lf 14832771277) (lf 16712130791) (lf 119859250946194)) (node (lf 1384489) (lf 15101272279) (lf 3244303) (lf 1384489)) (node (lf 132503030833321) (lf 53332690051153) (lf 85771570872336) (lf 132503030833321)))) (node (node (node (lf 4630585349) (lf 29140413874196) (lf 59380406698052) (lf 98967321215016)) (node (lf 1812111379) (lf 1432213954964701230) (lf 132507192058063) (lf 1812111379)) (node (lf 270353) (lf 1712209) (lf 17114833147) (lf 270353)) (node (lf 1417261) (lf 68725987057693) (lf 3162419) (lf 1417261))) (node (node (lf 1543577607) (lf 1107989974287171734) (lf 128108608413863) (lf 138550545711156)) (node (lf 10537312403) (lf 15369609413) (lf 62129789829200) (lf 10537312403)) (node (lf 55528088969221) (lf 1522266157846519826) (lf 139104060407996) (lf 55528088969221)) (node (lf 3288719399) (lf 14832738461) (lf 3227975) (lf 3288719399))) (node (node (lf 2751537159) (lf 16845889723) (lf 1941613) (lf 125359358771296)) (node (lf 2214780949) (lf 1695949) (lf 67076786634802) (lf 2214780949)) (node (lf 1324083581899038726) (lf 1761367) (lf 3187075) (lf 1324083581899038726)) (node (lf 26941189333009) (lf 8523604055) (lf 3178861) (lf 26941189333009))) (node (node (lf 9961593105863934074886) (lf 16980091067) (lf 132507057627309) (lf 9961593105863934074886)) (node (lf 103914654638229) (lf 13758931085) (lf 17114783959) (lf 103914654638229)) (node (lf 22542538801160) (lf 1794139) (lf 3277077) (lf 22542538801160)) (node (lf 16174686377) (lf 53332622934048) (lf 117657408552976) (lf 16174686377)))) (node (node (node (lf 9463472261) (lf 846777897163571364) (lf 130307766132933) (lf 125355600674856)) (node (lf 10134659219) (lf 2089151) (lf 132507191861423) (lf 10134659219)) (node (lf 6509830173) (lf 53331750395921) (lf 17114816699) (lf 6509830173)) (node (lf 4094009381) (lf 12839492372788972978204) (lf 3277117) (lf 4094009381))) (node (node (lf 4764852231) (lf 16711622837) (lf 9076843046387410583718) (lf 1867876)) (node (lf 12147990677) (lf 56630687948871) (lf 132507057856721) (lf 12147990677)) (node (lf 95119098552453) (lf 14698602707) (lf 69827176546398) (lf 95119098552453)) (node (lf 7449468967) (lf 53332690034775) (lf 3244363) (lf 7449468967))) (node (node (lf 9740061023700435124228) (lf 1548349) (lf 68727060930637) (lf 139653010145376)) (node (lf 2147663880) (lf 5436448837) (lf 2023603) (lf 2147663880)) (node (lf 11342766215) (lf 51682885550102) (lf 3260675) (lf 11342766215)) (node (lf 62125695639569) (lf 123710025162959) (lf 3342701) (lf 62125695639569))) (node (node (lf 113261375774854) (lf 12685058205) (lf 1135037413527748780) (lf 113261375774854)) (node (lf 8117414157133615890572) (lf 5436465223) (lf 2023639) (lf 8117414157133615890572)) (node (lf 101716168319113) (lf 6241869851) (lf 3309863) (lf 101716168319113)) (node (lf 3959857203) (lf 1013431976714764496) (lf 138548129792016) (lf 3959857203))))) (node (node (node (node (lf 1106053) (lf 12148170899) (lf 1859683) (lf 123155772080156)) (node (lf 2951623176328392572936) (lf 139100905971885) (lf 69826572574799) (lf 2951623176328392572936)) (node (lf 423355958903881742) (lf 7449731143) (lf 136904768684216) (lf 423355958903881742)) (node (lf 483373) (lf 9224371956933029675162) (lf 3309867) (lf 483373))) (node (node (lf 13221601413) (lf 12416508055) (lf 1044961022799544484) (lf 1474612)) (node (lf 1220629) (lf 104466222612656) (lf 1144046262788341934) (lf 1220629)) (node (lf 15100813457) (lf 123709085573265) (lf 68727664902204) (lf 15100813457)) (node (lf 15906250925) (lf 14832853149) (lf 3350935) (lf 15906250925))) (node (node (lf 10134560903) (lf 16711622837) (lf 136905372803303) (lf 2080894)) (node (lf 5838659603) (lf 127007486173319) (lf 1085497268139327664) (lf 5838659603)) (node (lf 125906229436549) (lf 14832836757) (lf 1148555360443678942) (lf 125906229436549)) (node (lf 16040468655) (lf 6510338135) (lf 3162451) (lf 16040468655))) (node (node (lf 86321394720901) (lf 68723570810925) (lf 13429788193594314162220) (lf 136354877866086)) (node (lf 120407060603027) (lf 7315628109) (lf 1728691) (lf 120407060603027)) (node (lf 127005338427527) (lf 9076770979996205891734) (lf 3211529) (lf 127005338427527)) (node (lf 11879702673) (lf 1008928926708973774) (lf 3252619) (lf 11879702673)))) (node (node (node (lf 1089541) (lf 33538661720085) (lf 1876069) (lf 136349911810076)) (node (lf 7674638256168252850312) (lf 1564735) (lf 13503521126143398363182) (lf 7674638256168252850312)) (node (lf 1318945) (lf 14966972615) (lf 8389615675) (lf 1318945)) (node (lf 1532077) (lf 68725718605853) (lf 3244337) (lf 1532077))) (node (node (lf 7231862348606289805445) (lf 1107989974287270054) (lf 60480052543558) (lf 126455917625396)) (node (lf 3557007381) (lf 103366442483872) (lf 1974385) (lf 3557007381)) (node (lf 55528357437477) (lf 1728595) (lf 139105000063196) (lf 55528357437477)) (node (lf 15906349229) (lf 139103322218701) (lf 3260741) (lf 15906349229))) (node (node (lf 13356032135) (lf 8254906427) (lf 132506789388457) (lf 131955757547606)) (node (lf 14429642899) (lf 126458200121478) (lf 811091) (lf 14429642899)) (node (lf 1368103) (lf 118761350267028) (lf 1148553160883421374) (lf 1368103)) (node (lf 16040583343) (lf 6376087639) (lf 3342685) (lf 16040583343))) (node (node (lf 918828891648401540) (lf 11658900734477227884572) (lf 132507057823917) (lf 139654083887216)) (node (lf 1286173) (lf 15906513101) (lf 16712130775) (lf 1286173)) (node (lf 26940786663461) (lf 16711885015) (lf 3260687) (lf 26940786663461)) (node (lf 11879686289) (lf 53332690051105) (lf 92368640737296) (lf 11879686289)))) (node (node (node (lf 1409392645) (lf 32988905898004) (lf 59380406698020) (lf 1376296)) (node (lf 3422724115) (lf 1564859) (lf 132507192058031) (lf 3422724115)) (node (lf 794657) (lf 62128917192783) (lf 16980599003) (lf 794657)) (node (lf 3288703013) (lf 68725718491165) (lf 3227955) (lf 3288703013))) (node (node (lf 2617319431) (lf 1107989973884518550) (lf 131407143297191) (lf 139650057355316)) (node (lf 12147925139) (lf 15369543813) (lf 62129789829168) (lf 12147925139)) (node (lf 55528894341157) (lf 1761491) (lf 2089087) (lf 55528894341157)) (node (lf 4228259887) (lf 16980353181) (lf 3342663) (lf 4228259887))) (node (node (lf 1140924421) (lf 12550824091) (lf 68727060930661) (lf 126458870415456)) (node (lf 17593662603272) (lf 1794253) (lf 2056439) (lf 17593662603272)) (node (lf 1324114368627269638) (lf 51682885648454) (lf 3195139) (lf 1324114368627269638)) (node (lf 62125695688745) (lf 8523604047) (lf 3195245) (lf 62125695688745))) (node (node (lf 96216999387271) (lf 139100906021045) (lf 139104127590605) (lf 96216999387271)) (node (lf 103914386137229) (lf 15906611405) (lf 2089207) (lf 103914386137229)) (node (lf 26391030841352) (lf 6376104027) (lf 3277083) (lf 26391030841352)) (node (lf 16174686353) (lf 53332622835744) (lf 123154966773776) (lf 16174686353)))) (node (node (node (lf 10000343173) (lf 846777897163571348) (lf 130307766132901) (lf 126455112319016)) (node (lf 10403094675) (lf 17114325167) (lf 140203773452495) (lf 10403094675)) (node (lf 53328528777233) (lf 62128917192721) (lf 2072701) (lf 53328528777233)) (node (lf 7315234853) (lf 12839492374438441746460) (lf 3309885) (lf 7315234853))) (node (node (lf 2617434119) (lf 1515689) (lf 9076870067985174806694) (lf 1884262)) (node (lf 12147925125) (lf 56630687883271) (lf 1085498367919587536) (lf 12147925125)) (node (lf 99517145063557) (lf 14430134419) (lf 69827176546366) (lf 99517145063557)) (node (lf 7449600047) (lf 69825498701915) (lf 3260747) (lf 7449600047))) (node (node (lf 92918464454791) (lf 33539064504349) (lf 68727060930605) (lf 126459138850916)) (node (lf 2147647496) (lf 6241787981) (lf 2056419) (lf 2147647496)) (node (lf 15503532199) (lf 122610110881943) (lf 3285391) (lf 15503532199)) (node (lf 11215841098488869093392) (lf 140202833862871) (lf 3162479) (lf 11215841098488869093392))) (node (node (lf 1187857) (lf 16980091061) (lf 1957999) (lf 1187857)) (node (lf 4228128795) (lf 6376005711) (lf 2039929) (lf 4228128795)) (node (lf 6789194545579406164104) (lf 6376087635) (lf 3162411) (lf 6789194545579406164104)) (node (lf 3557187603) (lf 1013431976714764448) (lf 92369446043676) (lf 3557187603))))) (node (node (node (node (lf 1204357) (lf 1532083) (lf 6913040483) (lf 125354795368476)) (node (lf 7674566190327676371080) (lf 139100905971869) (lf 69826572574767) (lf 7674566190327676371080)) (node (lf 423372451980984342) (lf 7449862223) (lf 2056315) (lf 423372451980984342)) (node (lf 483375) (lf 1810525) (lf 3326251) (lf 483375))) (node (node (lf 11074183301) (lf 12013854871) (lf 1062975421309026468) (lf 117659824472116)) (node (lf 1946329107) (lf 104466222612640) (lf 1080995317645164718) (lf 1946329107)) (node (lf 123156108116112) (lf 132505178595473) (lf 68727664771132) (lf 123156108116112)) (node (lf 12684992677) (lf 15101305037) (lf 3178821) (lf 12684992677))) (node (node (lf 13355786375) (lf 4228358203) (lf 132506789404841) (lf 123159664394326)) (node (lf 188423) (lf 127008023044231) (lf 1007715) (lf 188423)) (node (lf 810742502202318980) (lf 14832672917) (lf 1148555360443678910) (lf 810742502202318980)) (node (lf 12819226791) (lf 69825498701903) (lf 3277139) (lf 12819226791))) (node (node (lf 95118293082253) (lf 68723570810909) (lf 13429788191944442740780) (lf 138553901154406)) (node (lf 102265051635858) (lf 6241755149) (lf 1126035161941164210) (lf 102265051635858)) (node (lf 15503515783) (lf 9076798002144061472918) (lf 3260685) (lf 15503515783)) (node (lf 16174686383) (lf 1144036915530088654) (lf 3187075) (lf 16174686383)))) (node (node (node (lf 1409359877) (lf 32988906012708) (lf 59930162520101) (lf 138548935098396)) (node (lf 7674638256168252833928) (lf 8523341883) (lf 13503584176538181550126) (lf 7674638256168252833928)) (node (lf 270365) (lf 16040714439) (lf 8523833435) (lf 270365)) (node (lf 1532079) (lf 68725987057741) (lf 3260721) (lf 1532079))) (node (node (lf 1105927) (lf 1107989974287270038) (lf 60480052543526) (lf 131953475846196)) (node (lf 3556941829) (lf 1613893) (lf 62129856716849) (lf 3556941829)) (node (lf 29139809902597) (lf 6107619411) (lf 139105000063164) (lf 29139809902597)) (node (lf 15906218125) (lf 139103322218653) (lf 3342661) (lf 15906218125))) (node (node (lf 1122313) (lf 12685107355) (lf 136905372803241) (lf 138552827412566)) (node (lf 14429642887) (lf 745549) (lf 811059) (lf 14429642887)) (node (lf 56628003282983) (lf 120960373522580) (lf 9408965512754617893054) (lf 56628003282983)) (node (lf 8781505959783715618958) (lf 8523604059) (lf 3318163) (lf 8781505959783715618958))) (node (node (lf 918828892453707908) (lf 12685107381) (lf 139104396091597) (lf 138555109113976)) (node (lf 88521223397525) (lf 14832738501) (lf 2040055) (lf 88521223397525)) (node (lf 26940786647049) (lf 16711950553) (lf 3178773) (lf 26940786647049)) (node (lf 16174686381) (lf 53332555735073) (lf 98965710602256) (lf 16174686381)))) (node (node (node (lf 2483200005) (lf 103916265447573) (lf 55531914428452) (lf 117659019165736)) (node (lf 5570207763) (lf 17114325179) (lf 140203907735759) (lf 5570207763)) (node (lf 6509830161) (lf 53331750412305) (lf 16980598971) (lf 6509830161)) (node (lf 4094042157) (lf 12839366271999406604316) (lf 3178813) (lf 4094042157))) (node (node (lf 4764803079) (lf 1515701) (lf 9076870068535266394310) (lf 1753174)) (node (lf 99516339626117) (lf 125358017388676) (lf 62129789599792) (lf 99516339626117)) (node (lf 55528894275589) (lf 1794259) (lf 69827243663423) (lf 55528894275589)) (node (lf 3288719375) (lf 139103053652125) (lf 3162443) (lf 3288719375))) (node (node (lf 2751537157) (lf 16845856923) (lf 62129722662989) (lf 131956428636256)) (node (lf 2147663892) (lf 14631420108) (lf 2023651) (lf 2147663892)) (node (lf 11745435815) (lf 51682885648406) (lf 3227907) (lf 11745435815)) (node (lf 26941055115281) (lf 123710025195735) (lf 3244397) (lf 26941055115281))) (node (node (lf 113809185431687) (lf 139100906021021) (lf 139104127590573) (lf 113809185431687)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 16577781975) (lf 8117414157133615939732)) (node (lf 26391030824968) (lf 6241869907) (lf 3211559) (lf 26391030824968)) (node (lf 8855234388183685070992) (lf 53332488618016) (lf 125353990062096) (lf 8855234388183685070992)))) (node (node (node (lf 11074084997) (lf 828761849185206420) (lf 130307497435301) (lf 131952670539816)) (node (lf 14161191059) (lf 17114325167) (lf 140203773452463) (lf 14161191059)) (node (lf 6509830161) (lf 12396644407632502292496) (lf 68727732019293) (lf 6509830161)) (node (lf 7315365933) (lf 15101305051) (lf 3326269) (lf 7315365933))) (node (node (lf 4764917767) (lf 2039993) (lf 132506789404901) (lf 1966192)) (node (lf 810733704834072708) (lf 1468220762757849094) (lf 1085498367919587504) (lf 810733704834072708)) (node (lf 125906229469349) (lf 14564352197) (lf 69827176415294) (lf 125906229469349)) (node (lf 11879702695) (lf 6510338139) (lf 3293515) (lf 11879702695))) (node (node (lf 92918464454789) (lf 68723570860085) (lf 68726792429645) (lf 131956697071716)) (node (lf 6107144219) (lf 7315529805) (lf 2056403) (lf 6107144219)) (node (lf 127004935774343) (lf 9076798002144061571270) (lf 3293443) (lf 127004935774343)) (node (lf 11216124826914795126800) (lf 140202833862863) (lf 3211631) (lf 11216124826914795126800))) (node (node (lf 26940249612297) (lf 12684992669) (lf 69826572574823) (lf 26940249612297)) (node (lf 6375858209) (lf 7449747535) (lf 136905708339416) (lf 6375858209)) (node (lf 8560118009301034123428) (lf 4501428942933745877018) (lf 3195179) (lf 8560118009301034123428)) (node (lf 1378133375302656018) (lf 1013431976714698912) (lf 98966515908636) (lf 1378133375302656018))))) (node (node (node (node (lf 1204359) (lf 1466515) (lf 194620404039779) (lf 126454307012636)) (node (lf 7674638247921714299016) (lf 139100905906333) (lf 69826438291535) (lf 7674638247921714299016)) (node (lf 423372451980984334) (lf 14966989007) (lf 8523849851) (lf 423372451980984334)) (node (lf 163831125229612) (lf 68725987057755) (lf 3178801) (lf 163831125229612))) (node (node (lf 13221666949) (lf 16577257623) (lf 1892455) (lf 123157382692916)) (node (lf 3556941843) (lf 104466222547104) (lf 1144046262788145326) (lf 3556941843)) (node (lf 1351717) (lf 132506252353741) (lf 68726725247036) (lf 1351717)) (node (lf 11611185293) (lf 16980386013) (lf 3195205) (lf 11611185293))) (node (node (lf 11208417415) (lf 8254890043) (lf 136904835915945) (lf 125358687682646)) (node (lf 712727) (lf 117661570228358) (lf 1007699) (lf 712727)) (node (lf 1026915284316102788) (lf 120960776290500) (lf 1148555360443547838) (lf 1026915284316102788)) (node (lf 16040452263) (lf 6510338127) (lf 3178845) (lf 16040452263))) (node (node (lf 112710479126669) (lf 68723570745373) (lf 139104396091621) (lf 139653412798566)) (node (lf 119859250954395) (lf 14027432133) (lf 17114800375) (lf 119859250954395)) (node (lf 1035923583082487942) (lf 9076798001593970114710) (lf 3162383) (lf 1035923583082487942)) (node (lf 11879686313) (lf 1843297) (lf 3219847) (lf 11879686313)))) (node (node (node (lf 2483101701) (lf 32988906012692) (lf 59930162274341) (lf 139648446742556)) (node (lf 1543675923) (lf 8523341871) (lf 140203907735783) (lf 1543675923)) (node (lf 6509830173) (lf 16040845519) (lf 8523833403) (lf 6509830173)) (node (lf 12483674284) (lf 53332555702301) (lf 3309873) (lf 12483674284))) (node (node (lf 1006706695) (lf 1107986675349635222) (lf 56631426072614) (lf 136351522422836)) (node (lf 10182836931262867980292) (lf 178125984538628) (lf 62129722499121) (lf 10182836931262867980292)) (node (lf 55528894308389) (lf 5839151123) (lf 139104999932092) (lf 55528894308389)) (node (lf 1433647) (lf 16980353229) (lf 3211591) (lf 1433647))) (node (node (lf 1140924423) (lf 16845873339) (lf 1080992019110461608) (lf 139652339056726)) (node (lf 117657878806662) (lf 181425459019852) (lf 679987) (lf 117657878806662)) (node (lf 56627600613383) (lf 120960776175764) (lf 3162371) (lf 56627600613383)) (node (lf 1450033) (lf 69825364418639) (lf 3342691) (lf 1450033))) (node (node (lf 5301739535) (lf 12685107357) (lf 139104396091565) (lf 139654889193596)) (node (lf 86322065875085) (lf 15906480325) (lf 17114783975) (lf 86322065875085)) (node (lf 26391030841380) (lf 136354476007638) (lf 3227925) (lf 26391030841380)) (node (lf 11879653521) (lf 53332622934096) (lf 1179664) (lf 11879653521)))) (node (node (node (lf 4630683653) (lf 101716973625493) (lf 59380406452260) (lf 123156577386536)) (node (lf 5570224147) (lf 1564847) (lf 140203907735727) (lf 5570224147)) (node (lf 2214830097) (lf 62128917192781) (lf 17114816731) (lf 2214830097)) (node (lf 7315267629) (lf 12839492374438441861148) (lf 3244349) (lf 7315267629))) (node (node (lf 1543626759) (lf 12416622761) (lf 9076870068535266394278) (lf 1835104)) (node (lf 10537312389) (lf 1630279) (lf 62129655382064) (lf 10537312389)) (node (lf 99517413531813) (lf 1728659) (lf 69826438225983) (lf 99517413531813)) (node (lf 7449485359) (lf 1826911) (lf 3195211) (lf 7449485359))) (node (node (lf 2751602697) (lf 9224227824150620029082) (lf 62129722662957) (lf 138553498501216)) (node (lf 1476558856) (lf 1679437) (lf 2023635) (lf 1476558856)) (node (lf 127005338443943) (lf 47834259308566) (lf 3252619) (lf 127005338443943)) (node (lf 62125695672361) (lf 140202833862875) (lf 3309933) (lf 62125695672361))) (node (node (lf 113811198713999) (lf 12685058221) (lf 1080994217999302828) (lf 113811198713999)) (node (lf 8117414155484147122316) (lf 8707854109071898083468) (lf 2023655) (lf 8117414155484147122316)) (node (lf 97318121824421) (lf 8255152219) (lf 3227943) (lf 97318121824421)) (node (lf 1466419) (lf 123710025113761) (lf 131951059927056) (lf 1466419)))) (node (node (node (lf 13221568645) (lf 846776247694688404) (lf 1062977070778040516) (lf 138549740404776)) (node (lf 10403111059) (lf 12819341473) (lf 131407143362735) (lf 10403111059)) (node (lf 10805813393) (lf 12396716465226540220432) (lf 68726792364093) (lf 10805813393)) (node (lf 11879686309) (lf 139103322218715) (lf 3244351) (lf 11879686309))) (node (node (lf 4765048839) (lf 16711622825) (lf 136904835916005) (lf 2031736)) (node (lf 1237015) (lf 1468229558850871302) (lf 1085498367919390896) (lf 1237015)) (node (lf 125905424130181) (lf 14161584277) (lf 69826371108926) (lf 125905424130181)) (node (lf 12819243183) (lf 53332690001999) (lf 3342667) (lf 12819243183))) (node (node (lf 79174032212100) (lf 68723570860061) (lf 68726792429613) (lf 138553766936676)) (node (lf 10404369013426366930962) (lf 6241755205) (lf 2056371) (lf 10404369013426366930962)) (node (lf 11745419399) (lf 8191327264458147414166) (lf 3326211) (lf 11745419399)) (node (lf 11879702697) (lf 140202699612375) (lf 3285391) (lf 11879702697))) (node (node (lf 44533509398537) (lf 16980091053) (lf 62129856897103) (lf 44533509398537)) (node (lf 6375858199) (lf 5436465167) (lf 136905708339384) (lf 6375858199)) (node (lf 8560118009301034123400) (lf 16846135515) (lf 3244331) (lf 8560118009301034123400)) (node (lf 1482931) (lf 1013431976446263456) (lf 1277980) (lf 1482931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8a611484d90461 0x14f2118c1ff0459 0xa6c0c746718a0e 0x131c29e4295852a) (w 0x19d6178806a8ce7 0x10da33bc3c306b1 0x14ea33cc4d909c2 0x9c15a467b88fa)) (q (w 0x14ac1a3834908ce 0x39233ec3350a26 0xd5204dc0ed0136 0x13741a440e5899e) (w 0x144429540ed8a56 0x1a0628385248cff 0xd7e1af84d706c9 0x14aa1b2c0c70ced))) (q (q (w 0x1444297467789a6 0x1a162f385b68d07 0x14e2343c27b0d05 0x14442964689898e) (w 0x156e2ad856a8d17 0xaaa2b5c1e7031d 0x119c298468d83e2 0x1a4626f852c8d1f)) (q (w 0xb3c2c185cd0b79 0x13b42804693830e 0x2cc101821a8d2b 0x1a6605980088d2f) (w 0x14ba34dc1f10545 0x15842c2469d84f6 0xccc1a44585830e 0x1a86279822c8d3f)))) (q (q (q (w 0x14ba351c4cd0829 0x14540c746a5850a 0x1aa61d983488d4f 0x14c2355c19f031d) (w 0x8a21dac3b508da 0x114429846ad82aa 0x1ac6286853c8d5f 0x1ace26b84e3045d)) (q (w 0x14fa2c1c583030d 0x7c415446b588fa 0x1ae627c822e8d6f 0x149234cc0bb0d31) (w 0xccc1b046bb870a 0x1afe097820c8d7b 0xd4a360c4c90a49 0x1a142ee46c38782))) (q (q (w 0x150a342c48b059e 0x178c2aa46c58a22 0x1b26000857f0d8f 0x5ba365c283031d) (w 0x9cc36546cd825e 0x436385b88d97 0x178c2dc46c7859e 0x1b4626284128d9f)) (q (w 0x63a369c1ff0439 0xfca13ac275050e 0x15842af42878792 0x80e10180a08abf) (w 0x63a2b0c20509c9 0xa4c15246d5840a 0x13040d184ba8daf 0x1b6628c818e8977))))) (q (q (q (q (w 0x13fa36dc31b07e5 0x1b7e27486dd847a 0x155400046e18862 0x6f415145558aae) (w 0x114c31e4557838a 0x15c06c46e38c72 0x1b9e05f80d48dcb 0x8b2374c2e10a41)) (q (w 0x862375c1610daa 0x55c0c746ed83fe 0x1b26364818682af 0x184a2bfc57f030d) (w 0x131420846ef82b6 0x16e62dc82ce8de3 0x86a379c26d031d 0x69410d46f5804a))) (q (q (w 0x1be618d85ee8def 0x8c237dc2390dd9 0x132429e46fd8472 0x15442a780008dff) (w 0x154608c83f08a9f 0xfc2380c0bf06b1 0x14442a24703876e 0x1c1e05680da8e0b)) (q (w 0x83a384c2b30845 0x994107470b8d82 0xacc1a7470d8156 0x1c461e486708e1f) (w 0x1882389c0a30699 0x148238ac6150782 0x94c272471788a6 0x98c291425384aa)))) (q (q (q (w 0x9dc379425588b6 0x1c6627484fc8de7 0x13f238dc23909fd 0xccc1a5471d86da) (w 0x1c8626684128e3f 0xbac25e47238422 0xdb428044bd8982 0x1c9e265842a8e4b)) (q (w 0xaa415281e30de5 0x14b420d82188e53 0x140c28084d309b2 0xaac0f582948837) (w 0x67c10c472b854a 0x67e0d1852d09be 0x33a396c47d0a71 0x7d2001c0050006))) (q (q (w 0xaa415281c30342 0x1cc61ec835c8e5f 0x1bd60ff86f50df5 0x151a37dc33306c5) (w 0x1cce27c829907b6 0x1c9239ac0570bdd 0x9f40c7473789da 0x1014216473984de)) (q (w 0x169e2f385a68e77 0x62c10081470431 0x124025822e8e7b 0x1d0618684a68e7f) (w 0x122624384890d25 0x1cea3a1c409086d 0xa5c39c474588fa 0x1b5a3a3c2a90556)))))) (q (q (q (q (q (w 0x7b40f2818f0e72 0x131421546d78e8e 0x1d2e28385388e93 0xffe19083d907fd) (w 0x19c23a6c4530a45 0x2fc117474f8516 0x6f415447518296 0xa5c0f6818e8ea7)) (q (w 0x1d5615282ab0526 0x63a3abc3a70a5d 0xe9c29847598526 0x13cc14c822a8eb7) (w 0x1af61b486bc8ebb 0x1d7e00d801d0441 0x19c23b0c4670a59 0x6fc355476387a2))) (q (q (w 0xaac10d82210402 0x1d9623e874a8d57 0x14822afc55f0001 0x79437947678a0e) (w 0xa5c3a9822a8ed3 0x1dae0b2822e8ea7 0xaa43b6c2970de5 0x49c10e476f8556)) (q (w 0x1dce0a1821c8ee3 0x15143bac1c70455 0x1dde2798511053a 0x7fc11881c5045d) (w 0x134c28a818f038b 0x1dee22884be8ef3 0x8a237bc6f70439 0x12ca3bec14b0516)))) (q (q (q (w 0x8407c477f88fa 0x1e0e202842e8f03 0x1e1614c84f30461 0x17ba3c3c6d90a89) (w 0x8aa3c4c63d03b2 0xe9c1a4478b808e 0x9fc138818e8f1b 0x6240c682888f1f)) (q (w 0x1e4626f85448513 0x1b623c9c5070a75 0x1e562a58547092e 0x1b3e16786cf0b51) (w 0x1da63b787690ea9 0x1dbe29584db0849 0x1aae13d86ab0549 0x15262a484d30a95))) (q (q (w 0x152e01081a7028d 0x1bf233ac0230ce9 0x8d43c246fd89da 0x1bd611c86f48f0b) (w 0x67a34ac2430d29 0x13dc375419f8506 0x1e5e1c885508dd7 0x22aec55d0001)) (q (w 0x156400045538aa6 0x15662bd81868003 0x61a2bdc57d030d 0x164c0fe41878b02) (w 0x7f62c881fc8afb 0xb3a2c0c5b5059d 0x16ec16745918b6e 0x16d62de82ce8b27))))) (q (q (q (q (w 0xcc2167c5bf059d 0x170c19845b78b8a 0x101e2e784068663 0x176a2b3c5e50acd) (w 0x17942ac45bb8bca 0x7f62f281fc8ab3 0xcc22c0c5e50b01 0x179c2e943318bca)) (q (w 0x154e2f385528b7b 0x16422bdc5e70af5 0x178c2b745918bce 0x15de2f185768adf) (w 0x16c22d4c5e30b51 0x178c2be45b18bc6 0x16ae2ef85aa8afb 0x16322b2c5df0ac9))) (q (q (w 0x177c000458d8bbe 0x61e2ef81868003 0x15722c9c5df0b25 0x17342da455d8b9a) (w 0x16762d1859c8b6b 0x19f22d1c6eb0451 0x4bc39145bf85a6 0x171609784168b87)) (q (w 0x173609786a30419 0x173e0fd81f90d91 0x174e109820f025a 0x10e22edc7210419) (w 0x178e0ad85df89ee 0x179623b81ab0a5d 0xd241a782ef09ba 0x1a822f3c3a701da)))) (q (q (q (w 0x11f4315467d852a 0x4ec10e46a38c5a 0x17962f2852a8dd7 0x5d2390c34705de) (w 0x1d62391c1d900ae 0xaac15281e303d6 0x1e6614b82a88eb3 0x1e6e3ac878f03c6)) (q (w 0x1afa3cec2ad0699 0x8623cfc74d0992 0x1cf410087a1804a 0x67c0df818f0e7b) (w 0x1aae35582ab054a 0x160409885a5055d 0x14823d1c4130822 0xfd23d2c413098a))) (q (q (w 0x6a423b47a7862e 0x14bc10c82f30f53 0x1eae26984d90a5a 0x14c429781a30d4d) (w 0x13ac1b585008d4f 0x5340a786c889d7 0x1eb62888546829b 0x51a355c27b0d55)) (q (w 0x86410d80250352 0x1ebe298852f09be 0x1cf6100873d0435 0x7ae0f581e3031d) (w 0xb3a358c3bb0d61 0x14e23d8c313062e 0x115425847b38a1a 0x1ec41dd87b28f6b))))))) (q (q (q (q (q (q (w 0x143c2c247b3895a 0x1ac425687b10a76 0x1ede05480da895b 0xfc23dcc3bd07e1) (w 0x1d4406a47bb8776 0x13c43d6475182de 0x1efe228868a8f7b 0x14ba3e0c2350dd9)) (q (w 0x42b847c38a2a 0x1eee1c487ba8f8b 0x10442098131055d 0x49c05187508f8f) (w 0x7fc11a86ed0436 0x18d4089875189f2 0x1f2e05d83488f93 0x14f23e4c27b0f91))) (q (q (w 0x31406c47cd851a 0xa3425647cf80a2 0x12b614387b30b0a 0x190a3d9c1d703a6) (w 0xedc1f883850d06 0x1f4e14c85468fa3 0x1f44321851109e2 0xa643d647b38f66)) (q (w 0x101432484ef0fa3 0xef42dc85a90f8e 0xfc41898317076e 0x1a2c1c2845107ea) (w 0x191c256864f0d06 0x75c0e981130f66 0x1042256c27b0f92 0x141c3a647b388a6)))) (q (q (q (w 0x15642ca82688f93 0x1ec23eac2470b2b 0xfd428482470b0a 0xfca123c5270a42) (w 0x1ec416784b5060a 0x131428487a28faf 0x1f6620281528f47 0x1f5629387d50a41)) (q (w 0xd3417880230569 0x1232178c0b901f2 0x17743e38405050e 0xc142c085910b4a) (w 0x114c0e983f30962 0xbc408f87888fb7 0x1d3412c85ff0666 0xc4c22984ab0f46))) (q (q (w 0xe441c3838d0fb6 0x19042298247070a 0x1f6e08981d303ae 0x91e12384af07e9) (w 0x12be25687db0c71 0x5d420b8055055d 0x161412286708fb7 0x614134448d891a)) (q (w 0x10143ed812b091a 0x16742d285dd0f8e 0xfa43eb85810b22 0x14841c3839107da) (w 0xc4c18b87a30e9a 0x123622984b70966 0x167612f850b0a49 0x18e23d1c4f10a99))))) (q (q (q (q (w 0x8242578641091a 0x4643ea44af895a 0x138c1784247848e 0x47c07c854b043e) (w 0xe4430080b904f2 0x75c2f88247070a 0x5a410481d903a6 0x1934246864708a6)) (q (w 0x12b410484af0c8e 0x6cc0db853a83b3 0x6cc0db853e848f 0x123606286c6836f) (w 0x1a2c23782950f79 0x12be05180da895b 0x14406c803b02e1 0x118c2de85888be3))) (q (q (w 0x16f60cb82dd03ba 0x1ef62c085d108c5 0x1ef23e3c19705ba 0x122c29c47bd832e) (w 0x1f5e2ac85868fab 0x5c20b47db83ba 0x17062c085c08fbb 0x65c231431f863e)) (q (w 0xabc2af85ac88c7 0x8d410d47df802e 0x5c06d47e183fe 0x105c16c831e802f) (w 0x1bb41de81270f8e 0x1f8e13d82fb046a 0x1ec3c484ad0c85 0xfd413d83c90fc6)))) (q (q (q (w 0x15fa03dc3f1076e 0x1ea256c2490afa 0x1e5203dc11303b2 0x8d414c82a304ee) (w 0x1f8e27881cf0afb 0x1f9606680cb0011 0x19a41e487e30cdd 0x44c1f883b700f6)) (q (w 0x1014268407b83b2 0xef418f46698916 0x14823f1c3f505f6 0x117622e82d90de2) (w 0x1f8e08983f50fc6 0x2ba3f3c40d09a1 0x1f6420a47c58f8a 0x12342bc813102e2))) (q (q (w 0xef406287df0b6a 0x74406d80d9011e 0xbec22e87e300ae 0x1ec0ec811307ea) (w 0x1f6608983f080f7 0xf4217407b80f6 0x1f8e2028412807b 0x1fa611a86f30441)) (q (w 0xc1618083050855 0x1f8200bc055002d 0xec01e47eb84f6 0xf616c82ae8077) (w 0x105c231c2dd08c5 0x157c2ea85ad007a 0x123c26045ad8aaa 0x1fb620284108bab)))))) (q (q (q (q (q (w 0x1f72083c0df020d 0x9ec37647dd8262 0x28c3f447ef846a 0xbfc03847e981b6) (w 0x7740c182910212 0x4262cf85690b16 0x16840ee81830521 0x1c42b3855b0b0e)) (q (w 0x244082810305fe 0x35402a81090aaa 0xa8a038c7cf01b2 0x2941cc41058532) (w 0x16e42c985550b92 0xdd404a83308213 0x8c611a82308307 0x19a2148c2350455))) (q (q (w 0x14f429c84ad05fa 0x143c04785bb0306 0x1f6c06c80db0b0e 0x8240c9816d03ba) (w 0x169c01e42ff836e 0x14e417e848b0bba 0x104c20b84c5002e 0x6dc2de82ff0fc6)) (q (w 0x8d40e242ff87e6 0x36405f84f90fd2 0x137c29741c580ae 0x156e13d84ad843e) (w 0x15622b3c7dd0b59 0x1f1c2e886b1051a 0x49c2f8856708c6 0x23c18a81d5038a)))) (q (q (q (w 0xbfc02b80d901b6 0x7641e481b707e6 0x1ef20dbc11300f6 0x123c2a441c585c6) (w 0x28c3f5864085c7 0x1e1432142ff81aa 0x6dc08982ff017e 0xee202803a836f)) (q (w 0x35a231c3330699 0x13441988183012e 0x9241228523081a 0x77433885870fb6) (w 0x91c1c3811d07d6 0x1f5204bc1930a0e 0x77404183e9062a 0x16ec2b2858d00c2))) (q (q (w 0xdc01d856d0ae2 0x36c04787c5015e 0x5b4098809701b2 0x91c1c8838d0326) (w 0xa3433840978a0e 0x15d42c8857b078a 0x10540cb840502a6 0x23c3e280170fba)) (q (w 0x91c0b880d901b6 0x105a0c1c5f10a0e 0x16940ee82af08be 0xbf429c42498b0e) (w 0x148a1f4c3c507e6 0x60a1f5c45f032a 0x16042c381dd00ae 0x82404b811307d2))))) (q (q (q (q (w 0x91c1c88387071a 0x160204bc50707d6 0x1f9a0c1c083062a 0x1bc429143eb8a3a) (w 0x7f413482af07d6 0x1840c181dd030a 0x16ac2b2858d0b2e 0x15c42b780370662)) (q (w 0x23c05787c50ada 0x82408980d901b6 0x64c1c88387071a 0x41a030c13102da) (w 0xf1c0c281b3036a 0x153c2b982cf0492 0x606080010abe 0x54c0ee85770b15))) (q (q (w 0x105c0d88405032e 0x15400b8171082a 0x1bc04140018002 0x54c2ba8591062a) (w 0x4c00b8415080a 0x5c406d808f0f8a 0x824000805703a2 0xf1c03883f28003)) (q (w 0x15c02a82490b02 0x6d4080401381b2 0x1f1404880130366 0x406c80d500aa) (w 0x18410481130be2 0xe341c38391012e 0x18e40ec807b036e 0x4e23781468003)))) (q (q (q (w 0x1fbc3f580250a62 0x28c3b8401784f6 0x2fc0a580d502de 0x8d40ff82310456) (w 0xa64388864280c3 0x13e4030806f8516 0x1c627c823080c3 0x1ee03880bf05fd)) (q (w 0x1ec14b86f30ea1 0xd32000c00100c2 0x2030c3330172 0xa2c29e40018226) (w 0x23e060848c80f7 0xb3a048c50f0a75 0x11bc3454097877a 0x4061e483f0815f))) (q (q (w 0x41e2da85d708c1 0x10da098c5e10915 0x1f820b6c49302c2 0x18040b8c2790172) (w 0x1a1c32681838722 0x7b43ca4193870a 0x6c627982990afa 0x64c0d9c3f1076e)) (q (w 0x60c08041938c96 0x40ec81930c9e 0x8d414b82a28307 0x14540c781e5036b) (w 0xe14298852f08de 0x60c326810104f6 0x76432581930c9e 0x1e52000c1130002)))))))) (q (q (q (q (q (q (q (w 0xa543c34183852a 0x10520c9c1ed03ca 0x11ec29c41b7880a 0xd2c17682b483a3) (w 0x76600280b30692 0x14b20eec5150a59 0x7f60c786cb08de 0xfc2124c38507e1)) (q (w 0xeec2da42698722 0xeec2dc42ff878a 0x7940c74331878a 0xb64208434b83da) (w 0xfae2848520877b 0x12ca230c7a10435 0x1236209873b02d6 0x3e228ec33b0011))) (q (q (w 0x125c2a2454f80ce 0x11b41d7867e8ab3 0xd161a2821e8acb 0x14b423080130431) (w 0x1232009c4d309b2 0xad2246c40508fa 0xc141f9456785de 0xfe01f82bc860b)) (q (w 0xc1417e82f90855 0x15a61e383f2860b 0xfc22b6c1550455 0x10741a6456f8786) (w 0x22c00c806c883b 0x114c25940198112 0x22e1d3834e80db 0x1e622b8c4670a55)))) (q (q (q (w 0x1d54138878f0696 0x15de27b876a8aeb 0x64e277848f0325 0x130a2bec2590d75) (w 0xf243cb458788d2 0x163618d83f48b17 0x51a009c0130f55 0x10822cbc21d0dee)) (q (w 0x13fa2cfc46b0282 0x10da2d0c4e90886 0x13fa2d3c4350dc2 0x72c3ba45ab8892) (w 0x13b43c586fc8b5b 0x1e443ae45bb83fe 0x59a2dec161093a 0xecc34145d1808e))) (q (q (w 0x68c15145d78502 0x119c33b85aa8347 0x17c620287b28bbb 0x7240a3875f010d) (w 0x7261b4869e810f 0x1bea334c1230f35 0xee41f84677819a 0x904346469f870e)) (q (w 0xd1c01383488d1b 0x1ac605580d4804f 0x123c2a146bb8232 0xf742a446e189de) (w 0x6da37dc4950de3 0x13d41b141b7825e 0x1c4614085308dfb 0x14b23a8c2810a5d))))) (q (q (q (q (w 0x1d7e23a851104fe 0x1dae1b0830b06c5 0x86a3b8c36d0f19 0x10fc38c47758486) (w 0x1e1e09083fc8e33 0x1e461ae804906c1 0x22c26b841909f9 0x47436d408b81da)) (q (w 0x13f619b834881db 0x15220eec46703b9 0x22184c3070612 0x137429546db8f22) (w 0xb9c17583470f2b 0x46408042e785d2 0xba6164835c8203 0x8ca184c309097d))) (q (q (w 0x13e4119479b8516 0x1ef628885708f43 0x19fa3e3c3a7068d 0x56c11747cf874e) (w 0x68e0d1868a8fab 0x1472050c0e30141 0x13d41af8361058a 0x70e0e184a681c7)) (q (w 0x80609e82010431 0x8aa28ec1df0ad5 0x13bc21a456b89ee 0x158627b85608fbb) (w 0x10ac21781b902a1 0xcdc059820282a3 0x1fa608686b08fcf 0x1d4a2e7c5cf041d)))) (q (q (q (w 0xa5c2b647f189be 0x1bae05d86ea8adb 0x1fce3ae80470f09 0x95c0ac809f019d) (w 0x7fc375409f8456 0x5843a146eb846e 0x58414b822a8e87 0x114420947f589ee)) (q (w 0x1a2634483548fef 0x14b23fcc05701b5 0x1c121d5c3ab08ee 0x1ff624787fb89de) (w 0x13fa2dbc5930b6d 0x9b410047ff889a 0xa6435b42018482 0x2006089856e8d6f))) (q (q (w 0x1aba401c2050455 0x6b423b46af84b2 0x96415142f585ea 0x201e26e834c900b) (w 0x1002404c4970f1d 0xf041f84307860e 0x203616d83989017 0x1b0a407c11307e5)) (q (w 0xfa61f482f9098e 0x1c12361c4f70e85 0x1e323a1c4f30532 0xed2408c33306d2) (w 0x8e42dd43b58502 0x169e27485a68b77 0x16fa33bc4f90ced 0x8d43b445bf8742)))))) (q (q (q (q (q (w 0x16f627b85bc8ed3 0x762409c4e70b55 0xa742de41d9866e 0x117616d845c8b7b) (w 0x107240ac1370fdd 0x14bc29884ad09ba 0x2e414283b3083b 0xd340148566902f)) (q (w 0x1a94256853109ba 0xa161d980b9050a 0xbd629882f501f1 0x16e4256c5a9055d) (w 0x1a9609a82108b53 0x2066276823f09fd 0x206e07b800501d1 0x206240ec2ef0a61))) (q (q (w 0xa0c298444d889a 0x30c1aa481f88de 0x208e09084009043 0x20961e483c30c9d) (w 0x1d32413c4cb06a9 0x105a368c4530da2 0x4542f4441788a6 0xc6c31e4115821e)) (q (w 0xc1e18383fa8bd3 0x1a4a414c3690f8d 0x105420982e108ae 0x31c1e886889057) (w 0x31c1e58354905b 0x16ce2d982be905f 0x20c61f982db07e1 0x2034419c5930b91)))) (q (q (q (w 0x3a607480f6901b 0xd8207bc11f054d 0xd8619d84f90196 0x1c12176c2ed1039) (w 0x740be48099012 0x6ac07c481d82fe 0x171c1ca41ad835a 0xb241af45c78b02)) (q (w 0xbec25840e381c6 0x1bb21afc4830a72 0xee42dc4237846e 0x55436a4835877e) (w 0x153241bc2290cfa 0x13dc3ea4839852a 0x19ee283867a8fab 0x20ee1e880c706a9))) (q (q (w 0x10da41ec045058d 0x16c415f483f887a 0x44406d42bf8b72 0x44406c48418e6a) (w 0xc762e0831c9087 0x1cda22dc45b0d25 0x174411645c1847a 0x174411547378456)) (q (w 0x15122e8c1ff0462 0x157c2d9484589de 0x8cc15b87008b67 0xaa380c4f70876) (w 0x1092015c0630566 0xccc41448478566 0xe9c19980269053 0x6640ce84129093))))) (q (q (q (q (w 0x213628385229097 0x12da427c55d0af1 0x49c10948518f62 0x115c22a869290a7) (w 0x96012814488af 0xfba42ac259041d 0x121c29c4857870e 0xaec3c14487878a)) (q (w 0x5ac3f1414f829e 0xdcc290416b8e76 0x3242af43738a12 0x1542aa40c38186) (w 0x1e0e1b783488e77 0x3520cac1950d25 0x216e0518859818e 0x116429082db0961))) (q (q (w 0x21761d6871085b7 0x10b2387c0b70e1d 0x217e23e872d098a 0x35a430c11507e5) (w 0x1342431c0510192 0xc0c3a5437786ee 0x219e13d87ae90cb 0x1662285c50b0a45)) (q (w 0xaaa2ccc26b030e 0x1df435a486984f6 0x59421c46b590be 0xa4c14b818e8efb) (w 0x5d2436c22d10d7 0x12c200ac00d002a 0x1f32437c2f90606 0x124c21d47cd8a1e)))) (q (q (q (w 0x143c122853c90e3 0x123c20487dc90e7 0x13cc119443d887a 0x75c0e9857e90eb) (w 0x18c43de862c90ef 0x1dba318c6330c52 0x119c347825910a6 0x214e28982d48edf)) (q (w 0x84a3e8c4f30fa1 0x20fa130c12904c2 0x20fe2778409091e 0x5d23e9c4f30fa5) (w 0x1d4c39b48798336 0x1d4e0ff84f30532 0xaac43dc2770529 0xa54152487d8552))) (q (q (w 0x21f40ef81e70de6 0xaac0f3829490fb 0x13cc0c1487f854a 0xa5428e82a89103) (w 0x80428a83aa9107 0x77c0cf851d0d4e 0x67e13d88690d1a 0xaac15282930a39)) (q (w 0x1e3c28e87988757 0x27a346c3ab04e2 0x13cc41b818f040a 0x9bc13e8882813f) (w 0x13c06c426f90fe 0x7840f4818e8f33 0x7a606387e883c3 0x20de063810d01a9))))))) (q (q (q (q (q (q (w 0x8da30fc7d10c3d 0xa041d54869827a 0x27a43fc23b0242 0xa6415181df03ce) (w 0x1c1418783e2813f 0x14241be48838f5a 0x120624084b4910b 0x178e3ea84e10bc5)) (q (w 0x5ec0bf844b0291 0x221e242853a8293 0x832201c4030875 0xc841fe48898336) (w 0x223624284b29117 0x178a447c78f0549 0x77c39c45e3888a 0x10da0efc3ab0e8e))) (q (q (w 0x6742ca48918e82 0x15b4379419d8376 0x165614587628adb 0x5fa2b6c1ff0ad9) (w 0x126425f483d907a 0x1d2623e87489127 0xd62446c2471119 0x116422d48958572)) (q (w 0x12dc17e84b288b7 0x226609081de912f 0x20f23ffc4e70ffd 0x81433c830d03c2) (w 0x7860ad87d50bc6 0xb3a2f1c3cf1129 0x4742c640c38186 0x19e611d88988b1b)))) (q (q (q (w 0x1b1a137c12104dd 0x1662363c2bb0572 0x27a0ccc2450332 0x1a9a04fc23b0a22) (w 0x2fc35a41bf837e 0x1d7c14a483d86aa 0x1eb244ac5470ebf 0x1eb62888545061e)) (q (w 0x1b9243bc55510ed 0x4743fc46e5823a 0x90c13d80128ff3 0x8ac2ab87368027) (w 0x71e0e382289133 0x170a130c2610ba5 0x15aa2e9c2130d5e 0x14740bf46af840a))) (q (q (w 0x1fee24e87fa9137 0x1fea448c8910871 0x1fee3c7827f052a 0x13cc14c87770ba1) (w 0x21aa2e8c23503fe 0x10c02f489d902a 0x982450c81d113f 0x7741a548a3835e)) (q (w 0x169c249818e914b 0x169e23784db0a2a 0x1c12453c46f031d 0xc541f94705894a) (w 0xbae17585e49153 0x14aa382c7ad0e09 0x4a410642eb85d6 0x21261b488489157))))) (q (q (q (q (w 0x5b2456c2df0fbd 0xcb4417416d89ee 0x20e62798838905f 0xeaa2b6c2410ad9) (w 0x90443e43ab8476 0x67e120819e90fb 0x1a320efc23b03bd 0x110c2d3468d8476)) (q (w 0x169e11a87528887 0xad20f0c44503c1 0xbbc2818419004e 0x14ac1b684d7068e) (w 0x1d4e39284d3074e 0x1ada142c8170509 0x145445346b78476 0x9d440bc52f0a62))) (q (q (w 0x134c26f823284eb 0x9ce139873c914f 0x1b2e36587c3031d 0x174a39ec4db0a5d) (w 0x7ec10845d3825e 0x22be22885c28f87 0xb520a9c03302a5 0x1402458c3a1075e)) (q (w 0xa643d648b3847a 0x189c11e8752916b 0x10fe21f86de916f 0x1a0a36fc3b30e21) (w 0x44c42c47fb8ff6 0xa9c0f186a69173 0x22f6451878e9177 0xa0413a81e5054d)))) (q (q (q (w 0x23061f483f2917f 0x63a181c3030b65 0x2dc07c48c382c2 0xc042d9406380c6) (w 0x133c0fd80e506ae 0x22e645c863686af 0x21aa462c3a71175 0x1cd4462863908ea)) (q (w 0x83c09782590eb6 0x35c02a83570422 0x188c4318427018e 0x19cc14588ba86af) (w 0x17ac2fd83550502 0x354088810d07a2 0xd5c3fd8621018e 0x42c42c4357874e))) (q (q (w 0xd5e45c8357118f 0x6fe15281bf0555 0x14ba223c4471031 0x231c34644438886) (w 0x10521abc3571033 0x13842b540118022 0xadc23d828b0876 0xd541ac86890ce6)) (q (w 0x44c06a441589ee 0x231e1d387fa9173 0x137c28281d10e01 0x1ee282807b09b6) (w 0x1ac0e8c32305a9 0x1d6c23a83fd01f2 0x4bc2ed406b874e 0x176e05f84148647)))))) (q (q (q (q (q (w 0x9d2380c2b105a9 0xb7425948c982c2 0xc2c18784349197 0x1c04159841900d6) (w 0xbb41b7812105ea 0x1374289834d0d52 0xecc36f852f0e7a 0x13dc1a885ff0502)) (q (w 0x6fe09081be80d7 0xd5c05580a300d5 0xdbc090888a80d7 0x137403d86a9076e) (w 0x23241da852f10a6 0xd442ff82810766 0xd5c05180ab00d6 0x1ee05585fe80d7))) (q (q (w 0x22ea17ac3851001 0x3e40d6867510d6 0x14418141ad8502 0xc0e06c83590d12) (w 0x201a035c06b0c45 0x48442e852f035a 0x6fa0d6c3b30502 0x111c03541bf8502)) (q (w 0xdb438c85e68617 0xc0c2fd430f8c6e 0xa8c08586a70766 0x10540b0878f111e) (w 0x19cc1458427047a 0x31c18783c106aa 0x28c05580a7015a 0xc3e22187108607)))) (q (q (q (w 0xc0c1dac23d0b41 0x1ae185835700d6 0xc0e1d98281061d 0x180a035c06b0c45) (w 0x1962185c60f118e 0x28c18585d7035a 0xc2e1ab80ab00d6 0x36401a8313057d)) (q (w 0x20bc1b283f31062 0xd440898825018e 0xc2c035866b084e 0xc2c17a87fa857f) (w 0xbe408442bf857e 0x3641f98831006a 0x44c1b2882f1002 0xc3e1a88825018e))) (q (q (w 0xc3c20ac2990ff9 0xc2c1ab80ad0a36 0x231c31942bf857e 0x18ca185c2bf00d6) (w 0xbd415f806b0ff6 0x1ae15f830b0c4e 0x1e72185c4190699 0x174c2e6830f8146)) (q (w 0x4c62c2813086af 0x1f1a21ac86b0b45 0x13cc45a4443856a 0x175c0f486088ce7) (w 0x1aa60f486068d4f 0x9fc14a84f31011 0xa5427988828e33 0x1a0c34583a108de))))) (q (q (q (q (w 0x1c661f383510e32 0x1e7622882ad0fd9 0xe84294830907c5 0x12640e643098a92) (w 0x14a606386b087c7 0x1fb626b84e30455 0x35405580c904c1 0x183c0d781190156)) (q (w 0x214e12c82810f1e 0xdba187c30f0b89 0xd1a42ec3e706a2 0x135c318867f0f3a) (w 0xa5424b88090612 0x9c4315834b031e 0x105428d827b04fe 0x13cc14c88828613))) (q (q (w 0x217418486830742 0xa8a184c3e706a2 0x21c226bc1f10482 0x207c39e86cb09a6) (w 0x862318c27b0d3a 0x109239ec241026e 0xa544044345868a 0xc6c2fa479d84fe)) (q (w 0x217623982d49013 0x17fa438c1e90bf5 0x21ac44c488383d2 0x14bc23784df047a) (w 0xecc18182810e22 0x16aa181c4ed1106 0xecc3a84711847a 0x17741a0841e8ea3)))) (q (q (q (w 0x106c009434188ce 0x106e13d82430a02 0x492280c7a90a59 0x7f423784b9010e) (w 0x88426f854b0a5a 0xd2c1a182a30eea 0x4c13987af0e36 0x90c20d82850d56)) (q (w 0x13541a0401384f6 0x106c00984490b56 0x137c28040138486 0xebc1a187750442) (w 0x106c13d82430f5e 0x2ac4318260810f 0xab42e24125835e 0x1374228834d03fb))) (q (q (w 0x9d414b88be84c3 0xe9c0f485fb0242 0x13343fb852a84e7 0xe9c1ab86bf09ba) (w 0x9842974275825e 0x28c13a82590eb6 0x1812130c3a70ba6 0x964140878f024a)) (q (w 0x9861308638824b 0x16fc13ac32705a9 0xe9c1508401060e 0xd34051876e8687) (w 0x1094012834c8837 0x1e3c1a58892804b 0xf5c37044b984e2 0x14b620a85d08a03))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc11a8461028d 0x216a2a5c27b03fe 0x205a2dfc7eb021a 0x227c0a445c58f1e) (w 0x21ac0aa86ad0006 0x6240f8823b0cd2 0xe9c01384428293 0x21741eb87d08887)) (q (w 0xb0c21d45d18f9e 0x2f20b1c49f02c6 0x11dc3ad42c38132 0x179426f827b0e7a) (w 0x8d443345dd874e 0x1aae05585d28bcb 0x110a38dc4ed1165 0x14bc236876f89ba))) (q (q (w 0xd0e1d383430eb6 0xbac236c2a10801 0x11b417647a98a5e 0x1374221834705ce) (w 0xd0e1d383430f52 0x12fa221c4dd0f8d 0xb9c3b7446d8952 0x1c72175c3a705d6)) (q (w 0x22c3b8471d89a6 0x110a045c36d074e 0xe9c3ad852f0832 0x21743ca87c68833) (w 0x1c72221c3a70e02 0xdb41d3852f0832 0x1e7411d81048833 0x1b2a082c4f303e2)))) (q (q (q (w 0x1c6430b471d903e 0x105438c86528c2f 0x84c04987de882b 0x114434582590d7e) (w 0x53c0db841305c2 0x1942049c405025e 0x185c20a80930e32 0xc2429686268127)) (q (w 0x14cc25584fb0126 0x174c00a82ae8127 0x16041c281c50b4a 0x43c3dd83f1060a) (w 0x101428d86df0bfe 0x4bc3f182e108a2 0x20943098643036e 0x186a00ac4ab06a2))) (q (q (w 0x1ac31d414f80d6 0x24c31b80150412 0x24e035865a802b 0x207a00ac0150c71) (w 0x181a0e2c54b05ea 0x71431142af8232 0x43406c4015802a 0x5600a8636838b)) (q (w 0x190a170c38f07e9 0xe142b743098f7a 0x183a20ac309071f 0xecc38c852d821e) (w 0x2182184c4150612 0x1b7c25c8311064a 0x1374233841b0e02 0xf042b8868f0a26))))) (q (q (q (q (w 0x9ec31144158612 0x105620a868f0837 0x12fa2a5c4b91161 0x141429c847b114a) (w 0xf04233854b0ec2 0x12e625c82d48a97 0xe141f783110a95 0x5418483c1082a)) (q (w 0xe2436740158c6e 0xedc1f883f3007a 0xc1420881350c3e 0x17ec30d84050fc6) (w 0x188430882810ff6 0xb5c228851b0c32 0x49201ec1ab08ee 0x1144184c2590646))) (q (q (w 0x152e3a18632882b 0x11ec0b5c16b0965 0x18cc3fd862b0a96 0xf420a862d0c52) (w 0x43c2fd403d88a2 0x17f22c0c2810a97 0x10542d2c281021e 0x21c201ec03d0b02)) (q (w 0x5ba20ac6110502 0x1f8c0a9c17502a6 0x1f342c2812b03ae 0x1eec2da82cf0af2) (w 0xa043c785fd035e 0x1054184862d0c52 0xb5c22883f307d2 0xf41e081ab08ee)))) (q (q (q (w 0xa040878604807b 0x16042d282590646 0x18ca01ec451007a 0x4ae330862106ae) (w 0x53e30e872d029d 0x4920b7c06b0d45 0x53c0b7825906ae 0x141409583c10a72)) (q (w 0xf433f852b09ba 0xf600a827b04b2 0x12842a483b70aa1 0x1dc00c41258536) (w 0xc442f5801983d6 0xfc41f7810b0236 0x9fc3c781250e2a 0xd4445885fb04e2))) (q (q (w 0x1de1d783b3070a 0x13340fc81af1055 0x19ac09786bf0f1e 0xb5433986610c66) (w 0xf041df83b904b2 0x49642986328237 0x1afc10980d101c9 0x643c7412b825e)) (q (w 0x17b400cc27f04e2 0x53e188862d0636 0x4ac32e80191011 0x42c18882d5029e) (w 0x96408d83f107de 0xe841d7807704f6 0x5401e83850766 0xe14087856e8033)))))) (q (q (q (q (q (w 0xf62eb86830bf6 0x1ac03bc2350f5d 0x14bc282872d0c36 0xf438a86210c3a) (w 0x152c1f8410f86a2 0x1c5408783850766 0x174a01ec351007a 0x1dc319410f861e)) (q (w 0x198422884dd021e 0xbd434185310a5e 0x1cb40494077807a 0x14bc28283c10cba) (w 0x24c087816e8127 0x14e426e853108a2 0x24e29785050782 0x216408588bb0229))) (q (q (w 0x14f414587830146 0x13742828093050a 0xf427d83510a5e 0x5400c80770782) (w 0x11f408c86088033 0x6201ec06b055e 0x1a9c316401985ea 0x1de00a866b04f6)) (q (w 0xb52049c1e90c45 0x24c40683710ce6 0xc4c41883f10a36 0x9ec33f847307e6) (w 0x24c13d81248127 0x6430980770786 0xfb44004019871e 0x11443a1847b0962)))) (q (q (q (w 0xa0429640938cfe 0x19cc45840938126 0x24c1d9852d021f 0x14ba00cc0770032) (w 0x190c00c851105ea 0x7a4417880c8033 0x20c41f8851b00ef 0x24e1e083f307d2)) (q (w 0x24c03586a31059 0x344107409384f6 0xf429c86890992 0x9ec14082590782) (w 0x64049827b0b4a 0x131c41e403d802a 0x216c3c140938e5a 0xfc41c2852f09ba))) (q (q (w 0x641e084fb06a2 0x5942b54019807a 0x660898018807b 0x180c13d81e90c4d) (w 0x14ba08dc0190502 0x46c32c8511021e 0x16fc313410f8032 0x1cb2092c01903d2)) (q (w 0x1414035865307a2 0x5400c86550a5e 0xecc142810f0236 0x5600c81250c06) (w 0xb8200cc47d1059 0x20cc1cc410f862e 0x49602a87b68237 0x122a095c0550e0d))))) (q (q (q (q (w 0x520a7c5390376 0x1e2c3bc416f87ce 0x1ec20f5c1ff09a6 0x9c61f983f10712) (w 0x157a142c28f0a7d 0x422157c0ad014e 0x20c41ac82f90712 0xb82084c3f307e2)) (q (w 0x16408488350632 0x2942aa85530ac6 0xae44064059801a 0x20c40f4882f06ca) (w 0x188c28d83f307e2 0xb862eb86a88213 0xb8433388c100ed 0x18ac1f983f11062))) (q (q (w 0x1de035851b0212 0xd402c832f0f89 0x3541aa8359001a 0x4d4008405981b2) (w 0xf0c03b40118e0e 0x824063805880ef 0x146c0b7816900ee 0x9ec44e84d680b3)) (q (w 0x1661e1805880ef 0x162084c13d0fdd 0xa4c35740598226 0x9cc308416f9136) (w 0x986130862284e7 0x12e2139c01504e6 0x9415887010642 0x136c347846704fe)))) (q (q (q (w 0xe9c2b8851309ba 0x5a012c01504e6 0x5e00a8025074e 0x9400b827b0d1d) (w 0x5200bc015074e 0x1742012c61304c2 0x6431e42618ce6 0x9431d82610c86)) (q (w 0x1792012c015002e 0x48c4624261874e 0x1dfc29d87890516 0x18f4309864308fa) (w 0x1d6c22885050d0e 0x941d3869d04f6 0x5631d8017002a 0x171200bc0590c6d))) (q (q (w 0x1ec40c40258292 0x7ac004405990fe 0x1bac40a869d0166 0x8d403dc7eb113a) (w 0x5c1d380590c46 0xaec1ac4015802a 0xcbc41040598192 0x52606381c48193)) (q (w 0xd320e2c06b0029 0x6a426e847705da 0x9ec2ad869d0a62 0x9840e241a9874e) (w 0x63438e41eb802e 0x2074022805e831b 0x7c444d86310246 0x6340ab8241033e))))))) (q (q (q (q (q (q (w 0xe9c00a8445103e 0x1160f581c5002e 0x67c0d4810b10b5 0x1140f581c5002e) (w 0xb540b186ca808b 0x2ec23984750012 0x14c426985130166 0x71413d869d083a)) (q (w 0xe9c00a80450812 0x50c4234015802e 0x13fc181844e802f 0x5431f823d09da) (w 0x4c31f40458c46 0x18fc0228087002a 0x1160228261002a 0x1aa0abc0150c7d))) (q (q (w 0x21c03540138026 0x4e02281570026 0xe9c02285e500d5 0xc3425240138026) (w 0x21e39c82a2808b 0x1dca0abc3db0d79 0xda41ae41638176 0x3fc06a418d8666)) (q (w 0x5dc15140fd81fa 0x5540f8808681ff 0xe0c126809a810f 0xe7c28983350f1a) (w 0xe7c1fd85130a5e 0x5de11d86ac8137 0x67e1ea83690135 0x18d20d4c3d70fa5)))) (q (q (q (w 0x1d4c30541c5833e 0x14a445b862e83d7 0xe7c34e83e703d6 0x540e2810b0a26) (w 0xa8429741c5838a 0x716289839f038a 0x14429782591179 0x1a7431280ab01b6)) (q (w 0x1854289839f021a 0x67c300819f0d1a 0x1d4c31f419f838a 0x71411e863e838b) (w 0x1d440cf81c5802a 0x1dc012419f8a26 0x14741514025874e 0x8ac269875683d7))) (q (q (w 0xa8c45281f50aae 0x7fc13d814110d6 0x93611a86690fde 0x8d412683a710cd) (w 0x20a42b3875a849b 0x13e4065886d04fe 0x1802002c207000a 0xe9c0df82618d56)) (q (w 0x1431286150c8e 0x1e32002c24d038a 0xccc1b48849017a 0x18541308646817b) (w 0xe9c0df80bd0c4a 0x1612681c5000a 0x18020dfc3690685 0x174c05180ab035a))))) (q (q (q (q (w 0x6fc31286150c8e 0x7141268005074e 0xf641b086da800b 0xccc1b488490886) (w 0x67c31a81ad89f2 0x1ac2002c1c5000a 0x1e3c35681bf817e 0x180411d824d853e)) (q (w 0x1894346810b0cf2 0x21ac0f541098212 0x1d6c29784750a2a 0x7140cf81ad0212) (w 0x4261d380050476 0x11f432481bf0fa9 0x1474151828b0a76 0x193c26f85050a2a))) (q (q (w 0xe9c11d809f0a5e 0x1a3408586790c02 0x71400280250c96 0x180411d8625049a) (w 0x14346810b0cf2 0x1411d807b038a 0xbb42ee4025874e 0xb5203dc27b00ee)) (q (w 0x8b41ec829f05da 0x2f410380cb06c2 0x20a403d86790d1a 0x42401284f906d2) (w 0x16002823b033e 0x8ec14f86ad0f1d 0x207402f817e804b 0x1ee0a6817280bf)))) (q (q (q (w 0x27e20488c30875 0x210a05ec28f110d 0xf5404d410980ae 0xf14241853e829b) (w 0x126c16087dc833f 0x36400680d4835b 0x10f4025883e801b 0x1c041d283468097)) (q (w 0x98c45541bf85aa 0xcc01a842e838b 0x722019c03b01b2 0x1764232403b8172) (w 0xc5c3da41c98b0a 0x936102834a83d7 0x33a130c7370552 0xb241b342738132))) (q (q (w 0x152426e8495053f 0x76a150c4f10a8e 0xfc21542e18fae 0xe1c1f542f5885a) (w 0xee1d4803a8607 0xb2418682990a91 0x1bcc3ba42c987b6 0x8f4275430983fe)) (q (w 0x8ac07f8236861f 0x3fe12081ff0ada 0x170a11bc5b105e9 0x2ac38542f588a6) (w 0x2234349431b84ca 0xe4c1c5825f04ce 0xd0e1ec87908647 0x11e21abc3d50f21)))))) (q (q (q (q (q (w 0xc2e26084bf0616 0xb04272838105a9 0x8d43b943718812 0xcdc129438383fe) (w 0x99c291438f8fce 0x148a1ccc58508b6 0x75613381d510f2 0x99e0ff82350fe5)) (q (w 0x1d9c1af83230e99 0x179a191c4530a0e 0xfd21cfc36d0116 0x99410943a1871a) (w 0x13b438843a78156 0xee6234841e875f 0x21b20f1c1e30e71 0xe8c16a43d78daa))) (q (q (w 0xb0439843a38762 0xe7416a43e989ea 0x10c0bf43eb874a 0x1114162815d06c6) (w 0x10242ef404389ea 0x11a422584c282bb 0x74619481d086c7 0xb52194c72f0a89)) (q (w 0x1d7c3d643ed874a 0xcc4286872c882b 0xcc62d785b10b22 0x10041ea832104e9) (w 0xffc1f643fb87f6 0xe761fd839d07f6 0x1d921f6c23d0e49 0xe5429043fb87a2)))) (q (q (q (w 0xa3c146839908b6 0xe5616785930b92 0xda41ce43998a0e 0xffe1628676873b) (w 0x1d62126c24d0545 0x22920f1c74703c6 0xb1a200c1e50f1e 0x1052025c43d0096)) (q (w 0x13c444a441589e2 0x107e1e4880e883b 0x896271822506cd 0x14f207bc1f301ed) (w 0x6743a5414f829e 0x19c434082450a42 0x2542db419d8a0e 0x13c40c1409586f6))) (q (q (w 0xdec3ce80ae86f7 0xb1437e40af89e2 0x81c065822e86f7 0x4640ce442b89f2) (w 0x10b61e487d8833b 0x6761c8819d07e1 0xa8a217c4f90f21 0xacc2314025804a)) (q (w 0x110e0e584a6887b 0x13cc2a684df0455 0x304062855488cb 0xe6c16683968183) (w 0x86c1118202859b 0x72c119420383fe 0x88e27b81610d86 0xc341cbc0cb058d))))) (q (q (q (q (w 0x1c2ef84370466 0x7fc19b84e504a2 0x80a1cdc4f70812 0x94c127839b0166) (w 0x102427b833709ca 0x2cc10f420383fe 0x63c0a084210356 0x80c0ff840902c2)) (q (w 0x10842358442849f 0x13940c782170a82 0x2741118233045e 0xc3410181ff0132) (w 0x102412784370bbe 0x6ac10f409989ee 0x88a04ec1410842 0x26404e818f072e))) (q (q (w 0x93c2ef8437061a 0x102427b80070406 0xee416a409983fe 0x94427283350e02) (w 0x10cc16380490466 0x5b42cf818f03fe 0x5b624884f70812 0x6ae0b281430011)) (q (w 0x6ac101c7090011 0x5b421c81ab82ca 0x5b627b84090132 0x50e00481430405) (w 0x26420481ab086d 0xcfc21141ab89ee 0xa542728141013a 0x88c11987410a82)))) (q (q (q (w 0x50c0b285df0092 0x13dc04c81ff0812 0x2760d5816d0356 0x26620480990285) (w 0x50e27b82c50ef9 0x266204809d0132 0x8d439f80cf045d 0x15aa04ec1ff09ee)) (q (w 0x8d404e86970eda 0x26604c843103fe 0x5c1bf82f305a9 0xec40734017887a) (w 0xdc41c082b1069a 0x2406587e7071e 0xccc34c84e5002e 0x13dc04c82c50582))) (q (q (w 0x27a00bc1ff0812 0x1bdc13686f30b5a 0x7fc27b82350fc2 0x1f0204cc0b3002e) (w 0x27643586f30282 0x13dc0b2843b0396 0x7fc14880170812 0xe0a00bc4f702ca)) (q (w 0x26400b80090176 0x2660668576802f 0x55a04fc8a70a89 0x6ec3a540e789e2) (w 0xa5c0bb41578ce2 0x5de13b873c82db 0xd5a0d4c5170351 0xa5c04e41ab8672)))))))) (q (q (q (q (q (q (q (w 0xae05b802a813b 0x21a0e5c0a70f85 0xb2416540878476 0x2140e080788407) (w 0x8ec0be4079811a 0x145c280408583e2 0x85e14a88028383 0x136c36c81bd086d)) (q (w 0x11c417b41bd89de 0x32c14f422380d2 0x8aa003c4f9000e 0x1e42117c23510d6) (w 0x13f2119c4f107b6 0x8f436b424f8162 0xb54289875084a3 0x198c1b683ad060e))) (q (q (w 0x1062129c649002a 0xc84175839f01e2 0x94c1fb809b05aa 0x54331836d05ce) (w 0xdb41d688230c92 0x26e32480150cc6 0xa0404d82ed1051 0xb54090830681e3)) (q (w 0x26c1d6814d01e2 0x219204dc09b06d2 0xbec3a540f18602 0x14740be414d85fa) (w 0x112c120813d0402 0xca43f881f48403 0xa6415482a50342 0x7d60ff86b88343)))) (q (q (q (w 0x5ba0d1c27f0345 0x1ec41d0416f82b6 0x117c425884c84a7 0xa4614c82a684db) (w 0xd6214fc2d9096d 0xf4441342a5818e 0x1b642b042c9818e 0x3436342cb831e)) (q (w 0xfbc16e852085cf 0x32417342dd871a 0xf0c0898365018e 0x9bc0f181a085cf) (w 0x149428e88048343 0xa643e985050a32 0x12d40cb82e084df 0x1a3c3d741978962))) (q (q (w 0xbb6379862285d7 0x1ba2179c8070ea1 0x5432042fb85be 0x6ac1a182d485fb) (w 0xc061bd80088357 0x18f2183c7490e59 0x190a194c6230ed2 0x98414c83378b16)) (q (w 0x16842ff82890c82 0x9443aa844d0aea 0xca4104823d09da 0x4bc1d342518c7a) (w 0x170431b42618c26 0x31c372425184a2 0x17fa194c11f0bde 0xebc31c832904c2))))) (q (q (q (q (w 0xdb427586370c6a 0x94438d844d0c26 0x4c31a4329847a 0x190411e83af09d6) (w 0x1902194c44d0652 0x11342ff801304d2 0x18dc1e08171075e 0x9a634a810b06da)) (q (w 0xc06780b30b2d 0x204c0ff878504ce 0x9a41a886430ffe 0xca4311824304a2) (w 0x90c2758634819f 0x33e1948623019e 0x7f41a742438c7a 0x95a0fec3850a3e))) (q (q (w 0x9460c782990db2 0x1c3413283910d81 0xd417385b284af 0xd941f9883105f2) (w 0x3406c83c30d3e 0x8d4311400d8226 0xb9e11a81f484d3 0x226217cc3a9049d)) (q (w 0x994426424d849a 0xd2c238846c8653 0xb44149886b052e 0x6c60d886228527) (w 0x184c14bc73501b1 0xcfe13686928673 0x1a04338838b051a 0x6bc32183d10bc6)))) (q (q (q (w 0x3fc12c86f309e6 0x7fc0bb886b09ae 0x18e420281e90c46 0x31c19c81f106c6) (w 0x42c09081230bfe 0xc9c16b80050c82 0x2b442a43438c76 0x17bc36381f30522)) (q (w 0x20bc07280c906b2 0x1adc06386130212 0xff431183b707ca 0x18d431d83430ed2) (w 0xc9c16982d705a2 0x1c4c2e14291874a 0x2114228856709ba 0x64c3098639097e))) (q (q (w 0xa6435b804b091e 0x1da41fe862307ca 0xe9419382d305a2 0x5bc0ad88a08097) (w 0x7c422281e102df 0x48c06383390476 0x18d4148804b0216 0xa46148863c8097)) (q (w 0x14640b08471031d 0x64c422809f097e 0xf940018299091e 0x13dc19382d305a2) (w 0x12c1d2832707fa 0x78204fc2910c7a 0x31c0f0c3390476 0x27c08581230006)))))) (q (q (q (q (q (w 0x18d431e804b0522 0x48c08581e08007 0x135a025c635018e 0x7fc0bb86f310d6) (w 0x27e0b681e90c46 0xa341c9838b067d 0x101433886810bc6 0x190c1e882010c72)) (q (w 0x1bcc2798227035e 0x21ac15180ff04b2 0x8ec31d81ff02ee 0x1ac431140ff83e2) (w 0x190419c809f01fe 0x5ba04fc0c7000a 0x12c11d81f1088a 0x17fc063809f0672))) (q (q (w 0x18d408581210246 0x2140d2886a8097 0x11141d5815b0552 0x190a042c23b03e2) (w 0x27e14582990ec6 0xd640e280f10261 0x1f34416815701ca 0x109c32180c707a2)) (q (w 0x1da431180850c26 0x12c00286410c6a 0x1bec16a40858c7a 0x1cec0b940ff8352) (w 0x4240e287db0afe 0x17fc21486790c26 0x324072805906b2 0x7a43e6882d02ae)))) (q (q (q (w 0x1432080c707a2 0x3fc32180850c76 0x18d40028641013e 0xc02587690c46) (w 0x9c00440038c7a 0xfac16a83d506c2 0xccc1b484f90356 0x73c052807a8097)) (q (w 0x12fc06981d50b3a 0x184c39a876708a2 0x166283863b0bde 0x12fc31184510651) (w 0x190c02c81f10dd6 0x80c18683850016 0x6341fc80bf0012 0xf643b583e906c2))) (q (q (w 0x19040d5804b0642 0xccc1b484f9000a 0x4842ff81230216 0x1dec194404b873a) (w 0x15b414486230952 0x8ec16882930546 0x56c02f405983e2 0x7c402c8043088a)) (q (w 0x1c2021c4f90476 0x98431187cb0fca 0x190c02186710516 0xfe431c83b707b6) (w 0xb4c19383a5037e 0x48c2ff804b05a2 0xda4199839d0242 0x14320863d0006))))) (q (q (q (q (w 0x10e101835c8007 0x188a025c8410bdd 0x924298405982e2 0x1bc320846f04fe) (w 0xa6432181130792 0x10b431b405f90d6 0x4bc3df87e280df 0x1d8411a86390c46)) (q (w 0x144431d824d0c26 0x13cc3fe879d020a 0x18dc02f806f0c86 0x14c4457863880df) (w 0x17fa03dc6130d1e 0x964140878f1146 0x1a3203dc61300f6 0x1ec11d81f1004a))) (q (q (w 0x35406d80bf0062 0xbaa012c05f0226 0xc611a807704f6 0x119c2b380231035) (w 0xa0417985150a26 0x2ac2ff87510dbe 0xc431180250146 0x8e31b806f070a)) (q (w 0x22a2012c23b0d35 0x36406085b9078e 0x47c2f787350063 0x17fc1c3838d0216) (w 0xdba037c6130722 0x19d403bc34f08c6 0xa9c07c81f303da 0xe1405180ad00de)))) (q (q (q (w 0x8c32083910bfe 0x1be31b805f004a 0x17ba025c04b0c25 0x184c03780f70ff2) (w 0xe442ff805f004a 0x9631b80230c82 0x5b2037c73501b5 0x1ce403786130dce)) (q (w 0x8c32083910bfe 0x1be31b85ef023a 0x1f9400f802902f5 0x1fb41a4834d06de) (w 0x79411d808702da 0x184c2e686388053 0xe3408e803080f7 0x1cd405685ef070e))) (q (q (w 0x1bc05180290c26 0x9439c838500be 0x8c32083910bfe 0x1d41f140298c6e) (w 0xcd4004870102be 0xc61598349049e 0x1be19284990615 0x1ce0af80730399)) (q (w 0x41a03ac2070141 0x714283884d090e 0x125c0fb863b0c86 0x57c03987a10926) (w 0x1bc38080750012 0xc41b7833d0fca 0x1ec20582b30562 0xe341c2805f055a))))))) (q (q (q (q (q (q (w 0x79413e8259070e 0x77c30980250e72 0xe442ff8029023e 0x90c31e80230c82) (w 0xe1403b80030c6e 0x1b22018c2430006 0x7e40968129005a 0x83c109800903f6)) (q (w 0xc405180b1016e 0xa408f81df0c26 0x9412c8739035e 0x8c32083910bfe) (w 0xc31b82430c7a 0x21340cd8212804b 0xedc440402984c6 0x62421683f10c86))) (q (q (w 0x25c1f8402d8226 0xfd42af83150632 0x1cd405380d9018a 0x17c07b85ef0096) (w 0xb439c81130c26 0x9400186370c7a 0x12c39c80f68063 0xc4056805f005a)) (q (w 0x9400186370c7a 0x9bc0858702805b 0x190a018c23b0d6e 0x17fc0168031085a) (w 0x8c320802504ae 0x9600186370c7a 0x4641c881b3066d 0x9431181710bfe)))) (q (q (q (w 0x18f431b80230c82 0xa3c34940238006 0x20c408d4025851a 0xc600a8648805b) (w 0x7f2025c5c10cad 0x4bc3d285c30146 0x13a41f6405f8f3e 0x1ce09081a080df)) (q (w 0xc2202fc45300bd 0x1e1413385bd04e6 0x1f9418040758472 0x5d203dc02700ef) (w 0x594359408580a2 0x68a03bc0770012 0x431140878532 0x1bd43fa86f28003))) (q (q (w 0x10fc31c409783fe 0x28608f81e2813f 0x1c8c13285ef0bfe 0x18d415f86410f3e) (w 0x8f431e809f025e 0x111c3098209061e 0xf043a785ba813f 0x165c05986430012)) (q (w 0x4c0ff80970c82 0x188c03a86230c6a 0x10fc11e830f013e 0xed40378637088e) (w 0x190403586348027 0x1be24d86f080d7 0x1d6395887b0e51 0x25e24d83e10d89))))) (q (q (q (q (w 0x181408c83911015 0x2c62f485f6813f 0x1fea05bc0b90c45 0x222429140b99162) (w 0x12ac06740d384c6 0x3fe13c8622819f 0x1cb2082c701068d 0x31c00641078a0a)) (q (w 0x1184311400d8192 0x4c606087e8825b 0x188a006c3c30019 0x1164293403b8076) (w 0x4de09b862282b7 0x188a0afc2190c45 0x86c311416d843a 0x5c611c862282df))) (q (q (w 0x188a0b9c2770c45 0x8843114177843e 0x2d605a86228337 0x188a059c0b30c45) (w 0x2ec31141a1842a 0x68e12086228177 0x188a09dc13b0c45 0x4f431141a583fe)) (q (w 0x5060a08622827b 0x188a0a2c2090289 0x1bb431141ab8506 0x6fe3d586228367) (w 0x188a0e2c2310c45 0x1fac311407180e2 0x1860308622839b 0x188a0dac1b50c45)))) (q (q (q (w 0xbc431141cf8f82 0x7660ec862283ab 0x188a0efc6870c45 0x169c31141e18da6) (w 0x7ce434862283c7 0x188a0fec87d0c45 0x82416141ff868a 0x80e34b86228403)) (q (w 0x188a10ac2670c45 0x2743114017802e 0x58e0b18622813b 0x188a10cc22f0c45) (w 0x82403541f583ea 0x826173862280d7 0x9203ac0750c45 0x652012c3d3079a))) (q (q (w 0x12cc1b98245048e 0x1d2c3c9884d06be 0xe620cac50705b6 0x1b4210dc3cd07a6) (w 0xccc082421d84b2 0xe340ad410586d2 0x145c1ef854282b7 0x20c42dc421f89e2)) (q (w 0x34605680d10aaa 0x12020f2c1e50545 0x4542f9422183a6 0x12ac01141158222) (w 0x1c63f28070844f 0xd4a117c3c10125 0xefc23f82b90e4e 0x8d61c688008463)))))) (q (q (q (q (q (w 0x36211cc3c31061 0xf243e642418182 0x91e1d8854e8487 0xecc140811f00c5) (w 0x92609885b880c7 0x1c20f9c1f30c25 0x4f4309424d813a 0x2c637c80b0827b)) (q (w 0xbda127c1010bfd 0x7f40f1426188a2 0x7f6390852a83c7 0xf840d684db0dc1) (w 0x914048426585aa 0x6de0db8000848b 0xf6c19983690085 0x13e43cd404389e2))) (q (q (w 0x68e0d1861284cf 0x25a112c4d90449 0xa6c0f2409789de 0x9be14d855883cb) (w 0x862139c5110839 0xcec0034219834a 0x67612b819c800f 0x8e203bc7e500ed)) (q (w 0x102c0db42398226 0xce2028032836f 0x184a0f3c1e70c25 0x4dc30941398272) (w 0x7be0f78612826f 0x184a0f8c1f10c25 0x110430942778896 0x9ee222861284f3)))) (q (q (q (w 0x184a11fc23f0c25 0x174309423b8476 0x16e02d861280bb 0x184a09dc13b0c25) (w 0x4fc309415582aa 0x5e60bc8612827f 0x184a0acc1590c25 0x5ec309417d82fa)) (q (w 0x5fe0bf861282f7 0x51a0b3c16902cd 0x5a40a2414782d2 0x5a60b4844e828b) (w 0x1ee20e2c09d0389 0x1bbc21c427f870e 0x5fe0f8817e8507 0x8a2141c4f70505))) (q (q (w 0x104a144c6ef0476 0x84410984cd0a3e 0x35c00782108517 0x10ac004400f815a) (w 0x5fa00ec01d02f2 0x28430641798476 0x4442fc417f8476 0x68c151417f82fe)) (q (w 0x1bbc11d875c8523 0x8ae11d822a8527 0x8ec16380490b45 0x222024c28310d6) (w 0x512020c08d0082 0x109417b81a70042 0x63c07080088043 0x194044c16102ca))))) (q (q (q (q (w 0x17bc07c80f50566 0x444051834d0876 0x48408180d70812 0xe401a863909ee) (w 0xe1431d86370bfe 0x14842aa87b304b2 0x3c11a82fb109a 0x132c349845b056e)) (q (w 0x32407280df0656 0x7a441d882f054a 0x120c23d8765018e 0x61c2b9857f0e96) (w 0x1f34283825502ae 0x5f201ac2fd07a2 0xb6c10d4039827e 0x141c23e867b0eca))) (q (q (w 0x5640668228811b 0x37e093821c8193 0x802038c29900e1 0xacc38f40e1804e) (w 0xd242be816e828b 0x8a40aa818e82af 0x58633e8295040a 0x1b3209ec13d03c1)) (q (w 0x1b60e9806d0372 0x5720c3c4f3042d 0x59a0aec6ef04f2 0x7b40c383d7008e) (w 0xa8c0f281f10696 0x1c0423140478532 0xbb40aa821882cf 0x8ec023418782e6)))) (q (q (q (w 0xa6411d80c8808f 0xf7c42e867e8193 0x6e620a82731162 0x584458835b03f9) (w 0x144433987d1010e 0x58611d81b90666 0xba204bc0970171 0x2e627883db0466)) (q (w 0x123c2ea84bb0379 0x1d60918074837b 0x6342a4830d0171 0x2e61ed833306d2) (w 0x7d2091c1370365 0x6360d18159019a 0x48e0d181ab0245 0x1ca0d5c37506ed))) (q (q (w 0x45c06c40738476 0x6ce1898568822f 0x1c120e9c7990aa9 0xaf40a841e18eee) (w 0x74a0a8c4050066 0x4740d985b90182 0x43e08c810e83a7 0x136c0de81ad04e9)) (q (w 0x6b60e083db0dc2 0x1fb427080870595 0x8ec37782930b7a 0x87c13240878532) (w 0x137c39941bd891e 0x12f40de41c18526 0x6f60f8848f04f6 0x62414e81c71071)))))))))) (q (q (q (q (w 0x1e8c0228224838f 0x137c0e382290d42 0x2d43c08176808b 0x157c12985b8816b) (w 0x35402880a70aaa 0x9fc0d9812b01b2 0x7961c687a6838f 0x6cc13f808f038d)) (q (w 0x23e08981e50256 0x71e43785c70a41 0x16e02d805d0011 0x6940c3812d00e1) (w 0x13c4022822c80bb 0x18e409f802a808b 0x74c02685f10bde 0x6cc06c81e50b52))) (q (q (w 0x44c2ff80a704fe 0x18ec32082571172 0x2fc3e8863d0c6e 0x8ec02287e50016) (w 0x2e06480430532 0xae0d184f100b9 0x1aec306400b8016 0xb141038008808b)) (q (w 0x13c43f2836710ea 0x1340bd405d8dde 0xe8c08a80d8827f 0x16c00d801f08c6) (w 0x79c09c817b009a 0x126c24e80bf0596 0x10ac232822909c2 0xa6411d829300ba)))) (q (q (w 0x70400586ef0666 0x2fc022400b8016 0x32402382a104fa 0x2bc27882990306) (w 0x9f4151401b8016 0x7c40c182990476 0x13c400d82570bfe 0x2c0de86370016)) (q (w 0x6b200dc00b0362 0xa6405c401f84f6 0x2c00d801f09e2 0x23c3e886408017) (w 0x6e31b863d0016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026874047126208553),(1,1843312),(2,2072801),(3,1035949974515990675),(5,140202632470568),(6,8389402711),(7,29140413759493),(8,454917441991213061),(9,2040039),(10,16979533911),(11,15504023604),(12,69826572509271),(13,9408920464662642483253),(14,7932847639952155000872),(16,4787215711312213236697871264686121),(17,112),(18,572009384579162156),(19,120960776290437),(20,572025875709927444),(21,140202161373224),(22,307038449662306733038468595740),(24,1139537163924217958),(25,56631627087879),(26,572023680713547829),(28,70126146975193350708174888),(29,123709487816756),(30,1040435979876712583),(31,1468220762757849127),(32,7674638256168252833927),(33,1148544363917926534),(36,70126220951341723301543976),(37,138555176222816),(44,1286196),(47,7969556451925133008937),(48,990910128676118580),(49,139098758193285),(53,127007955320885),(54,4612194980714175127593),(55,1148544913673674942),(56,140202162028596),(57,9408947495056700579880),(58,1148541612386820148),(59,8523368657783174086788),(60,62871743399174749788635270),(61,8523386672733520281746),(66,26391030824967),(67,140204712976424),(68,8523170473009478852740),(69,1139547610292166804),(70,572025879736934496),(71,563012082338275369),(72,69826370846779),(73,6788973838407111000151),(74,3505268729207736336405),(75,140204712976599),(76,1040449723772059783),(77,1139537164662710374),(78,15369494580),(79,68914527674210739202826327),(80,12349317265),(87,1148557009375445207),(88,131951059804241),(89,10000425012),(90,66497856856305024539598900),(91,10537312308),(93,10000310324),(94,69827176570927),(96,26642407428),(97,3320805789321354469380),(103,2040049),(104,1967626491485306554722645574828038),(105,563017027187785773),(111,851271047671849061),(112,66498890018086140924567605),(113,67103352950438941372235908),(114,51682885394454),(115,140202833797270),(116,544759510679549845812714553484),(118,62128917299217),(120,69827377619015),(123,1085471976418680977),(126,6375858196),(127,12684861492),(128,69825498677277),(130,8449622216636043550926),(131,1130473333042503774),(132,2751643665),(135,62128917159965),(139,15944395137032),(141,4575211414528572620828),(145,139099831173160),(146,22542136090629),(149,29139809861637),(150,846777896961876020),(152,218256615120900),(155,95118829191208),(157,90718635196456),(158,1031425479670136872),(159,6789194543930003488777),(160,125905692565556),(161,1044962122311327879),(162,1031443076353261701),(163,1026915284114505769),(164,5838708744),(166,69827377635407),(167,110621398517234025747955790),(168,807225765462293804509336764448),(169,10847144908894574551076),(170,11745419304),(171,534853572366017588019130744884),(172,11208286248),(173,563012082338471996),(174,127008962560040),(175,846777896962129972),(176,1148557009308278824),(177,1031425481684066356),(179,8449599697538193670292),(180,1080992019110461481),(181,4169459615997910360105),(182,828760198978109492),(183,846777896961998900),(184,16711622708),(185,12684992564),(187,846774597487591476),(188,1085495064686297128),(190,8560118009300832780328),(191,1134975278502912028),(193,1148553161084747948),(195,135252614217768),(198,118206560108584),(201,140203907670193),(202,572025879736991852),(203,34156213048129349400985616),(204,4575076290594685100060),(205,846777896022474804),(206,572025878663118877),(207,572019281593229374),(208,103916265185332),(209,12415565864),(210,1466420),(212,17114603739),(213,53882311630898),(217,62128917176352),(218,103365905604660),(219,3800484196078617919529),(220,140204712960215),(222,1148550411634532392),(223,76473671863186975331123252),(225,1144046262788145329),(226,135255299375156),(227,2535603291982183769008724597334044),(228,37480722248663321169739820),(229,3557064723),(230,16979755060),(231,12617809972),(232,123709689569425),(234,68916889231285581740482612),(236,125358822285364),(238,1139543212245352635),(239,140204712886324),(240,631425893670513640126111219890),(241,140203168890932),(242,563012082338471968),(243,11879686184),(244,5838905373),(245,508967237811183693),(247,11879456808),(248,16174686248),(249,125906698272808),(255,584376917884796147473044504628),(257,103366442246196),(260,118208641286196),(266,17113866292),(268,135251474300980),(272,508963388110790697),(273,72845898136035275568423069),(275,241),(277,1107989973884518440),(279,6788973838407111024727),(280,508963389251969103),(281,9408852906269715611783),(283,14647210247115820941390),(284,6510272589),(285,1515560),(287,16711622696),(288,218255205662724),(289,8523620411),(290,69826370838587),(291,7564011834922329342097),(292,3320765255823653052420),(294,125908510867508),(295,85770430586972),(296,9408686252190030200986),(298,563017031214342189),(299,68725986730013),(304,8117504253867792105581),(307,968371787560828991),(308,1515572),(310,572025878931587117),(311,1148555360443703471),(312,15053052124237509427229),(315,132506789388328),(316,128108608659496),(317,132506789404712),(319,68725987041312),(321,1044962122311188520),(322,69826371108911),(323,69825498578976),(324,127006344921128),(325,4612140933120600080404),(328,855787295104991272),(331,79167588925462),(335,508966136688713776),(338,6308945990),(343,224853684822022),(356,8523636823),(358,1567320846489067548),(359,224306412503116),(365,563017031214809165),(366,563017030140936269),(368,2140043014223769698320),(369,1148550411634589886),(374,12685000756),(378,4612194980714175078420),(380,123709554925715),(383,1824027674583752780),(385,68726725288027),(386,463924644199129120),(387,572019281996005446),(397,68725651185693),(398,3542180230654153293840),(399,4132476041012858945552),(401,572025879736918045),(404,572025879400980509),(408,98834371735454046510235724),(416,626472924403049034315885912248),(431,572024230469533775),(458,2576175541549990383711921367515199),(462,132506252402848),(478,486444291670548557),(500,8523409190731657134287),(501,15101305038),(509,572025879736934487),(511,127008090284167),(512,139104396026033),(513,9076870067983295496291),(515,224307217989731),(523,563012082606833700),(524,1139547610292166844),(525,16980090932),(527,8523620432),(533,118209849376915),(534,8523620444),(535,999917878962176135),(538,127005942448278),(555,34156176249234388490338350),(558,68726255394893),(561,120960709066900),(579,572024229798355023),(580,38387490413869084560539692),(582,4685981960860659916841),(598,218258158952452),(599,9999482888),(645,68726724984891),(660,47832312840221),(676,140203706269886),(682,218254266122244),(686,222652312633348),(690,140204713058509),(699,1040432680938946695),(701,216057927548972),(703,217707194990636),(705,222105241501740),(706,224854020571180),(707,8892375604549595537584),(710,62128917282833),(714,105011884302423),(716,4575067281746162974748),(725,1121531563320582328),(728,3252551),(730,222657145061452),(732,217709342736460),(736,2040033),(743,18135842856281024290144260),(747,17114833053),(749,69822255232244519749271639),(824,69827377741886),(829,572025879736934462),(831,140204713017564),(834,33854018585810625662386222),(840,139104060145843),(841,3320765255823988736044),(847,563003285842878496),(850,454892702778163205),(858,6789077428895793078366),(861,53329870954518),(878,16712122600),(881,131956697178221),(882,53329065590801),(887,15503515688),(892,79172421296209),(895,69825297104947),(896,125908712800453),(899,29139205685253),(903,1031445275443699845),(907,563017031214735452),(909,2040024),(918,572024230469492830),(922,9664012297),(924,12685000861),(927,1107994922089595015),(928,1144046262788087982),(929,17114833134),(930,572019281996062758),(933,69827377872990),(937,139104932864184),(943,140204712960191),(944,1139548160853319868),(945,69827377684542),(946,572025879736934494),(947,69827377856604),(963,1013431976714698909),(967,16980091054),(971,68725987065885),(972,17593662578695),(975,4612194980714644938793),(978,563009333827960868),(982,1148557009710866622),(984,1837530776884428881),(989,572010485097168925),(996,572025879736918076),(1001,17114808542),(1010,14429642884),(1012,3557007382),(1018,127005942497455),(1027,138003474841748),(1031,6510329936),(1032,139103322169492),(1042,139652338819167),(1047,745559),(1048,53332622811168),(1051,5838708756),(1053,8523538514),(1058,1148555359906750654),(1062,69827377856572),(1063,162179173105668),(1064,15053052130285025181744),(1067,563003286044237904),(1071,572019281996005414),(1077,1564844),(1081,69825297096763),(1083,34154294447124747430969348),(1090,4612109407376003186714),(1096,628947897750361596845895303334),(1099,62129655373872),(1110,418872699906048006),(1112,16980353230),(1125,508967236468842544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742109,get4 s2742109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7e00d80af0c81 0x3dc0748735095d 0x17fc13e83b100d2 0xb5400382570226) (w 0xb8c2a48517092a 0x60c14c87d30316 0x6c00584f1003e 0x58c03840078c6e)) (q (w 0x2c1a8800104d2 0x1e31b8007034a 0x10c03783eb004d 0x39c06580090532) (w 0x1c1b483330466 0x29c06280d0800f 0x2e08980db01b2 0xf7c16a85650c81))) (q (q (w 0x1e200dc00707c2 0x47c033804d0082 0x95c13f85ff0016 0x6cc0f781610c82) (w 0xf7c16a863d0162 0xedc1f9831107c2 0x9dc2c3401f800e 0x15e42d881508083)) (q (w 0x101418285b50b72 0x18ec13f80410c72 0x15940f881bd0c82 0xd441f98311003e) (w 0xf7c16a82d7076e 0x5aa00fc00707c2 0x19fc23d863908a2 0x25c3a1863b0372)))) (q (q (q (w 0x7c31e808f0c82 0x1c1db83f1070a 0x3bc13782508083 0xbdc26d84e101e6) (w 0x11a40b382230042 0xf7c16a84f10e02 0x22b2010c00707c2 0x2112019c1b70066)) (q (w 0x12fc17788070532 0x28c31d848f0326 0x4bc14581cb0066 0x95c2ff80210c72) (w 0xe1418880410036 0xedc1a883f107e6 0x1c1f083df05aa 0x44c015801b803e))) (q (q (w 0x1594189863c803f 0xe2406086410b72 0x17fc06a8797024a 0xe140b380610146) (w 0xb5c1db83f107e6 0x7c000870105aa 0xf7c089801b06a2 0xf6c31b800707c2)) (q (w 0x9142cc4007800e 0x7dc13386fe8037 0x12241428692803f 0x83c0cc82108043) (w 0xce04d86528057 0x282020c0e10691 0xf6408240438476 0x70c01c404587aa))))) (q (q (q (q (w 0x10ac21b82c10012 0x102437782830286 0xe7201cc27909f2 0x98c2bf40478242) (w 0xdac31f404d84ba 0x16c38d863e80b7 0x62424f804880b7 0x13dc3778891086e)) (q (w 0x1d2a024c40904f2 0x10da02ec483079e 0x18620486ef04f2 0xb82034c11d0f31) (w 0x12c425b848500fa 0x2212037c133081e 0x19b2038c3cb01ba 0x24c31e4079800a))) (q (q (w 0x16c294863480fb 0x25e31b85ff0232 0x25e04b85c10c7d 0x14ba04dc0130c75) (w 0xf0414083b3020e 0x190c31a86370c82 0x175c32040af8136 0x16c31f8097015e)) (q (w 0xb41f840af8c7a 0x18fc2e080ae805b 0x16e02d8634815f 0x6404dc09b0c7d) (w 0xa6c39c401980b6 0x203c1e1805a8173 0xaac05c82a88193 0x190c08f81ef047e)))) (q (q (q (w 0x25c31f80c90162 0x6631e86370032 0x8c4095815b0185 0x2c408e86e510ae) (w 0xf0c11e80a10bde 0x1a4c05882208173 0x1a7c11882390142 0x9741318113047a)) (q (w 0x25c31f809b0172 0x18dc00c805b015e 0x6631f85c10c7a 0x16e3d2820b0a4d) (w 0x6631f80cf0031 0x16ac26a83410a05 0x120c1e28538812f 0x18627b80608137))) (q (q (w 0x36a050c6070c0a 0x2be1088127027e 0xe6024823b0071 0x1932018c0310cc9) (w 0x166c1354049800a 0x204402440b18b6a 0x1ce27980728173 0xda419983a900f5)) (q (w 0x138404c407b8856 0x5e40be801d0286 0x1bbc13d81f10476 0x30e0028664803b) (w 0x32633380070c91 0x32e33780070c99 0x1a12061c0c30ca5 0x19c41c3814d0376)))))) (q (q (q (q (q (w 0x10b420f82dd0e96 0x1962067c5070792 0x282068c645000e 0x17bc08987bb0086) (w 0x12dc25987b108f6 0x72417f80ed03b6 0x15ec2c485850b06 0x10c18b841e8087)) (q (w 0x232c0cb40438486 0x376002865e8143 0x1c1c12040e18ca2 0x12cc0ed808100fe) (w 0x16242bf81c90962 0xcc303407f8af6 0x38401c80338cca 0x20602185330956))) (q (q (w 0x18607080610185 0x30402981db0141 0x1fc08687e901b6 0x204055806108f6) (w 0x10c2bd857f0b12 0x1fe05c863680a7 0x18423d828d0121 0xa12021c04300a6)) (q (w 0x10c029c4850792 0x1d040ae80e08103 0x6bc04080610946 0x10e29984ab0086) (w 0x83a030c45710a1 0x9c2040c1f904b6 0x2042c2858305fe 0x2460558119021e)))) (q (q (q (w 0x44c050c0c501a9 0x166410981350b9e 0x10c12180b98122 0xb9401b80828187) (w 0x4742c6804f00d2 0x1a4c3d8806103b6 0xde2bd85890b0a 0x3641bc802f0205)) (q (w 0xeec089842d018a 0xbe2c1855d006e 0x30c05680a70486 0x2e201bc0430906) (w 0x12ca030c20f03f2 0x13442c681db081a 0xbfc04a811b0b1e 0x143c10685390776))) (q (q (w 0x2b40f5802f03f2 0x24400d8061014e 0x3b41258196805f 0xf14189819f0136) (w 0xbe0218037005e 0x4c400884cd0d49 0x2ac040857f021a 0x7e42cc82128023)) (q (w 0x35a01bc6a5026a 0x30416c80d500de 0x15fc34984570822 0x84c26686ff079a) (w 0xdc2418599041e 0x10d40f380ae80c3 0x35405f823b0dde 0x1be002863680d3))))) (q (q (q (q (w 0x1840fc806902fe 0xa7c20840618022 0xdf2034c69308ae 0x4440ed8069059a) (w 0x172c2c480a101f6 0x16142bd857f0aaa 0x133426781f903f6 0x18429b85350056)) (q (w 0xae2418011006e 0x191201bc07f0c81 0x28c01b40618092 0x44019802b006f) (w 0x14e2015c02f0086 0x83c264853b01fa 0xac01b80110036 0x12c2008c043005e))) (q (q (w 0x2c200dc455077a 0x83c35283d30492 0x14fc00d80370086 0xa3c26484c50a1a) (w 0x6142428053017a 0x190a008c0430022 0x4406580c9010e 0x1ac01840118046)) (q (w 0x6400883510037 0x1be403185fe8023 0x2fc3f2841f0d76 0x21ac01186370512) (w 0x6440038643000a 0x8aa008c0110c76 0x44320402b90d6 0x242008c0190036)))) (q (q (q (w 0x2f42bf402f80a6 0x35401680c10a1a 0x90c1e481b30256 0x18dc011802f0226) (w 0x101c0d5402f800a 0xad42c2801f0816 0x1f9405e80650112 0x143407c80f5048e)) (q (w 0x1be4016811f00c6 0x10b420f83c90366 0xecc23181130486 0x28c05585ff0502) (w 0x18dc31d8011005e 0x190a00fc023000a 0x7e00f802d800e 0x54c0428055109d))) (q (q (w 0x4a40c081d702ea 0x4409481cb0046 0x6400d8641003e 0x20c4198803e8023) (w 0xf240d9830710be 0x1c32180230226 0x6400a80110c6a 0x4600a8060800f)) (q (w 0x1e320800700dd 0x9540f2827f0d25 0x44c12181b3017a 0x6e0038507019e) (w 0x6c00fc02d0c69 0x6c00680068037 0xa402782ae8037 0x8400582cf063e))))))) (q (q (q (q (q (q (w 0x90c13f838d0eca 0x44c21683c9083e 0x1c00d8507090e 0x394007401b803e) (w 0x1c006801a801f 0x18d400e863a8037 0x8602385fe803b 0xa632180730bfd)) (q (w 0x17fa017c0030c6d 0x8ec371832900f6 0x18d431d86ef0072 0x1c31b84ab0a66) (w 0x8431a40338036 0xcc00e863c8043 0x954012872c803b 0x141c23e867b05b6))) (q (q (w 0x1c00e802f004b 0x53a00ec01f0036 0x17842ae82bb006a 0x34c2c2858301e2) (w 0xa3414782a5001e 0x1d8c1e884cf065e 0x6406385071076 0x12ac0f48028801f)) (q (w 0x74017800f0c6e 0x38a007c01b000e 0xfa401380450082 0x18e431d838507fe) (w 0xc02f80250636 0x18d4199836901d6 0x2200dc007001e 0x1c3c02282f9085e)))) (q (q (q (w 0xea431e805f0c72 0xccc00d85ff0042 0x1c007863506d2 0xc7c02b800a8037) (w 0x23c1c68387029a 0x18dc21683c9083e 0x3c003801b0017 0xf9c01a802e8037)) (q (w 0x1c00580190036 0x6600f800b801e 0x16c05682df0959 0x114c17a8417009a) (w 0x6e3cf812f00da 0xb5c0338261038d 0xd5416a8701098e 0x1e1c1db83dd054a))) (q (q (w 0x17bc1d481a903a2 0x7a441781090bfe 0x190c00d8639018e 0x3c00383e70006) (w 0x18da005c0190016 0x1c00c800b001a 0x13e40c381f2800f 0x9a40b187e48017)) (q (w 0x3e27c81a5038a 0x932005c0070015 0x1c32081cd0176 0x5040da818e8033) (w 0x1a4429884db03fe 0x100420d81dd0ec2 0x6e320800708ce 0x1ad200ec00700b1))))) (q (q (q (q (w 0x46406a80bf104a 0x16413480a30c02 0x192c00b8031039a 0x190400a80190036) (w 0x782010c0070a66 0x6942798269013a 0x6c010864f002e 0x1c00c8641002a)) (q (w 0x190400a801900c2 0x3e003800e8033 0x18fa00dc0bb0289 0x8f404b40198032) (w 0x68420c40218892 0x96003808b0ea6 0x1c1e0817100f9 0x9431b80130c76))) (q (q (w 0x6400786350042 0x1eb4458400f8c82 0x190c27381df0ebe 0x64320800f000e) (w 0xcb41c58070801f 0x6e003801a8033 0x8622c83930ecd 0x17fa012c00700e9)) (q (w 0x2dc0518635106e 0x1c0d1800b027a 0x1c00d824c8017 0x6c04686488037) (w 0x1c31e8017001e 0xe44127801e8037 0x6a013c5ff001e 0x18d400f863706d2)))) (q (q (q (w 0x6e00e8227004e 0xe52013c00d001d 0x8428387630032 0x9c2ff801980ba) (w 0x3c00e82270c7a 0x42c14b400f8036 0x9a40f18025018e 0x9c00786370c86)) (q (w 0x1c00d800b002e 0x3e003815e8017 0x5ba00bc00702d9 0x1c134401b800e) (w 0x9e00381728043 0x66a014c00702ed 0x1c05b402f800e 0xce00380b28063))) (q (q (w 0x69201ac0070175 0x1c20d4037800e 0xfe00382ec8073 0x73a020c007037d) (w 0x1c0ea4043800e 0x11e00381d8808b 0x4b2000c0070001 0x1c01d404d800e)) (q (w 0x13e00382028077 0x862029c0070429 0x1c1044055800e 0x16e00380fe80b3) (w 0x4da02ec0070275 0x1c148405f800e 0x196003812280c7 0x632033c00702ad)))))) (q (q (q (q (q (w 0x1c0c34069800e 0x1e00380b480d7 0x19b2036c05b0035 0x134004404b8096) (w 0xd4004404d809e 0x7c403140338066 0x17401740638072 0x1a4035804c805f)) (q (w 0x17611d803709f2 0x260048035005d 0x22017c03100d9 0x402e4009809e) (w 0x672027c6370016 0x16e202ec533104a 0xc4c18b8389046e 0x101423e82870202))) (q (q (w 0xf403186490c96 0xe4032800910d6 0x180408c805d0c9a 0x411d8647003a) (w 0x13c322800b006e 0x17604c804c809f 0x22031c1690db9 0x8ec0aa81590f1e)) (q (w 0x2c00e809e80d3 0x1a4c164826c80db 0x1f24181887305ba 0xd7c338874b0376) (w 0x1be22985070782 0x104034806500a9 0x2c11d86410072 0x176a032c0230956)))) (q (q (q (w 0xdc1e0857702ca 0x8bc33140698042 0xe400a804d00d2 0x13c01b80210c82) (w 0x24c33240158046 0x1a611e80130782 0x1a401c804100c5 0x19400a8013047a)) (q (w 0x2c01184ab009e 0x13c037806c8027 0x4e31b80130046 0x4a00ac03f0099) (w 0x4432040038006 0x12a008c35107ce 0x1e40094041800a 0x11627180448097))) (q (q (w 0x51a027c0110025 0x3e40038029034e 0x102003c00b0062 0xba008c3e70022) (w 0x2c02d83a9008a 0xbe2e080128053 0xa020c00b01b9 0x9c026405b8e8a)) (q (w 0x1640108055019a 0x13e401b805b0296 0x9e00980410092 0x19943fa80990029) (w 0xdc01380050042 0x181a002c0130092 0xc00983230076 0x196c01a8076802b))))) (q (q (q (q (w 0xccc1b4804700ce 0xdc28383e7011a 0x1400980030042 0x17400a40278016) (w 0x65423e8021006e 0x9c229884d04b2 0xa200ac0050006 0x1a013c1210476)) (q (w 0x18040908027008a 0x21341c282590646 0x191c22980130ece 0x2c0028003002a) (w 0x1812003c04f000b 0xc1f3801d0032 0x2c00380050026 0x181c27b802a8027))) (q (q (w 0x6c0ac805f0062 0x8ec01b804d001e 0x964191819508fa 0xc0098453109a) (w 0x100c209400f800e 0x13409381650e7e 0x181c010804309ee 0x65423d8037003a)) (q (w 0x964229848d0646 0x1c00780130f92 0x3e02580078006 0x12004c06b0011) (w 0xe001800f07f6 0xfc02685950079 0x3c01b80210fea 0x1c0018663000a)))) (q (q (q (w 0x163218003805e 0x1c5a003c01100c1 0x97c285400f8a12 0x3e1c5800e8023) (w 0x8ec27980530011 0x40684005800a 0x6002800b0006 0xe432180530099)) (q (w 0xc01b80210c82 0x12dc22e831c8013 0x45a009c453112e 0x181200ac00500ae) (w 0x5a00cc00b003a 0x5e019804d01be 0x8400e860f00a6 0x8c00c8003006e))) (q (q (w 0x14c01080168033 0x8c00686590ca2 0x2c00080370012 0xf9c00340018006) (w 0x26001801e800f 0x2a4052805110ed 0x20dc08481490026 0x114c00880c7001e)) (q (w 0x542fa4005800a 0x843308025018e 0x6400280030016 0xb400380090046) (w 0x1800107ce 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h36 h44 h52 h58 h59 h64 h79 h91 h96 h100 h106 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742109 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1268 121),(R Z2487 u128 128),Z3951⟩,⟨Z373,(R u96 Z1542 96),Z2813,Z373⟩,⟨(R (R u15 Z745 15) u143 143),(R u37 Z1969 37),(R (R Z3101 u122 122) u128 128),(R (R u15 Z745 15) u143 143)⟩,⟨(R u21 Z1044 21),(R u101 Z2322 101),Z3522,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1340 u122 122),(R Z2589 u122 122),Z4033⟩,⟨Z455,(R u96 Z1644 96),Z2852,Z455⟩,⟨(R u96 Z819 96),Z2045,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u96 Z819 96)⟩,⟨(R u85 Z1104 85),(R u106 Z2361 106),Z3610,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1431 96),Z2677,(R (R Z4112 u36 36) u100 100)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1808,(R Z2910 u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨Z927,(R u106 Z2154 106),Z3252,Z927⟩,⟨(R u85 Z1158 85),Z2388,Z3689,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1517,(R Z2776 u53 53),Z4147⟩,⟨Z650,(R u37 Z1911 37),(R u121 Z2943 121),Z650⟩,⟨(R u91 Z980 91),Z2219,Z3328,(R u91 Z980 91)⟩,⟨Z1215,Z2425,Z3825,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,(R u121 Z2516 121),Z3957⟩,⟨Z403,Z1551,Z2824,Z403⟩,⟨(R (R u15 Z749 15) u143 143),(R u101 Z1987 101),(R u57 Z3111 57),(R (R u15 Z749 15) u143 143)⟩,⟨(R u85 Z1060 85),Z2333,Z3546,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1388 91),Z2613,Z4042⟩,⟨(R u12 Z470 12),(R (R u96 Z1657 96) u128 128),(R Z2858 u117 117),(R u12 Z470 12)⟩,⟨Z894,Z2052,Z3204,Z894⟩,⟨(R u85 Z1109 85),(R u106 Z2368 106),Z3635,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1458 21),Z2684,Z4126⟩,⟨(R u12 Z521 12),(R (R Z1814 u97 97) u100 100),(R u57 Z2925 57),(R u12 Z521 12)⟩,⟨(R Z934 u81 81),(R (R u106 Z2166 106) u122 122),(R Z3261 u128 128),(R Z934 u81 81)⟩,⟨(R u85 Z1169 85),(R u15 Z2392 15),Z3746,(R u85 Z1169 85)⟩⟩,⟨⟨Z293,(R Z1521 u32 32),Z2791,Z4163⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1933 101),(R u121 Z3027 121),(R (R Z670 u69 69) u79 79)⟩,⟨Z989,(R u106 Z2250 106),Z3385,Z989⟩,⟨Z1221,Z2437,Z3896,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4017⟩,⟨(R u1 Z411 1),(R (R Z1575 u27 27) u32 32),Z2838,(R u1 Z411 1)⟩,⟨(R u15 (R u12 Z782 12) 15),Z2011,(R u121 Z3132 121),(R u15 (R u12 Z782 12) 15)⟩,⟨Z1076,Z2345,Z3553,Z1076⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1392 91),Z2630,Z4048⟩,⟨(R u106 Z492 106),(R u106 Z1755 106),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u106 Z492 106)⟩,⟨Z899,(R (R Z2086 u33 33) u42 42),(R (R Z3210 u122 122) u128 128),Z899⟩,⟨(R u21 Z1130 21),(R u106 Z2373 106),Z3645,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1488 85),Z2753,Z4133⟩,⟨(R u12 Z566 12),(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z566 12)⟩,⟨(R (R Z957 u17 17) u27 27),Z2170,Z3318,(R (R Z957 u17 17) u27 27)⟩,⟨Z1188,(R u15 Z2401 15),Z3810,Z1188⟩⟩,⟨⟨(R Z323 u5 5),(R u96 Z1530 96),Z2795,(R Z323 u5 5)⟩,⟨Z709,(R u101 Z1938 101),(R u121 Z3037 121),Z709⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2276,Z3417,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1226 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3908,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1336 u122 122),Z2579,Z4026⟩,⟨(R u65 Z434 65),(R u96 (R u91 Z1586 91) 96),Z2842,(R u65 Z434 65)⟩,⟨(R u12 Z790 12),Z2026,(R u121 Z3144 121),(R u12 Z790 12)⟩,⟨(R u21 Z1081 21),(R Z2354 u42 42),Z3602,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z101 1),(R u91 Z1424 91),Z2644,(R (R Z4106 u36 36) u100 100)⟩,⟨(R u106 Z504 106),Z1782,Z2897,(R u106 Z504 106)⟩,⟨Z921,(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z921⟩,⟨(R u21 Z1142 21),Z2383,Z3665,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z164 u36 36),Z1500,Z2767,Z4140⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1906 37),(R u121 Z2938 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323,(R u91 Z970 91)⟩,⟨Z1201,Z2413,Z3817,Z1201⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u96 Z1538 96),(R Z2804 u117 117),(R (R Z352 u69 69) u79 79)⟩,⟨Z723,(R u37 Z1959 37),(R u121 (R u91 Z3041 91) 121),Z723⟩,⟨Z1029,(R u37 Z2285 37),Z3505,Z1029⟩,⟨(R u57 Z1242 57),(R Z2482 u128 128),Z3916,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1271 121),Z2488,Z3952⟩,⟨(R Z375 u136 136),Z1544,Z2814,(R Z375 u136 136)⟩,⟨(R (R u15 Z746 15) u143 143),(R u37 Z1970 37),(R (R Z3104 u122 122) u128 128),(R (R u15 Z746 15) u143 143)⟩,⟨(R u21 Z1046 21),Z2325,Z3524,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z1375 91),(R Z2591 u122 122),(R (R Z4038 u36 36) u100 100)⟩,⟨Z459,(R (R u96 Z1654 96) u128 128),(R Z2854 u117 117),Z459⟩,⟨(R u96 Z823 96),Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u96 Z823 96)⟩,⟨(R u85 Z1106 85),(R u106 Z2362 106),Z3613,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1433 96),Z2678,(R (R Z4113 u36 36) u100 100)⟩,⟨(R u12 Z516 12),Z1810,(R Z2911 u128 128),(R u12 Z516 12)⟩,⟨Z929,(R u106 Z2156 106),(R Z3258 u128 128),Z929⟩,⟨(R u85 Z1159 85),(R u15 Z2389 15),Z3697,(R u85 Z1159 85)⟩⟩,⟨⟨Z284,Z1518,(R Z2777 u53 53),Z4151⟩,⟨Z651,(R u37 Z1913 37),(R u121 Z2944 121),Z651⟩,⟨Z981,Z2220,Z3352,Z981⟩,⟨(R u96 Z1216 96),(R Z2430 u79 79),Z3854,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨Z35,Z1305,Z2541,Z3958⟩,⟨Z404,Z1553,(R Z2829 u53 53),Z404⟩,⟨Z777,(R u101 Z1995 101),(R u57 Z3112 57),Z777⟩,⟨(R u85 Z1062 85),Z2339,Z3547,(R u85 Z1062 85)⟩⟩,⟨⟨Z87,(R u91 Z1389 91),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4043⟩,⟨(R u12 Z471 12),(R (R u96 Z1658 96) u128 128),Z2859,(R u12 Z471 12)⟩,⟨Z896,Z2064,(R (R Z3205 u122 122) u128 128),Z896⟩,⟨(R u85 Z1111 85),Z2369,Z3637,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1462 21),Z2686,Z4129⟩,⟨(R u91 Z554 91),(R (R Z1815 u97 97) u100 100),(R u57 Z2926 57),(R u91 Z554 91)⟩,⟨Z936,(R (R u106 Z2167 106) u122 122),(R Z3262 u128 128),Z936⟩,⟨(R u85 Z1170 85),(R u15 Z2395 15),Z3749,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1524 u32 32),Z2792,Z4164⟩,⟨Z671,(R u101 Z1934 101),(R u121 Z3028 121),Z671⟩,⟨Z990,(R u106 Z2252 106),Z3386,Z990⟩,⟨(R u96 Z1222 96),Z2439,Z3900,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u1 Z414 1),(R u96 (R u91 Z1580 91) 96),Z2839,(R u1 Z414 1)⟩,⟨(R u15 (R u12 Z784 12) 15),Z2019,(R u121 Z3137 121),(R u15 (R u12 Z784 12) 15)⟩,⟨(R u21 Z1077 21),Z2349,Z3557,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1393 91),Z2639,Z4049⟩,⟨(R u106 Z495 106),(R u106 Z1758 106),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u106 Z495 106)⟩,⟨Z901,(R u121 (R u106 Z2093 106) 121),Z3211,Z901⟩,⟨(R u21 Z1131 21),(R u106 Z2374 106),Z3651,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1490 85),Z2764,Z4134⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u101 Z1891 101),(R u121 Z2935 121),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319,(R (R Z962 u17 17) u27 27)⟩,⟨Z1189,(R u15 Z2402 15),Z3811,Z1189⟩⟩,⟨⟨Z332,Z1533,Z2796,Z332⟩,⟨Z714,(R u101 Z1939 101),(R u121 (R u91 Z3038 91) 121),Z714⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z2278 37),Z3446,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1228 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3909,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1337 u122 122),Z2580,Z4027⟩,⟨(R u65 Z437 65),(R u96 Z1588 96),Z2849,(R u65 Z437 65)⟩,⟨Z792,Z2031,Z3158,Z792⟩,⟨(R u21 Z1083 21),(R Z2355 u42 42),Z3603,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u91 Z1425 91) 96),Z2646,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u106 Z505 106),Z1785,(R Z2906 u128 128),(R u106 Z505 106)⟩,⟨Z923,(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z923⟩,⟨(R u21 Z1144 21),Z2385,Z3666,(R u21 Z1144 21)⟩⟩,⟨⟨Z173,Z1506,Z2768,Z4141⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1907 37),(R u121 Z2939 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z971 91),Z2203,Z3324,(R u91 Z971 91)⟩,⟨(R Z1203 u32 32),Z2414,Z3818,(R Z1203 u32 32)⟩⟩,⟨⟨Z353,(R u96 Z1539 96),Z2806,Z353⟩,⟨(R u15 Z727 15),(R u37 Z1960 37),Z3052,(R u15 Z727 15)⟩,⟨Z1036,(R u37 Z2287 37),Z3517,Z1036⟩,⟨(R u57 Z1245 57),(R Z2484 u128 128),Z3943,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u91 Z1274 91) 121),(R u57 Z2490 57),Z3953⟩,⟨Z401,Z1545,Z2815,Z401⟩,⟨(R (R u15 Z747 15) u143 143),(R u37 Z1972 37),Z3105,(R (R u15 Z747 15) u143 143)⟩,⟨(R u21 Z1050 21),Z2329,Z3525,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1381 91),(R Z2592 u122 122),Z4040⟩,⟨(R u12 Z460 12),(R (R u96 Z1655 96) u128 128),(R Z2855 u117 117),(R u12 Z460 12)⟩,⟨(R (R Z825 u76 76) u79 79),Z2047,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1107 85),(R u106 Z2366 106),Z3632,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),Z2680,Z4124⟩,⟨(R u15 (R u12 Z517 12) 15),Z1811,(R u57 Z2923 57),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z930 u81 81),(R u106 Z2161 106),(R Z3259 u128 128),(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),Z2390,Z3703,(R u85 Z1166 85)⟩⟩,⟨⟨Z287,Z1519,(R Z2778 u53 53),Z4152⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1914 37),(R (R u121 Z2945 121) u122 122),(R (R Z665 u69 69) u79 79)⟩,⟨(R u91 Z982 91),Z2221,Z3376,(R u91 Z982 91)⟩,⟨(R u96 Z1217 96),(R Z2434 u79 79),Z3866,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2548,Z3959⟩,⟨Z405,(R u15 Z1569 15),(R Z2832 u53 53),Z405⟩,⟨(R u15 (R u12 Z778 12) 15),(R u101 Z1996 101),(R u57 Z3117 57),(R u15 (R u12 Z778 12) 15)⟩,⟨(R u85 Z1066 85),Z2343,Z3548,(R u85 Z1066 85)⟩⟩,⟨⟨Z88,(R u91 Z1390 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4046⟩,⟨(R u12 Z473 12),Z1712,Z2869,(R u12 Z473 12)⟩,⟨Z897,(R u57 Z2076 57),(R (R Z3206 u122 122) u128 128),Z897⟩,⟨(R u85 Z1112 85),Z2371,Z3641,(R u85 Z1112 85)⟩⟩,⟨⟨Z141,(R u85 Z1481 85),Z2691,Z4131⟩,⟨(R u91 Z558 91),(R u37 Z1875 37),(R u57 Z2927 57),(R u91 Z558 91)⟩,⟨Z943,(R (R u106 Z2168 106) u122 122),Z3263,Z943⟩,⟨Z1180,(R u15 Z2398 15),Z3756,Z1180⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1527 96),Z2793,Z4165⟩,⟨Z698,(R u101 Z1936 101),(R u121 (R u91 Z3029 91) 121),Z698⟩,⟨Z1001,(R u106 Z2261 106),Z3412,Z1001⟩,⟨(R u96 Z1223 96),Z2450,Z3901,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1326,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4024⟩,⟨(R u1 Z415 1),(R u96 Z1583 96),Z2840,(R u1 Z415 1)⟩,⟨(R u15 Z786 15),Z2020,(R u121 Z3138 121),(R u15 Z786 15)⟩,⟨(R u21 Z1078 21),(R Z2351 u42 42),Z3598,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u91 Z1421 91) 96),Z2641,(R (R Z4104 u36 36) u100 100)⟩,⟨Z502,(R (R Z1761 u97 97) u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z502⟩,⟨Z903,(R u121 (R u106 Z2096 106) 121),Z3226,Z903⟩,⟨(R u21 Z1132 21),Z2375,Z3661,(R u21 Z1132 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1493 85),Z2765,Z4137⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2936 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321,(R u91 Z967 91)⟩,⟨Z1194,Z2409,Z3813,Z1194⟩⟩,⟨⟨Z333,Z1536,Z2797,Z333⟩,⟨Z720,(R u101 Z1941 101),(R u121 Z3039 121),Z720⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z2281 37),Z3500,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1231,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3910,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1338 u122 122),Z2586,Z4030⟩,⟨(R u65 Z441 65),(R u91 Z1597 91),Z2850,(R u65 Z441 65)⟩,⟨(R u12 Z795 12),(R Z2033 u36 36),Z3166,(R u12 Z795 12)⟩,⟨(R u21 Z1085 21),(R u106 Z2356 106),Z3604,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R u91 Z1427 91) 96),Z2674,(R (R Z4110 u36 36) u100 100)⟩,⟨(R Z506 u76 76),(R (R Z1787 u33 33) u36 36),(R Z2907 u128 128),(R Z506 u76 76)⟩,⟨Z924,(R u106 Z2145 106),(R (R (R Z3234 u59 59) u64 64) u191 191),Z924⟩,⟨(R u85 Z1156 85),(R u15 Z2386 15),Z3668,(R u85 Z1156 85)⟩⟩,⟨⟨Z179,Z1507,Z2770,Z4144⟩,⟨(R u15 Z622 15),(R u37 Z1908 37),(R u121 Z2940 121),(R u15 Z622 15)⟩,⟨Z972,Z2217,Z3325,Z972⟩,⟨(R Z1206 u32 32),Z2416,Z3820,(R Z1206 u32 32)⟩⟩,⟨⟨Z370,(R u96 Z1540 96),Z2811,Z370⟩,⟨(R u15 Z734 15),(R u37 Z1961 37),(R (R Z3099 u122 122) u128 128),(R u15 Z734 15)⟩,⟨Z1037,(R Z2299 u173 173),Z3519,Z1037⟩,⟨(R (R Z1256 u17 17) u27 27),(R Z2485 u128 128),Z3944,(R (R Z1256 u17 17) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3954⟩,⟨Z402,Z1546,Z2823,Z402⟩,⟨(R (R u15 Z748 15) u143 143),(R u101 Z1986 101),(R u57 Z3106 57),(R (R u15 Z748 15) u143 143)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2332,Z3545,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1387 91),Z2594,Z4041⟩,⟨(R u12 Z462 12),(R (R u96 Z1656 96) u128 128),(R Z2856 u117 117),(R u12 Z462 12)⟩,⟨Z883,Z2051,(R (R (R Z3184 u58 58) u64 64) u190 190),Z883⟩,⟨(R u85 Z1108 85),(R u106 Z2367 106),Z3633,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1456 21),Z2682,Z4125⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1813 u97 97) u100 100),(R u57 Z2924 57),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z932 u81 81),(R (R u106 Z2164 106) u122 122),(R Z3260 u128 128),(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),(R u15 Z2391 15),Z3742,(R u85 Z1168 85)⟩⟩,⟨⟨Z288,Z1520,Z2790,Z4153⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1932 101),(R u121 Z3026 121),(R (R Z668 u69 69) u79 79)⟩,⟨(R Z985 u81 81),Z2222,Z3382,(R Z985 u81 81)⟩,⟨(R u96 Z1219 96),Z2435,Z3868,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2560,Z3960⟩,⟨(R u1 Z408 1),(R u15 Z1573 15),Z2837,(R u1 Z408 1)⟩,⟨(R u15 Z781 15),(R u101 Z1998 101),(R u57 Z3118 57),(R u15 Z781 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2344,Z3550,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z89 1),(R u91 Z1391 91),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4047⟩,⟨(R Z484 u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2875,(R Z484 u42 42)⟩,⟨Z898,(R u57 Z2080 57),(R (R Z3207 u122 122) u128 128),Z898⟩,⟨Z1129,(R u106 Z2372 106),Z3644,Z1129⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1482 85),(R Z2696 u100 100),Z4132⟩,⟨(R (R Z560 u76 76) u79 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2928 57),(R (R Z560 u76 76) u79 79)⟩,⟨Z946,(R (R u106 Z2169 106) u122 122),Z3317,Z946⟩,⟨Z1182,Z2399,Z3774,Z1182⟩⟩,⟨⟨(R u15 Z309 15),(R u96 Z1529 96),Z2794,Z4167⟩,⟨Z702,(R u101 Z1937 101),(R u121 Z3036 121),Z702⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2274 u76 76) u100 100),Z3415,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1225 96),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3906 u36 36) u100 100),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1328,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4025⟩,⟨(R u1 Z421 1),(R u96 (R u91 Z1584 91) 96),Z2841,(R u1 Z421 1)⟩,⟨(R u12 Z788 12),Z2025,(R u121 Z3143 121),(R u12 Z788 12)⟩,⟨(R u21 Z1080 21),(R Z2352 u42 42),Z3601,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1422 91),Z2642,(R (R Z4105 u36 36) u100 100)⟩,⟨(R u106 Z503 106),Z1765,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u106 Z503 106)⟩,⟨Z920,(R u121 (R u106 Z2100 106) 121),Z3231,Z920⟩,⟨(R u21 Z1133 21),Z2382,Z3663,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1496,Z2766,Z4139⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1905,(R u121 Z2937 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z969,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322,Z969⟩,⟨Z1195,Z2411,Z3816,Z1195⟩⟩,⟨⟨Z336,(R u96 Z1537 96),(R Z2802 u117 117),Z336⟩,⟨Z722,Z1957,(R u121 (R u91 Z3040 91) 121),Z722⟩,⟨Z1016,(R u37 Z2284 37),Z3501,Z1016⟩,⟨Z1235,Z2470,Z3914,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1339 u122 122),(R Z2588 u122 122),Z4032⟩,⟨(R u65 Z443 65),(R u96 Z1635 96),Z2851,(R u65 Z443 65)⟩,⟨(R u96 Z817 96),(R Z2034 u36 36),Z3178,(R u96 Z817 96)⟩,⟨(R u85 Z1103 85),Z2358,Z3609,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1429 91),Z2675,(R (R Z4111 u36 36) u100 100)⟩,⟨Z512,(R (R Z1788 u33 33) u36 36),(R Z2909 u128 128),Z512⟩,⟨Z925,(R u106 Z2152 106),(R (R (R Z3236 u59 59) u64 64) u191 191),Z925⟩,⟨(R u85 Z1157 85),Z2387,Z3670,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1510,Z2771,Z4146⟩,⟨(R Z643 u5 5),(R u37 Z1910 37),(R u121 Z2941 121),(R Z643 u5 5)⟩,⟨(R u91 Z979 91),Z2218,Z3327,(R u91 Z979 91)⟩,⟨(R u96 Z1213 96),Z2420,Z3823,(R u96 Z1213 96)⟩⟩,⟨⟨Z372,(R u96 Z1541 96),Z2812,Z372⟩,⟨(R u15 Z743 15),(R u37 Z1962 37),(R (R Z3100 u122 122) u128 128),(R u15 Z743 15)⟩,⟨Z1040,(R u101 Z2310 101),Z3521,Z1040⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2486 u128 128),(R (R Z3949 u36 36) u100 100),(R u121 (R u91 Z1265 91) 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
