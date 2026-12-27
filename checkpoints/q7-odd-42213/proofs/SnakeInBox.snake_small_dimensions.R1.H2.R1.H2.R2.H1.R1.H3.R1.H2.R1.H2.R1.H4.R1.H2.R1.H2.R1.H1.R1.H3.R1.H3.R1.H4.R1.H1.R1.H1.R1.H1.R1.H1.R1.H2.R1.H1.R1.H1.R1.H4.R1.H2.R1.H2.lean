import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11275624488) (lf 155655) (lf 155655)) (lf 26940786663433) (lf 8781650092566125265038) (lf 8523833435)) (node (node (lf 112710479093893) (lf 16644751446) (lf 112710479093893) (lf 112710479093893)) (lf 97318524493969) (lf 68725987057755) (lf 3326235)) (node (lf 5838659591) (lf 33538661785629) (lf 130307766132933) (lf 3195211)) (node (lf 1318945) (lf 56630687948871) (lf 139104127393965) (lf 3449251))) (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 123709085556881) (lf 1711436585126035516)) (node (node (lf 82209907429036952849055752) (lf 138553766936676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 483379) (lf 69825364418639) (lf 3457321)) (node (lf 1261021641035644936) (lf 16980091053) (lf 1071984270166999238) (lf 3244381)) (node (lf 1843361) (lf 180325276237832) (lf 140203907735783) (lf 3539327))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 14161584277) (lf 140203706269886)) (node (node (lf 12013756563) (lf 16644964464) (lf 12013756563) (lf 12013756563)) (lf 4228177943) (lf 14967038159) (lf 3391797)) (node (lf 1286173) (lf 17114325179) (lf 1117020816129425576) (lf 3391845)) (node (lf 1351717) (lf 6241787981) (lf 62129722499121) (lf 85772107743256))) (node (node (node (lf 1677795333) (lf 15435874371) (lf 1677795333) (lf 1677795333)) (lf 12819226791) (lf 122060220809366) (lf 3383707)) (node (lf 12147925139) (lf 4094124083) (lf 123709957996704) (lf 3277119)) (node (lf 720662262378037388) (lf 1859779) (lf 68727060930637) (lf 3285391)) (node (lf 8412526037914533249156) (lf 7449747535) (lf 811091) (lf 139648178307096)))) (node (node (node (node (lf 1597573) (lf 1597603) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 62128917192783) (lf 16980598971)) (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 11879686313) (lf 53332555702301) (lf 3211553)) (node (lf 14429659287) (lf 11658617006051033448476) (lf 1062977070778040484) (lf 3342667)) (node (lf 53328528744465) (lf 118211393151111) (lf 1957999) (lf 3391869))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 1008921229322190992) (lf 139105000063164)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 140202833862875) (lf 3195179)) (node (lf 10805780629) (lf 139100905971869) (lf 1071983720075411622) (lf 3318163)) (node (lf 123705863938193) (lf 876635) (lf 140203907735727) (lf 92368640737296))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 14094467220) (lf 3195139)) (node (node (lf 15944596496403) (lf 17047683198) (lf 15944596496403) (lf 15944596496403)) (lf 170428463366166) (lf 1843297) (lf 3522869)) (node (lf 33537319477269) (lf 1564833) (lf 893035) (lf 3539301)) (node (lf 55528894308389) (lf 7315628109) (lf 1657386792661942320) (lf 98966247473176))) (node (node (node (lf 2751602697) (lf 16107724912) (lf 2751602697) (lf 2751602697)) (lf 16040583343) (lf 6376104027) (lf 3391763)) (node (lf 99516339626117) (lf 12819341499) (lf 15101198496) (lf 3227973)) (node (lf 846764701413179532) (lf 6778560517) (lf 68726792429613) (lf 3408241)) (node (lf 2751782919) (lf 7449862223) (lf 2056419) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 7584096337) (lf 9372081034554964132026)) (node (node (lf 11745239183) (lf 16644833376) (lf 11745239183) (lf 11745239183)) (lf 11879653521) (lf 12839492372788972978204) (lf 3227941)) (node (lf 963853893275631750) (lf 16980091067) (lf 1892455) (lf 3359063)) (node (lf 10805813393) (lf 1035941177349128326) (lf 69826572574799) (lf 3506557))) (node (node (node (lf 13221666949) (lf 11275165736) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 1728595) (lf 1720444884832075870)) (node (node (lf 1543675923) (lf 16107044971) (lf 1543675923) (lf 1543675923)) (lf 1387141674136125476) (lf 15101321431) (lf 3326251)) (node (lf 1270064576834273307) (lf 8523341883) (lf 136905372803303) (lf 3473761)) (node (lf 303139) (lf 1925325) (lf 131407143362735) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 47834326425623) (lf 3293443)) (node (lf 29139004497941) (lf 16711590057) (lf 53332555735073) (lf 3473719)) (node (lf 85837127663781805736280084) (lf 1597507) (lf 1941739) (lf 3457383)) (node (lf 88255274378863047984037892) (lf 14027432077) (lf 1085498367919587536) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 16913031292) (lf 84122371432581) (lf 84122371432581)) (lf 26941189333009) (lf 6376087579) (lf 3408153)) (node (lf 6641530511650192507012) (lf 12819325083) (lf 15504023779) (lf 3293511)) (node (lf 14966546583) (lf 15369543813) (lf 132507057823949) (lf 3506545)) (node (lf 6912532487) (lf 14966989007) (lf 1859763) (lf 126454307012636)))) (node (node (node (node (lf 872488965) (lf 16107462768) (lf 872488965) (lf 872488965)) (lf 1925293) (lf 132506252353743) (lf 1711436586065690716)) (node (node (lf 13892968591) (lf 15301697636) (lf 13892968591) (lf 13892968591)) (lf 1466419) (lf 53332690001999) (lf 3309863)) (node (lf 18143619751945) (lf 12685058221) (lf 1612345298024710182) (lf 3490135)) (node (lf 1319065) (lf 180325276237892) (lf 69826438094895) (lf 3408255))) (node (node (node (lf 2617434119) (lf 138549740404776) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 1794259) (lf 140204578824415)) (node (node (lf 10403094675) (lf 16912449643) (lf 10403094675) (lf 10403094675)) (lf 1387141674136010772) (lf 140202699612375) (lf 3211569)) (node (lf 14698127515) (lf 17114325179) (lf 132506789388457) (lf 3228003)) (node (lf 1351843) (lf 1925339) (lf 9372022478413690945710) (lf 131951059927056))) (node (node (node (lf 1677795335) (lf 15033172035) (lf 1677795335) (lf 1677795335)) (lf 7449600047) (lf 1540278906820018198) (lf 3449251)) (node (lf 86321931657363) (lf 2039961) (lf 12986944728738600452128) (lf 3440955)) (node (lf 103914386186381) (lf 811075) (lf 1941613) (lf 3309933)) (node (lf 125906229502117) (lf 1062963875027648652) (lf 1085497268139327664) (lf 15771828248))) (node (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 62125695639569) (lf 14967070875) (lf 3522841)) (node (lf 1677910023) (lf 1548349) (lf 1603340847750594628) (lf 3457353)) (node (lf 999887088542466190) (lf 6912860231) (lf 132507057627309) (lf 3473779)) (node (lf 127005338427527) (lf 16040714439) (lf 2056315) (lf 16644276252))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021539) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 1712209) (lf 8523833403)) (node (node (lf 112711552966797) (lf 138552827412566) (lf 112711552966797) (lf 112711552966797)) (lf 11879702673) (lf 53332555816989) (lf 3440925)) (node (lf 10268893331) (lf 68723570810925) (lf 128108474179749) (lf 3244363)) (node (lf 18143888220177) (lf 56630687883271) (lf 8855504637150434525356) (lf 3187075))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 132505178579089) (lf 16980590828)) (node (node (lf 97316511015053) (lf 139653278580836) (lf 97316511015053) (lf 97316511015053)) (lf 417811) (lf 12913288357932669026382) (lf 3506473)) (node (lf 1261025489527685128) (lf 16980091037) (lf 1071984270166999206) (lf 3277149)) (node (lf 88521223381137) (lf 180325276221448) (lf 132507192058063) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 1720516) (lf 1148555359906676926)) (node (node (lf 14161240211) (lf 138554572243056) (lf 14161240211) (lf 14161240211)) (lf 170428463464486) (lf 17114587351) (lf 3424565)) (node (lf 18143888236565) (lf 17114325167) (lf 1117024664621465768) (lf 3424613)) (node (lf 29140078370853) (lf 7315529805) (lf 1657386792662171728) (lf 10200834072))) (node (node (node (lf 2751537157) (lf 15436636262) (lf 2751537157) (lf 2751537157)) (lf 11745419407) (lf 118211594469526) (lf 3490065)) (node (lf 86321931657349) (lf 8254890043) (lf 15101313184) (lf 3350935)) (node (lf 846764701413228692) (lf 1613893) (lf 68727060930605) (lf 3309935)) (node (lf 1368103) (lf 6375989319) (lf 811059) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 6510223437) (lf 17114816731)) (node (node (lf 9731956871) (lf 15033262176) (lf 9731956871) (lf 9731956871)) (lf 97318390276241) (lf 68725987057693) (lf 3277089)) (node (lf 118207768879239) (lf 11658900734477227884572) (lf 1044961022799544484) (lf 3490125)) (node (lf 1297054836503805968) (lf 127007486173319) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 3288702989) (lf 1080978823360118928) (lf 16980476092)) (node (node (lf 7674638256168252850316) (lf 16644882534) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 837768498751226002) (lf 15101321435) (lf 3244331)) (node (lf 10268876937) (lf 139100905906333) (lf 132506789404901) (lf 3375457)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 132507191861423) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 1605780) (lf 3227907)) (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (lf 1482921) (lf 53332690051153) (lf 3359031)) (node (lf 51129505521685) (lf 1548465) (lf 909419) (lf 3359079)) (node (lf 55528088969221) (lf 100344827939109294114897932) (lf 1657386792527724592) (lf 10201096216))) (node (node (node (lf 2751668233) (lf 2031683) (lf 2751668233) (lf 2751668233)) (lf 16040452239) (lf 6241869907) (lf 3490067)) (node (lf 10537312389) (lf 12685107379) (lf 1859683) (lf 3342661)) (node (lf 12819112091) (lf 11953940561512599404548) (lf 110016382146554406048989228) (lf 3441009)) (node (lf 6912548903) (lf 7449731087) (lf 2056403) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 6510223377) (lf 2072701)) (node (node (lf 13892722831) (lf 138553498501216) (lf 13892722831) (lf 13892722831)) (lf 16174686377) (lf 1826911) (lf 3309861)) (node (lf 1253401) (lf 103916399665309) (lf 61029808365607) (lf 3408215)) (node (lf 1319069) (lf 5436399685) (lf 69826572574767) (lf 3539325))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 6107619411) (lf 1720444884832075838)) (node (node (lf 1812127763) (lf 16108052592) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125460) (lf 140202833862863) (lf 3457327)) (node (lf 1270064576834265106) (lf 8523341871) (lf 132506789404841) (lf 3490145)) (node (lf 319523) (lf 1794255) (lf 140203773255855) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 52232641372183) (lf 3326211)) (node (lf 29138736029701) (lf 16711590041) (lf 1585320401457348688) (lf 3506487)) (node (lf 85837127663781805736230924) (lf 565315) (lf 1958123) (lf 3506535)) (node (lf 88255274414894044026257412) (lf 15906480325) (lf 1085498367919587504) (lf 125354526933016))) (node (node (node (lf 92918464454789) (lf 17046683715) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688745) (lf 8255135771) (lf 3424537)) (node (lf 1237015) (lf 12550824091) (lf 8634112179769926238370) (lf 3375433)) (node (lf 14966513807) (lf 1026932878448541828) (lf 132507057823917) (lf 3539313)) (node (lf 88859811084653856798556166) (lf 16040730831) (lf 1728691) (lf 10469859356)))) (node (node (node (node (lf 1409359877) (lf 2031651) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 123709085573265) (lf 1711436586065690684)) (node (node (lf 1187857) (lf 15772450916) (lf 1187857) (lf 1187857)) (lf 434227) (lf 69825498701911) (lf 3375401)) (node (lf 10330320810210796666888) (lf 12685058205) (lf 1612349146650951718) (lf 3539287)) (node (lf 15100813465) (lf 1477224662940811272) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 4764917767) (lf 139649252048936) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 1728659) (lf 140204511707358)) (node (node (lf 12013707411) (lf 16913358972) (lf 12013707411) (lf 12013707411)) (lf 12685058213) (lf 14967070935) (lf 3309873)) (node (lf 12550627475) (lf 1564847) (lf 136904835899561) (lf 3309923)) (node (lf 1368227) (lf 1053962173398220994) (lf 1974385) (lf 16644177936))) (node (node (node (lf 2751537159) (lf 15033983072) (lf 2751537159) (lf 2751537159)) (lf 91277957943850287122137102) (lf 1540282755446259734) (lf 3482023)) (node (lf 10268876947) (lf 136351522816152) (lf 1585320401457250336) (lf 3178813)) (node (lf 103914654638229) (lf 1614019) (lf 68727060930661) (lf 3342701)) (node (lf 125906229436549) (lf 1695823) (lf 1007715) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 14362173526) (lf 95118293082253) (lf 95118293082253)) (lf 11215841098488869093392) (lf 14698569883) (lf 3244315)) (node (lf 47830433718279) (lf 33539064504349) (lf 1603340847750594596) (lf 3490121)) (node (lf 999903581619568790) (lf 6912925767) (lf 139104127590605) (lf 3506547)) (node (lf 783718705347707014) (lf 13893165199) (lf 8523849851) (lf 138548935098396))))) (node (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 6510223439) (lf 17114833147)) (node (node (lf 918828891648401540) (lf 139652339056726) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686383) (lf 68725718605853) (lf 3490077)) (node (lf 118207768879251) (lf 68723570810909) (lf 130307497435301) (lf 3260747)) (node (lf 53328528777241) (lf 98531217821735768159698950) (lf 9298240007368015970476) (lf 3219847))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 132506252353681) (lf 139105000063164)) (node (node (lf 6493974569610265067656) (lf 15435915366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 12913288357382577635406) (lf 3522857)) (node (lf 1261025489527668744) (lf 103915996946589) (lf 1044962122311188646) (lf 3342685)) (node (lf 10805813401) (lf 876621) (lf 132507192058031) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 125356405981236) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 1720468) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 139654083887216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170428463464470) (lf 17114587343) (lf 3473717)) (node (lf 33537319477275) (lf 1564861) (lf 1117024664621449384) (lf 3457381)) (node (lf 55528357437477) (lf 6241755205) (lf 1657386792662171696) (lf 10939990040))) (node (node (node (lf 22541666230281) (lf 1925187) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 122060220711062) (lf 3522833)) (node (lf 10537345173) (lf 8254873627) (lf 123709957996704) (lf 3547567)) (node (lf 846764701413228684) (lf 6778626117) (lf 62129722466349) (lf 3342703)) (node (lf 3154452519) (lf 7449731143) (lf 679987) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 7583965261) (lf 17114816699)) (node (node (lf 96216999387271) (lf 15772418144) (lf 96216999387271) (lf 96216999387271)) (lf 11879686289) (lf 68725718491165) (lf 3293473)) (node (lf 14429642899) (lf 12685107381) (lf 1062975421309026468) (lf 3359055)) (node (lf 1297089471455658000) (lf 127008023044231) (lf 62129856897103) (lf 3441021))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 1080987069898670224) (lf 2089087)) (node (node (lf 7674638256168252850312) (lf 138553901154406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 123710025162959) (lf 3260715)) (node (lf 1269787) (lf 9298010295745849426076) (lf 136904835916005) (lf 3408225)) (node (lf 15100813465) (lf 1695949) (lf 140203773452495) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 131953475846196) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 1761367) (lf 3252619)) (node (lf 29139004465171) (lf 1482905) (lf 53332690051105) (lf 3408183)) (node (lf 51131384602653) (lf 1548449) (lf 876643) (lf 3408231)) (node (lf 55528894341157) (lf 14027432133) (lf 132507192107185) (lf 13087473688))) (node (node (node (lf 84122371432583) (lf 2031811) (lf 84122371432583) (lf 84122371432583)) (lf 8781505959783715618958) (lf 8255152219) (lf 3178773)) (node (lf 12147990677) (lf 12685107355) (lf 6913040483) (lf 3211591)) (node (lf 14966595739) (lf 15369609413) (lf 110016824868412175078228012) (lf 3457393)) (node (lf 56627600613383) (lf 100949364644900102929432590) (lf 2056371) (lf 123155772080156)))) (node (node (node (node (lf 873787397950718084) (lf 1335403) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 7583965201) (lf 68727731888189)) (node (node (lf 11745222791) (lf 139653010145376) (lf 11745222791) (lf 11745222791)) (lf 132503030800529) (lf 53332690034775) (lf 3211559)) (node (lf 18143619768341) (lf 139100906021045) (lf 1612349146651181126) (lf 3424599)) (node (lf 15100813469) (lf 4765294601) (lf 69826438291535) (lf 3359103))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 5839151123) (lf 1720444884831944766)) (node (node (lf 82814444134824463330082835) (lf 2031723) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387137825643986964) (lf 15101321423) (lf 3506479)) (node (lf 10537361555) (lf 1432213954964701230) (lf 136904835915945) (lf 3514795)) (node (lf 417827) (lf 1925327) (lf 8855513644349823500462) (lf 125353990062096))) (node (node (node (lf 1140924423) (lf 14362001475) (lf 1140924423) (lf 1140924423)) (lf 7449468967) (lf 1540282755446358086) (lf 3350935)) (node (lf 29139004465157) (lf 1384601) (lf 12986944728738600452128) (lf 3522871)) (node (lf 86322065875085) (lf 581699) (lf 1925347) (lf 3539303)) (node (lf 125905692598437) (lf 13758931085) (lf 1085498367919390896) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 26941055115281) (lf 104576584825608357357961242) (lf 3473689)) (node (lf 1677910035) (lf 16845856923) (lf 1876069) (lf 3408201)) (node (lf 14966841495) (lf 1630279) (lf 139104396091597) (lf 3359091)) (node (lf 127005338443943) (lf 14027448463) (lf 137454121795762) (lf 15771861020)))) (node (node (node (node (lf 2483101701) (lf 2031779) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 132505178595473) (lf 1711436586065559612)) (node (node (lf 26939175854089) (lf 131956697071716) (lf 26939175854089) (lf 26939175854089)) (lf 3959857203) (lf 69825498701903) (lf 3408169)) (node (lf 10330320810210796666888) (lf 16980091061) (lf 131407277777095) (lf 3440987)) (node (lf 1319057) (lf 1477224662940811272) (lf 110621361578709332567638062) (lf 3473791))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 14698602707) (lf 140204511707326)) (node (node (lf 10403111059) (lf 17046683755) (lf 10403111059) (lf 10403111059)) (lf 12685058197) (lf 17114587355) (lf 3326257)) (node (lf 14698111123) (lf 17114325167) (lf 136905372803241) (lf 3342691)) (node (lf 1466531) (lf 1679437) (lf 62129856946225) (lf 138548129792016))) (node (node (node (lf 22541129293829) (lf 15301640259) (lf 22541129293829) (lf 22541129293829)) (lf 11879702695) (lf 12617996332616565440534) (lf 3514795)) (node (lf 99516339626131) (lf 1531963) (lf 1585320401323032608) (lf 3277117)) (node (lf 103914386137229) (lf 1630403) (lf 62129722662989) (lf 3211631)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 1007699) (lf 16644243480))) (node (node (node (lf 112710479126669) (lf 15772336214) (lf 112710479126669) (lf 112710479126669)) (lf 11216124826914795126800) (lf 16846119067) (lf 3277083)) (node (lf 5838675991) (lf 68723570860085) (lf 1603336999258325028) (lf 3539273)) (node (lf 999903581619568782) (lf 5839052807) (lf 139104127590573) (lf 3539315)) (node (lf 1384489) (lf 16040845519) (lf 8389615707) (lf 139648446742556))))) (node (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 7583965263) (lf 16980599003)) (node (node (lf 918828892453707908) (lf 125359358771296) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849681) (lf 68725987057741) (lf 3522845)) (node (lf 10268893319) (lf 68723570745373) (lf 1062977070778040516) (lf 3293515)) (node (lf 53328528777233) (lf 127008023109831) (lf 9298226494919463764140) (lf 3375485))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 1080987069898670284) (lf 16980590780)) (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 123710025195735) (lf 3162411)) (node (lf 10268893333) (lf 139100905971885) (lf 1071984270166769830) (lf 3211615)) (node (lf 10805813393) (lf 745551) (lf 140203907735759) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 126455917625396) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 14094467220) (lf 3187075)) (node (node (lf 1220629) (lf 16913465468) (lf 1220629) (lf 1220629)) (lf 170427658059798) (lf 9371954918371161194702) (lf 3506485)) (node (lf 18143888187405) (lf 1564849) (lf 1925227) (lf 3506533)) (node (lf 29139809902597) (lf 7315497029) (lf 13577312605488510795824) (lf 92369177608216))) (node (node (node (lf 1677860873) (lf 16107044931) (lf 1677860873) (lf 1677860873)) (lf 12819226767) (lf 999917328870719638) (lf 3358995)) (node (lf 10268876933) (lf 94905178124558541550665754) (lf 123709957996704) (lf 3178821)) (node (lf 846763051944411276) (lf 5167947781) (lf 68726792429645) (lf 3375473)) (node (lf 56628003282983) (lf 5302181903) (lf 1666398938913718322) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 483375) (lf 62128917192781) (lf 16846119099)) (node (node (lf 113809185431687) (lf 131956428636256) (lf 113809185431687) (lf 113809185431687)) (lf 16174686381) (lf 12839366271999406604316) (lf 3178789)) (node (lf 14429642887) (lf 12685107357) (lf 1062977070777794724) (lf 3457359)) (node (lf 10805813401) (lf 963883583311200390) (lf 62129856897071) (lf 3473789))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 1080987069898653840) (lf 69826438225983)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 140202833862871) (lf 3309867)) (node (lf 1270064574820999186) (lf 1564735) (lf 128108608659625) (lf 3440993)) (node (lf 15100813457) (lf 1794253) (lf 140203773452463) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 16644472884) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 52232641470535) (lf 3260675)) (node (lf 15944596496389) (lf 2039989) (lf 53332689952801) (lf 3424567)) (node (lf 33537050976269) (lf 104466222547104) (lf 1007723) (lf 3424615)) (node (lf 55528894275589) (lf 15906513101) (lf 132507192074417) (lf 117657945423896))) (node (node (node (lf 92918464454791) (lf 16912449603) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 6376087635) (lf 3375385)) (node (lf 12147925125) (lf 16845873339) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 14966595727) (lf 13758931077) (lf 139104396091621) (lf 3482023)) (node (lf 6912598055) (lf 14027448519) (lf 1859795) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 1925283) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 62128917192721) (lf 68726792364093)) (node (node (lf 13892706439) (lf 126459138850916) (lf 13892706439) (lf 13892706439)) (lf 16174686353) (lf 69825498701915) (lf 3227943)) (node (lf 13745439023113) (lf 139100906021021) (lf 1612349146651181094) (lf 3473751)) (node (lf 10805780625) (lf 5436383241) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 1543577607) (lf 16644374568) (lf 1543577607) (lf 1543577607)) (lf 11879686285) (lf 1761491) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 2031851) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 17114603743) (lf 3178801)) (node (lf 12550643867) (lf 1564859) (lf 136905372803301) (lf 3539297)) (node (lf 811043) (lf 1794243) (lf 9372026984762365821102) (lf 126453501706256))) (node (node (node (lf 22541666164743) (lf 14362894422) (lf 22541666164743) (lf 22541666164743)) (lf 4228243471) (lf 1540282755446358038) (lf 3416479)) (node (lf 10182728842672787832836) (lf 2039977) (lf 1585320401457348640) (lf 3391803)) (node (lf 103914386186389) (lf 680003) (lf 2056427) (lf 3178861)) (node (lf 125905424130181) (lf 15906480269) (lf 1085498367650955440) (lf 10201423896))) (node (node (node (lf 756688309476966532) (lf 125358687682646) (lf 756688309476966532) (lf 756688309476966532)) (lf 62125695672361) (lf 16846151899) (lf 3490073)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 59930162274341) (lf 3424585)) (node (lf 855771900466610318) (lf 5839118407) (lf 139104396091565) (lf 3391859)) (node (lf 127004935774343) (lf 14966972615) (lf 2040040) (lf 131951865233436)))) (node (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 132506252353741) (lf 14020088513050138345532)) (node (node (lf 82209907429036952849072136) (lf 16644866148) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3557187603) (lf 69825364451415) (lf 3424553)) (node (lf 1261025489527685140) (lf 12684992669) (lf 128108608413863) (lf 3178845)) (node (lf 15100813457) (lf 180324605132808) (lf 110621361574202983892762670) (lf 3506559))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 14430134419) (lf 140204511576254)) (node (node (lf 12013723795) (lf 17047576702) (lf 12013723795) (lf 12013723795)) (lf 846776247694688404) (lf 140202699579599) (lf 3375413)) (node (lf 981886983818403986) (lf 2089151) (lf 1080992019110461608) (lf 3375461)) (node (lf 1859747) (lf 5436448837) (lf 62129856716849) (lf 139647641436176))) (node (node (node (lf 22541666164741) (lf 15302418532) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 122060220809414) (lf 3547567)) (node (lf 10537312403) (lf 4228358203) (lf 15101313232) (lf 3211583)) (node (lf 6936696433977169445004) (lf 1728707) (lf 62129722662957) (lf 3244399)) (node (lf 8412490009117514285188) (lf 6376005711) (lf 1007667) (lf 138548666662936))) (node (node (node (lf 95118293049477) (lf 131955757547606) (lf 95118293049477) (lf 95118293049477)) (lf 11879702697) (lf 1126021967331868826) (lf 3293467)) (node (lf 5838659603) (lf 68723570860061) (lf 1603340847750348836) (lf 3162443)) (node (lf 999903581619536014) (lf 6912794631) (lf 130307497500845) (lf 3252619)) (node (lf 26940786663461) (lf 16040714383) (lf 8389615675) (lf 11274616867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cba466c37b08a9 0x135c339c6730f02 0x23462fd8634919f 0xce619c833d0445) (w 0x1d0219ec5dd0c69 0x234e3b487418f16 0x19bc330871108b5 0x21246bc12311ab)) (q (w 0x12fc22f48d987aa 0x23763cb871091b7 0x238622d88df8de6 0x1b4c28c85e3058d) (w 0x1c6432d865d0ea2 0xdec0f5845b0e2e 0x238e3cb86ca8cb7 0x47c16288e58cde))) (q (q (w 0x1e2c3c448e78536 0x1864475c72d11d3 0x121c477c4d711db 0x17c00148f18ace) (w 0x79416148f380ae 0x1aac0e882110666 0x192c323864d0d1e 0x18ca47ac0030c8a)) (q (w 0x17ac31d48f78b16 0x15bc018837291f3 0x181c3118443088a 0x237433748fb8872) (w 0x23fe09188fd88ae 0x177c162490180ce 0x1e6c36989038c6a 0x1c5438c86590cba)))) (q (q (q (w 0x12d425583ba920b 0x24262f28456920f 0x188c485c5eb0889 0x243e14d82c4921b) (w 0x1182488c6050c45 0x1e5c3ca49138212 0x1da248bc787122b 0x170c30c891991d2)) (q (w 0x247606882b29237 0x88a48fc1a11125 0x1452490c3370676 0x1814313492389da) (w 0x249e0d08890924b 0x1a0e36187810d05 0x1c02494c5a904d9 0xb5441b492b8f0a))) (q (q (w 0xc74492492d85b2 0x24c63cb872a925f 0x24d626d89338f2a 0x1dd633087750bcd) (w 0x24de0d084b709c5 0x118249cc7810d85 0x214c49dc4370986 0xcfc31f493d9082)) (q (w 0x1c5a4a0c4c3127f 0x1afa4a1c7510ede 0x24c4388494591c6 0x1cce39a87328e23) (w 0xb9409944d989b2 0x1b0415a413388e6 0xb5c3ee42e58cae 0x1182239c92d0f8e))))) (q (q (q (q (w 0x177431849318962 0x18924a4c455128f 0x1e5c3c3494b8c0a 0x253e0c78176929b) (w 0x94e12b82530585 0xb0a12bc18f02f1 0x1e5c3b349518d96 0x25562b7862a92a7)) (q (w 0x1da232ec65d0d09 0x1ca438346858f16 0x255e10883ab0d5e 0x25224acc0e10029) (w 0x189a1f3c3e707d6 0x195435843eb863a 0x10dc22246b18422 0x256e19f817e9293))) (q (q (w 0x189a4aec5e309f9 0x1824111495f8652 0x244e261891292c3 0x524b1c78b0d81) (w 0x1b1a436c81d10da 0x156431549658e6a 0x25a63cb874a92cf 0x180431a496b8e7e)) (q (w 0x25be4b5851892db 0x8424b8c60708fd 0x254c3ca46af8d5e 0x18dc4a9c5c90f2b) (w 0x68425b895a92e7 0x25d619e845692b7 0xb1a0a9c48b02a5 0x1e324bbc6610d96)))) (q (q (q (w 0x187415989799272 0x25ee068848b060a 0x18724bec7810f19 0x260615c897f92f2) (w 0x18724acc0ef12b1 0x10dc23049838916 0x1b043c5869c930b 0x262623c84c6930f)) (q (w 0x262e0bf817707ee 0xc14245897f0561 0x263e14d82b2931b 0x19663c686590d86) (w 0x1d72361c1fd08e5 0x166c4c8c3ab1256 0x1c563c087149327 0x1bda4cac4550f36))) (q (q (w 0x266639789978f02 0x267626d899b8742 0x1b3a4cfc6050c75 0xb0c367c79b0f02) (w 0x1a43d149a18c6a 0x1aac3bf864a9347 0x8fc2c249a58006 0x88a4d3c5070a16)) (q (w 0x1e0434f49a9864e 0xc544d4469f8ed6 0x26a647684d2862b 0x26ae32b87890c39) (w 0x13744d6c8eb0c39 0x26c614d82b0935f 0x11524d9c5db09f5 0x4e423f49b58936)))))) (q (q (q (q (q (w 0x26e614d82c2936f 0xc5e18b832b0445 0x194a4ddc1c909f9 0x1ccc26946538caa) (w 0xd8c28346558f3e 0x1c6639a8718937b 0x72410249bf8da6 0x270e47584dc9383)) (q (w 0x13724e2c2f9069d 0x26b426b49c78822 0x272e38884d69393 0x7ea28fc51f0bed) (w 0x88a106c25d041a 0x26fc16349cd8c1a 0x3f414d845b139f 0x274e39a86fa93a3))) (q (q (w 0x49433cc65f0cf1 0x275e20b84da93ab 0x2766326864b0005 0xd3a330c66112a1) (w 0x4924a8c26104ba 0xf3c2c348cf919e 0x5ea4edc5d30bae 0x19409149dd826e)) (q (w 0x2786035839e93bf 0x1b52352c65f0d49 0xcbc31946d58cbe 0x279620883a093c7) (w 0x4dc0b249e780d6 0x197e32f86c893d3 0x1372364c9a50421 0x10441cc49a59332)))) (q (q (q (w 0x1aae355821093d7 0x13e24f6c5e30585 0x1c0c1d549ef8bb6 0xc3618682228e07) (w 0x27c619283130445 0x1cc43b6c76f0ed9 0x27d626e85cb13e7 0x27de20889a513c9)) (q (w 0x26da4fcc9990731 0x19c24fdc60b097a 0x1a724fec6c10f16 0x1dbc37c49ff8e82) (w 0xaaa500c6750df3 0x1ec12340c18182 0x281603c81689407 0x281e03580670f51))) (q (q (w 0x2826092867309b9 0x282e326864b11e5 0x48a506c57d0a11 0x19140014a0f91ca) (w 0x4d40bd46458c8e 0x1a863b786a08c8f 0x61426b4a118cea 0x28564e784589427)) (q (w 0x273250bc0fd0536 0x3e409149cd8aae 0x192c47980031433 0x181431e464b8c9a) (w 0x8360dd820c8c9b 0x494479c9fd0569 0x287603081249437 0x111250fc29b058d))))) (q (q (q (q (w 0x27e426d4a21818e 0x1cac26b49f98822 0x28961b8850a9447 0x48a513c5e508b1) (w 0x34c0924a2980d6 0x28b60e482069457 0x2b2517c13502c5 0x1ec0554a3180a6)) (q (w 0xacc2ef861c9467 0x195e32b86c10f12 0x1b0633b89650565 0x136a03fc07f02d1) (w 0x48a4b2c45b0e22 0xdc42254a359402 0x28e6079817e946f 0x20ea51dc06b1459))) (q (q (w 0x1cda51ec8290936 0x1e5c37949d593aa 0x2941e88426947f 0x1e5c34d4a41815a) (w 0x1112365c6cb1487 0x4e40b14a458876 0x292602983a0948f 0x17d2525c55b0c31)) (q (w 0x186a526c2f505e6 0x134a527c5630606 0x1c442694a518816 0xeac495872694a7) (w 0xc6418644a5894a 0x18c43ca85c4861b 0x29562c982731257 0x13824a2c9450565)))) (q (q (q (w 0x12c44c24a578962 0x142c1e9850894b3 0x29761b1844a94b7 0x111a52fc69f0411) (w 0x178c27d4a61886e 0x174a532c2b514c7 0x492533c5d7079e 0x1ac1044a699422)) (q (w 0x29b62f0851494d7 0x10541d04a6f88b2 0x29ce04c817c94e3 0x18c253ac0910159) (w 0x254c3184a778b16 0x29e63c0879a92a7 0x29ee29684f10a49 0x1d0a53ec07b02d1))) (q (q (w 0x29fe30d897d92fa 0x118a540c43f08c5 0x10e409f4a83886e 0x2a1e39a8752950b) (w 0x2a26187831f0445 0x1d2a545c4b70c7d 0x2a1c37d494d929a 0x2a1e1fc85b68df7)) (q (w 0x255a546c23d02d1 0x1462547c5950b2e 0xd744ac4a918bc2 0x2a4e3c0876a92b3) (w 0x255a54ac74f0b8a 0x158c1988333093e 0x18cc31883df0786 0x1d9c3cd85c90b8a))))))) (q (q (q (q (q (q (w 0x1d2c3a787970f02 0x162c2fd81eb0a36 0x2a663b385c8952f 0x156c54aca950a2d) (w 0x1d0a54dc4ed0b16 0x25f427d47438f02 0x25f62b481c50c3e 0x1d3a54ec5590c49)) (q (w 0x17ec4a94a7994f2 0x2a7e38b845492a7 0x241e41f884b120d 0x139a3a8c76f0ea1) (w 0xc1c4be4aa18832 0x290e521874a92fb 0x14a2551c55b0c35 0x162431d4aa586ea))) (q (q (w 0x2aa61cb84fe954f 0x1bda3a2c76f0e89 0xe8c2e586f79526 0x9b2549c069082a) (w 0xdd42924aab8122 0x4dc17b4aad83c6 0x2ac61b184fc955f 0x1892559c13702c5)) (q (w 0xdec43f4ab58ade 0x186448c85ca956f 0x2aee2f4863c9573 0xe8a55ec3630745) (w 0xf3c2744abf882a 0x194e32980029583 0xe8a561c5fb1571 0x162431e4ac580d2)))) (q (q (q (w 0x2b262768516958f 0x1a163c486850b89 0x14623c4c02b02d1 0x18a2565c37b09da) (w 0x1f6a566c5590bf2 0x18f2567c7a304f2 0x9e44614ad1939a 0x9e43db4ad38f7a)) (q (w 0x28fc1cf4ad59152 0x1e043a7474b8e96 0xc8418882228e9f 0x84c10e832c8f03) (w 0x28fe2788520865b 0x188a56bc8df0741 0x17ec3194ad98a02 0x18fc2d489cc95b7))) (q (q (w 0xcbc31f4add8c82 0x2b7e2ef85f9058a 0x18fa570c5e90a19 0x2b8e4e682230682) (w 0x2b96015823d03bd 0x2b9246cc02d11b1 0x6f41554ae58372 0x18462ab86108557)) (q (w 0x16d22dcc5530b71 0xd741c845b58aa6 0x13ce1b084f28723 0xdca1c7c35d071d) (w 0x6ec0fd437386b6 0x16de2a985b683f7 0x16122c1c5510b05 0x15442c345858aa2))))) (q (q (q (q (w 0x77e0dc81de8b0f 0x7820eec1b903b9 0xbcc06041e18372 0xbce2a98a868183) (w 0x15aa2b6c5490ad9 0x6cc0f9456b8a92 0xdae1a9836a83e7 0x16721c2c3550709)) (q (w 0x152c2cf459d8a96 0x166e2a5859a8b3f 0x742277c54d09dd 0x6c40e941d18362) (w 0x23ee1db88fa83a7 0x2a4a1f3c4a107cd 0x152c5474a8784f2 0x23d60d888f4951f))) (q (q (w 0xa328c6510005 0x193c00146498c92 0x193e33380b48007 0x2d2333c6690169) (w 0x1a9c10840b58cd6 0x19ae35482108cd3 0x96a108c6ad0421 0x1ad412d46a78d66)) (q (w 0x1aa636b82e684b7 0xeaa173c6d905cd 0x1c041d546ad8dfe 0x1ad638283aa8d67) (w 0xeaa36bc7070755 0x1c2c1e543ab8e12 0x1b6638683ec8797 0x11d21f6c70f07d9)))) (q (q (q (w 0x1ce427744758e3a 0x1c0639e84ee8dff 0x179a277c73b09dd 0x1df42f347058eee) (w 0x1c263bd85e68e0f 0x193a2f3c7790bcd 0x1e5c36c464f8f2e 0x199e3c586668db3)) (q (w 0x1c12354c78b0d51 0x1dbc35347058f16 0xfb63b783ec8d4f 0x19da331c7350cc5) (w 0x1cd405a46778e6a 0xf2e39a83ca816b 0x1992343c6e50d0d 0x1e0c33446658dca))) (q (q (w 0x1ab63c186ac8cd3 0x19aa324c7850c91 0x1e14359466b8f0a 0x1a463bf86908d67) (w 0x1ba234bc77f0d2d 0x1dfc37746e58efe 0x1bbe3bf86fe8dd3 0x842001c7610005)) (q (w 0x1d8435a42118ec2 0x19fe394867e8d6b 0x1bc2346c7290d19 0x1ca432846f18e52) (w 0x1b5e39486d68ca3 0x1af2340c6e30d01 0xd7c00a46bd8dc6 0xd6e1ad801486bf)))))) (q (q (q (q (q (w 0x521a8c3510029 0xd8400a435d86ba 0xede1db801486c3 0x52371c8270029) (w 0x21c400a46ff90be 0x1c3643480148e17 0x52387c8570029 0x1f3400a471d90c6)) (q (w 0x1cd642d80148e53 0x5239cc83f0029 0x4c1dd40158f5e 0x1cee40483ba8027) (w 0xeea004c0090775 0x205c39d400f801e 0x13ce0df84f28777 0xd42060c1bd0181))) (q (q (w 0x6fc1b04351900e 0x1c060db870086c3 0x1bba277c1b709dd 0x200437141b7836e) (w 0x1bbe40886fe8dc7 0x1c3237fc81f0e15 0x2034387470b9032 0x1c3e409871c8e1b)) (q (w 0x1cd238ec7c50e51 0x201439c4729901e 0x563d380148e6b 0x299239cc3af11f5) (w 0x72427f473b8392 0xa7c14e86c88e7b 0x3c009886c8ec3 0xac23b7c8b70012)))) (q (q (q (w 0x197c3a1877794c6 0x156c30d87930f1a 0x1b5416247798392 0x90c313477b8f42) (w 0xf4c2f5877d8b06 0x1dfe48684450896 0x116c21a837d13b1 0x162c423478388ae)) (q (w 0x1df43114785909a 0x181422183d30efb 0x1a7c2e5478b9222 0x19420b820b0f2f) (w 0x1d1427d47a784f2 0x1de415885db0d8a 0x1de42ef855b0392 0x1ebe2c486328ef3))) (q (q (w 0x1f362f485f90a52 0x279a404c0f308c5 0x176c30c482786ea 0x20fe3a088e909f6) (w 0xe8a42bc4110745 0x8e44b0485b934a 0x1b2242fc62b0c4e 0x18fa0f6c1e703da)) (q (w 0xa0c11148638c0a 0x3d44ec4869851a 0x162c0f5851690e3 0x125c4b648fb89da) (w 0x102420783aa92c3 0x2ce059812e92db 0x18a24d2c6010c61 0x1f415f85830bda))))) (q (q (q (q (w 0x29960b48ae500f6 0x2692549c5eb08c5 0x26962df896d092e 0x25b431986030d61) (w 0x4922dfc9610b7e 0x7ac5644ae7819e 0x2bae1528aae95d3 0x2bb609182c10411)) (q (w 0x2bbe2c484930c75 0x2bc62e4862f09b5 0x181c25d843d136d 0x2bd633c877295e7) (w 0x2bde21f810d0189 0x37606e8135054e 0x207445b88690f75 0x1a9433c8aec95f3))) (q (q (w 0x1b5c3ac856c95db 0x2bf607c865295f7 0x2bfe02f80570ca5 0xb12580c93309ad) (w 0x1ac432982a101ea 0x72c0e281e903ca 0xb12581c20b0412 0x2c1e07a8b058546)) (q (w 0x2bfe5838aff1605 0x1dba581c49709ad 0x18243134b098972 0x2c36045817e9617) (w 0x1124532824511b1 0x2996076862902d2 0x3b40b48ae5057d 0x2c3e19f886295cb)))) (q (q (q (w 0x17b45324b118986 0x120c5814a6595ca 0x2c0e076844495cb 0x47a589c4c308bd) (w 0x1aaa58ac0f50192 0x1462505caed1416 0x3bc1a84b1783d6 0xcfc3204b1981c2)) (q (w 0x61453287f89637 0x1a9457f4b1d8302 0x3e44ec4b1f8daa 0x209e413845e9643) (w 0xeac2498b1f0dfa 0x206c57284db15e2 0x157421b886b116a 0x17242c8889f0b96))) (q (q (w 0x282e1988a0a95e3 0x282c4b08b1f0755 0x1cac33c8915162a 0x164c2c88af10e6e) (w 0x172c2e4855f0aba 0x227c43588b51036 0x136c24988269417 0x1dac3b889970e66)) (q (w 0x10dc58e84111416 0x1fe2413c1fd0b76 0x209c505c4371606 0x1dba413c9251192) (w 0x1184578c4c10976 0x209e41388809647 0x1452592c0c90ca1 0x171a593c4ed0b16)))))))) (q (q (q (q (q (q (q (w 0xc744134b2995ea 0x170c5668630904f 0x177c1614acd8b22 0x2cb60f482c69657) (w 0x292597c33f069d 0x2cce0458b3180f6 0x21c259ac40f09b9 0x31c224487181f2)) (q (w 0x2cde1d1812506c6 0x1ac259cc06b0822 0x16fe4d285bf0662 0x2c5409180cf15f9) (w 0x7a41c249a5824a 0x1be416188fb13ce 0x19bc33a88e312d2 0xa84198806b134a))) (q (q (w 0x1b5c1d586e90d5e 0x136c244849d0e06 0x21ac45a881b09ba 0x8044d24afd95ca) (w 0x19e415083310586 0x25b43d086b10daa 0x2bf413b82730b7e 0x206c13b827315ca)) (q (w 0x2cda100c86b116a 0x16fc57ec43700d6 0x1cbc33c8915132e 0x9dc13987370e56) (w 0x16fe43588b51036 0x299618e81a714c9 0x80644085bf0401 0x1cac36a89151205)))) (q (q (q (w 0x80444f45bf8e6e 0x29943fc831d163a 0x9e43dd8881086e 0x8060fe85bb104e) (w 0x804413c9251191 0x156c27c4201863a 0xd4c1ac885d10de 0x29962fd8aa29207)) (q (w 0x19a4184c6db0611 0x84437042e385c6 0xb8a36dc2df066a 0xb8e31086190a9e) (w 0xdca370c32f069d 0x5a422483d5005a 0x153c30c4b1581da 0x2cde21b8b02963b))) (q (q (w 0xbfc59dc5ff0c39 0x22040c28a0a967b 0x19e44cb8b38967f 0xab417187930f1a) (w 0x9cc44f855b1036 0x2c82171c43704ee 0x1aac09281230192 0x20fc59e82030396)) (q (w 0x1cdc396867911d2 0x22d440d82e3138e 0x227c2ad888110d6 0x9dc1398201118e) (w 0x122c50542e3967e 0x231c44082e31417 0x10444fa42e38402 0x434087886c9643))))) (q (q (q (q (w 0x156c59f8b209673 0xb8c10088c7113e 0x80444088c71416 0x93412786328403) (w 0x1ebe2fc87ae85c7 0x2cba505c0c70249 0x2cac1714b218326 0x1ada595c24d0496)) (q (w 0x13fa59ec27d0cd2 0x1ebc2ea4b3f8046 0xd4c4f047af8c4a 0x153427d4b4186aa) (w 0x93412582c89687 0x2d1e0e58206968b 0x2c725a4c24d0585 0x6745974b1d8a92))) (q (q (w 0xee01d85189697 0x2d36127824b1591 0x2d3e1f183e90a29 0x232a01dc0390075) (w 0x16842eb4b518986 0x2d56035820696a7 0x1c0a59fc1cb167d 0x17b43134b57880a)) (q (w 0x18c25acc31d057e 0x19025adc54f0a96 0xd8c5304b5d8b42 0x2d8627584fa96bf) (w 0x2d0a5b1c06b0741 0x8a430d4b438a92 0x27bc30d4b658ad2 0x2da620283a096cf)))) (q (q (q (w 0x2d925b5c4130745 0x28624d9c5691366 0x841034a1980ae 0x4c00786ee96db) (w 0x28441054b6f8012 0x2d7a5b9c12516e3 0x3b42244b5f818e 0x124c2324b75886e)) (q (w 0x18625bbc0f306ea 0x1d7c2cd4b7989ee 0x2df624e863496f7 0x252a5bfc6030c65) (w 0x2aa5c0c3270aee 0xd3a5c1c093083a 0xcfc0c98add051e 0x1b5c3ac856a970b))) (q (q (w 0x2e1e3b2859a8eb3 0x1c325c4c31b1641 0x21f40098009001e 0x26664cc83a29717) (w 0x2d1c4ec4b8d89b6 0x190a5a3c2c10d56 0x3842224b8f8bd2 0x2e4e21b84669723)) (q (w 0x29824cdc99b09b9 0x1cdc1b186791416 0x2e5626d8b8d1417 0x19e43818b070c95) (w 0x1cdc1b483650daa 0x192e03584dd10b6 0x2e5e59c8af108c9 0x2e262458b890ff1)))))) (q (q (q (q (q (w 0x1d4c201873309b9 0x15042bc8ae90bb2 0x1684305876f1156 0x18fc56e85890b4e) (w 0x20740fe833f0c82 0x9bc44f84931182 0x15e613788c91712 0x8225ccc33915b9)) (q (w 0x22ac0f58ae91486 0x2c6c5cdc5890b42 0x124c035889f0af2 0x15e610088c11192) (w 0x2e642bc8b81118d 0x232445b881d0926 0xe8a2bcc2011182 0x187a5c0c6750df2))) (q (q (w 0x89c11484fb0bb6 0x2e764748741045a 0x2ba420984d90ea5 0xd3c455819d0f76) (w 0x190418c85890b42 0x2e24261833f1732 0x227c45b881d04de 0xce456844d99182)) (q (w 0x110a568c28f050a 0x130c58d4b898bd6 0x1ac44f84d91736 0x24bc46344d99182) (w 0x2204464857909b2 0x64c58a44d98402 0x122c3fc84370636 0xeac5ce86b08af3)))) (q (q (q (w 0xd9439683310666 0x1ac42d84dd0c96 0x2454595827c9733 0x1bd437986d5173a) (w 0xda41cf4b9b8dfa 0x119c4ec8375173f 0x2e8607980f501f2 0x2e744718b4504f9)) (q (w 0x2e7609186710cde 0x7ac27e89ff040d 0xe7c1c289ff89da 0x3e44ec81cb06d2) (w 0x1af45cd8b9d01ea 0x102c38183ab0dd2 0x1af60358b990826 0x13743258aed0e6d))) (q (q (w 0xccc3584aed80d6 0x186457f85690662 0x19d447488e30d42 0x2bfe2fd86710cde) (w 0x1fe421b831b1629 0x67457f89a51733 0x104c20587bb0756 0x125c2bc86bd15da)) (q (w 0x21ac45a881b093a 0x1ac44f82011102 0x69c3dd457989b2 0x2e5418d8b150826) (w 0x1af624587f9086e 0x15a412c8331168d 0x186431888d101ea 0x23a448a8a190246))))) (q (q (q (q (w 0x1cb439586790d4a 0x15e435e84d70e6e 0x21ac45a881b0bf6 0x1364035889f1102) (w 0xb1c15089568af3 0x1be41048ba104ea 0x19bc33a88e30d42 0x122438183ab134a)) (q (w 0x6740f187f90f76 0x16ac1a7826d0326 0x1dbc12482850132 0x182430389210446) (w 0x189c2ba85770bd6 0x22d440d881d0c56 0x1af6035886b116e 0x2ba43748a190709))) (q (q (w 0x18bc381867912d2 0x192c1b287370e56 0x1ac4cd885b09ba 0x22d440d8497093a) (w 0x127424b86bd10d6 0x231c18e849309b2 0x220410088c10af2 0x15dc315464b913e)) (q (w 0x1ba60ce834f1242 0x9bc32584130f76 0x231c18e88b7103a 0x192e10088c10af2) (w 0x21ac45a881b15d9 0x266e24b849d113e 0x2c7c2bb87a10f5d 0x6741a7832f1242)))) (q (q (q (w 0x102c3dd83ab052e 0x192c4cd84030826 0x124c24e84970d7a 0x22dc45a881b103a) (w 0x136444f888110d6 0x23042bc88c7063a 0x64c3fc44d98402 0x248435e834f0906)) (q (w 0x15d43b783db15e2 0x15dc11182850c0e 0x22dc31386090c56 0x81a325c881103a) (w 0x265c57e46bd83d6 0x135439b872f0cf2 0x1eec14b86e88f5f 0x136432587af0826))) (q (q (w 0x20742bc88c7063a 0x2304440889f116e 0x283c16442018402 0xa5c0ce834e89b3) (w 0x2ba41f285188af3 0x18c2325c1eb09da 0x6145cc46e98b12 0x80644082010302)) (q (w 0x23423d7c6090c49 0x241b9499b9602 0x18ec2f48522934b 0x1482507c5310b42) (w 0x168428f863b0bd2 0x1d52507c531141e 0xd0c56e4aed8daa 0x127424b86d695fb))))))) (q (q (q (q (q (q (w 0x127424b870295ff 0x1986330869a9603 0x17da404c3751011 0x130c4394b158a62) (w 0x28465088122963f 0x88a5a3c55b0b95 0xe125ccc28f050a 0xdd423346ed8dda)) (q (w 0x19cc26d4b9b81e6 0x118a5d0c125173b 0x2e960878ba3871a 0x134a100c2cf0401) (w 0x3c38549999332 0x7ea5d3c8b30026 0x2ea6292852104ca 0x16d25d5c55509e5))) (q (q (w 0xbe454e4bad84d2 0x2b240ff85c4953b 0xd7a5d7c76d09f6 0x24cc3184bb1887e) (w 0x17ec3184bb389ae 0x2ede03e8168976b 0x2aa5dcc5751221 0x2925ddc2870122)) (q (w 0xfcc2db4bbd8116 0x2dae0338b6a977f 0x13e25e0c0590245 0xdca5e1c3650ace) (w 0x2d3c26d4bc587a6 0x21c40f882c6969f 0x2f1e35786ab0ca2 0x2f261f083dd0a29)))) (q (q (q (w 0xd4c1cc4b4f969e 0x9c0554bcb86aa 0xf343b74bcd815a 0x2f4621b85f4979f) (w 0x148a5e9c10d0ddd 0xe425eac5210a3e 0x2f6628e8bd787f2 0x6245edc41309b5)) (q (w 0x2b4013808697bb 0x17ec48d40278156 0x17ec4954bdf8b16 0x15bc311492b8b16) (w 0x2f8e2d08ad097c3 0x17625f2c1091261 0x177422b4be78ae2 0x135c388845697d3))) (q (q (w 0x2fae04881768e23 0x14761fc851d0b69 0x118c23083f70721 0x145221fc43f17db) (w 0x18da5f7c58d06f2 0x27cc26e4bf18b16 0x17743884bf38b92 0x2bbc28a4bf59392)) (q (w 0x1882577c37b119a 0x10e422449c39386 0x2a4654888cc97ef 0x2fe62b981d90a11) (w 0x115a5fdc4f10a11 0x13c42834bfd91ba 0x30062ac8bff8a5a 0x2492601c37b08b5))))) (q (q (q (q (w 0x9bc2e24c058646 0x14b42788bd4980f 0x3dc07d86529813 0x302e38183ab0f06) (w 0x16441bb83e70db1 0x14521f3c91511ba 0x303622d86d99286 0x170a4a1c9430a31)) (q (w 0x162c53b87958f2a 0x30461b18442981f 0x2afa609c4370885 0x25a45374c1580ce) (w 0x1bcc1d04a6f91ba 0x306653c8632982f 0x1c4260dc4ed09f5 0x120424a8c1d8866))) (q (q (w 0x271c4758620983f 0x1162610c4870ac2 0xc42224c2381fa 0x6b427140318886) (w 0x309e068811e984b 0xd4258ccb190889 0x11ec01884450172 0x218458b882488f7)) (q (w 0x104443385310a7a 0xd641a983550732 0x3022614c7510df2 0x16a43204c2b8b12) (w 0x1904135817e985b 0xd4c1aa89ea985f 0x17ec49f88729863 0x30d621284e49867)))) (q (q (q (w 0x18ea61bc09902fd 0x10dc4894c398b42 0x30ee25986409227 0x30f6009800906a1) (w 0xd4c4dd4c3f8832 0xc8c3154c4186b2 0xd641aa8b169887 0x311e1918626988b)) (q (w 0x30da61fc41f187d 0x12dc3204c37896a 0x169c26286409893 0x181419086248b4f) (w 0x3ac1a84c4b8afa 0x17e43ba4c4d8172 0x1122627c35906ae 0x64c6268169005a))) (q (q (w 0xc8c1a886270bd6 0x314e20d84e698a3 0xad462ac65f0e91 0x316616c87ca98af) (w 0x4fc17682f50c4d 0x118a176c47b18a2 0x54223dc46107ee 0xaca341c2b30d06)) (q (w 0x316e3ba8c518d7e 0x2e605c80c30889 0xbb262ec69d0415 0x34434140b98172) (w 0x20f2176c29b060a 0x122c09682ed059e 0x1fa442c818510de 0x30a42f342ed98b2)))))) (q (q (q (q (q (w 0x1a0e16c886a8bcf 0x1fa6362874509f9 0x2d0462cc2d71049 0xd5461187170df2) (w 0x1d046204b4186ae 0x8044f0883d0dea 0xd545a082d7104a 0x112c1b8885d06a6)) (q (w 0x1a0c3e58351189a 0x216443580b905da 0x2e443582ed026a 0x1c1414d883c85db) (w 0x2d06481886686a3 0x18fa61fc865187d 0x2f9217ac2f505e2 0x274c4f04be5886e))) (q (q (w 0xb3c1a849e18ea6 0x17ec1ac83570e9a 0xd446228c5886a3 0x313638c870886a3) (w 0xd461a88b1510c1 0x218462cc52d0bed 0x1d3439f8c451206 0x20f414d87050eea)) (q (w 0xd5c16b82cf104a 0x219c43785fb06b2 0x21ac05c886f06a2 0x317e0d584e486a3) (w 0xd641ab829b0e11 0x17dc43547098bf6 0x16842968b4098c3 0x18f42c4851510c2)))) (q (q (q (w 0x1d4416285f9065e 0x1c5c36a87410e0a 0xd5c1aa871b0e26 0xd5407e8c2306b2) (w 0x17e45534b4186ae 0xd544b487750a2a 0x30ca553c35906ae 0x31143a687050bf2)) (q (w 0x1cfc481853b104a 0x12bc1ac8357154e 0xa6c4378b4110aa 0x2522553c7cb107a) (w 0x2a9c4304c33818e 0x14dc2968aa790ce 0x31040e48c5698c7 0x14d429e8aa69883))) (q (q (w 0x318c42e8c41104a 0x31845a088551866 0x1f2c05c883d0536 0xbb41a888730d06) (w 0x2e643582cf10d6 0x1182176c43708bd 0x29321a8c45f009a 0x110c09f836d09e6)) (q (w 0xe24007894901ca 0x2c0858463071a 0x2a9e21b835108f2 0xa6c2fa85f90bcd) (w 0x12c441e80c110b2 0x13cc526813f1606 0x11e4005835906ae 0x219405c843706a2))))) (q (q (q (q (w 0x279c258885889e7 0x2094622875313a6 0x13cc29b853b10ce 0x10dc1a8835510c2) (w 0x219405c8aa70f96 0xe340b8846289e7 0x2e421b835109e6 0x43c1c4846482e3)) (q (w 0x179e21b835089e7 0x16da0b8c1710bed 0x149429081f907fa 0x2c0e0878466954f) (w 0x4fc5a0c19509c5 0x138a17ac2f50016 0xbd423e863f02d6 0x170a05cc4b70172))) (q (q (w 0x104417ac4f911a6 0x17dc296885d0ab6 0x218c320886f0b12 0x283c433835906a6) (w 0x15fc0ee447d867e 0x2e423e885891a7 0xd546148a9e88fb 0x11f424985f706ae)) (q (w 0x5c442a80b910b2 0x11f6384883c8173 0x1ac1cf88df1845 0xb4416988250f96) (w 0xb461a9835706aa 0x17dc39f852d1205 0xd5c43785fb0eea 0x189a384c29b06b2)))) (q (q (q (w 0x197c62782b105f2 0x7244dd87490e7e 0x14d4296882510ba 0xa6c1ac83530bee) (w 0xb46168883d0e12 0x21cc1688b1510cd 0x2e60b888550172 0x17da15dc2bb0a11)) (q (w 0x243422582d18a02 0x15bc2ba83728e13 0x2a7e29e85f6921b 0x18fa614c0670245) (w 0x285a5d6c63b175a 0x20f43e5882503d6 0xd5416782d905ae 0xd546114a1786ae))) (q (q (w 0x285c42a4c4186ae 0x2e605c886102e2 0x119a0b8c18913ad 0x39422243898712) (w 0x313e2f58350942f 0x21aa560cac10c55 0xc6c0b140b98172 0x12dc2724c578356)) (q (w 0x30fe0078c3e98c3 0x1eba61ec00f1879 0x219461f47af8ade 0x219461e4c3f8832) (w 0x318e25a84e6987b 0x11fa632c2450b09 0x1902633c4a90c16 0x30f2634c3f107e6))))))))) (q (q (q (q (q (q (q (q (w 0x17ac3114c6b8956 0xf341e78c6d8886 0x30f421c897098df 0x66c2744c7198de) (w 0x31d60d084e898e7 0x31de2988c4510c1 0x161263cc2d710d5 0x11f44394c7b8486)) (q (w 0x274c21c8c671632 0x2e41a983550736 0x11f663a840300d6 0xe6a58cc43d06a1) (w 0x2c6442a8c2311be 0xd5c1aa806b08fa 0x11f663a840306a6 0x11f623e8c250f95))) (q (q (w 0x31140f1852910c1 0x1bcc35289690412 0x9e4034839d0dfa 0xfcc1f788670f5a) (w 0x11f461e8c3f0836 0x31d4201835306aa 0x218453d890288fb 0x25a41048c4503c6)) (q (w 0x1bd437986a50e82 0x9e4034839d0dfa 0x106c1f788670f5a 0xd4c1aa8c3d187e) (w 0x11fa58cc6130806 0x2e423e85e90bde 0x11f64358c751632 0x29ec29485e90ef9)))) (q (q (q (w 0x82462281e310c2 0x1bf437986a512d2 0x1eb413c8069073a 0x106c1f983ef10ce) (w 0xd4c1aa8c3d187e 0xecc6384b198806 0x21bc63a80b91632 0x31aa05cc86b08fa)) (q (w 0x2e663a80b907e2 0x2e605c8c791049 0x1d4c23ec9d31795 0x2ffc637890290df) (w 0x1d044b48c4510c2 0x1a41ce86f50de6 0xd4c1aa8c79104a 0xf3c1e6840310d6))) (q (q (w 0x10843d6841f10ce 0x216205ccc750172 0x1eb637c80b91862 0xb4c3e58c410401) (w 0x1eb438b80b910b2 0x21be4378c4485a7 0x1044169852d10c2 0x21ba169c0b910b2)) (q (w 0x21be05c88590822 0x21744dd847d0e8d 0x20f443788610a5a 0x10441ac835305a6) (w 0x267a169c0b910b2 0x14544398589163e 0x1d044b48903164e 0xd545e586f50de6))))) (q (q (q (q (w 0x2e442c841106b2 0x14d4430853b10ba 0x2bba23ec2d3104a 0x1d044b489030c0a) (w 0x2f2c43986f50de6 0x218423e8855136a 0xb4c41285350a76 0xd543d687170822)) (q (w 0x2e442c835906ae 0x237c5e540b98bee 0xb4e1ab8411119a 0x252223ec9350c6d) (w 0x1f4057474781ca 0x31da437c4230f5b 0xd5403585f70e96 0x1f2c05c886706a6))) (q (q (w 0x2a7c412435385b2 0x2e605c886706a6 0x21aa1a9c49309b5 0x7f42a040b98172) (w 0x219e1c8845e8e97 0x172a21ec43d08c1 0x242416348738ab2 0x2bae1a08aea9207)) (q (w 0x1194230838d1761 0x2bbe03e816088cb 0xeaa58cc25f0b6d 0x255a58fc3c908d2) (w 0x772593c3310666 0x141c11d8bb18066 0x188c2f485091797 0x1c725ffc56f12aa)))) (q (q (q (w 0x1f64004800f0026 0xbc6178813e9863 0x238c07e89090589 0xba41114c3d91ba) (w 0x189c311824305d3 0x22cc0048ba6987f 0x843298b1e974f 0xac430e82b30c36)) (q (w 0x1d863b082b2963f 0x260a0bcc2f102f1 0x1872178c5fb060a 0x15fc28649838606) (w 0x40459681d08aff 0x1abc35586510d22 0x310611886208d23 0x311613583ff0b69))) (q (q (w 0x258c1818c410561 0x130c3204c4191d2 0x6c40d98b5498cf 0x2ac6558844896ab) (w 0x115a635c49308ad 0x16843264947928e 0x31d6167881a98e3 0x17224ebc18713ad)) (q (w 0x124c3204c778d3e 0x1b3c3194c798b12 0x17ec24d863098fb 0x320636a82c698ff) (w 0x492641c48b09b9 0xfe41c74c858306 0x206a644c523190f 0x16242e14c8b85b2)))))) (q (q (q (q (q (w 0x1ffe16b87fe991b 0x1b44350881b16aa 0x6d40d980fd058e 0x2d520d9cc8b0f86) (w 0xf3c2834b558d42 0x323e21884449917 0x259a648c5a117a9 0x9142c1496785f2)) (q (w 0xbe41584c9387ae 0x325e2f58448992b 0x1a7264cc0c714b9 0xb643e142e585ca) (w 0x326e2d487808f87 0x324264ec3f109d1 0x30cc4054c918a62 0x6c40da82b50366))) (q (q (w 0x1b120d8cc751006 0x1f0c3ff81b116aa 0x17641f985b88363 0x107c2ec41b38ba6) (w 0x197c64a41b58aea 0x4e430885f48f87 0x206a3ffca4d0182 0x1a0c3e541b18362)) (q (w 0x13be1ac84ee8d07 0x1c020dbc359036d 0xf5c632470186b2 0x200e14b8b4a8f97) (w 0x10fa405c1a915dd 0x152457d443f8016 0x26ce11389b29037 0x10b21f3c4a107cd)))) (q (q (q (w 0x2e42216c42f075a 0x14dc5ff442f8876 0xf9e20383e695df 0x26ea540c0b71501) (w 0xc0c59e49bb89da 0x2c9257dc1b105fa 0x257a592c1b1019e 0x268a4afc0ed1216)) (q (w 0x324c0b449a380d6 0x1b225aac62b1697 0x93416f80b10076 0xb1c10282b50562) (w 0x1b54352865f1372 0x1b260d881eb0536 0x1b2410282290561 0x7ac14d86a50cbe))) (q (q (w 0x96433082048d93 0x198657481eb169a 0x8c01d80b10ca1 0x238c15a84fd058e) (w 0x1a7434d89630e82 0x72427680b90536 0xad201dc1b103d6 0xa6c32f86c90036)) (q (w 0xe5427e40b18172 0x81c058c0b10e92 0x7ac28c86af0076 0x72414d866109da) (w 0xe560d88ae90a96 0x81c574854b0161 0x2c627681eb0a32 0x18aa364c1cf0569))))) (q (q (q (q (w 0x23744814b4d87a6 0x3dc22c4b9191c6 0xad25ffc37b086a 0xb8416147e98fd2) (w 0x27b428b42c385be 0x10442ad89c285c3 0x14561bd851493db 0x2dba632c0fd0241)) (q (w 0xc9c3154b6f9136 0x3dc22b43278aee 0x271c41f872c98eb 0x1c9c2514c958ab6) (w 0xdec22c44a38d66 0xd942ae84f88d67 0x2bb416347278bc2 0xa8c1634c9f9596))) (q (q (w 0x89c0e94ca181fe 0x131425e876e83a7 0x32962d786429947 0x139264ecc9d09c5) (w 0x11bc2694ca7883e 0x9542e4446f88d6 0xcfc5454ca98496 0x32ae3a0873a9517)) (q (w 0x170c2e4822d1035 0x32b649a8a769037 0xba2539c34314e5 0x5840b182670482) (w 0x255a12bc17b04ae 0x13f427d83c70abe 0x127c31842678362 0x12844ab42e98c02)))) (q (q (q (w 0x222afc1b1093e 0x135a657c4210836 0x2a5a658c4db0782 0x6c45474a978362) (w 0x7b60d881ec951f 0xa322c1b10c89 0x6c432440038362 0x194e0d886528c93)) (q (w 0x19424ecc1b113b1 0x6c435746518362 0x1ac60d886b08d5f 0x19a2355c1b10d55) (w 0x6c433546698362 0x8460d882108cd7 0x255a3c1c1b10f05 0x6c459e49578362))) (q (q (w 0x1b6e0d886da967b 0x2f1a438c1b110e1 0x6c46054bc78362 0x2c9e0d88b269817) (w 0x2c7a3b0c1b10ec1 0x6c43484b1f8362 0x194434c81f28363 0x1c8e35a87228d23)) (q (w 0x1462659c6510d5d 0x7244144cb586fe 0x19443494cb790ee 0x10444b941d183a2) (w 0x32e620885c892e7 0x4c004800f0e51 0x194c1d54cbb911a 0x32fe0d3834e997b))))))) (q (q (q (q (q (q (w 0x165c1998c7d1371 0x5b40b44c7d83de 0x72415a416d82ce 0x1932661c29b1983) (w 0x90c0b44c9b9936 0x30c5424cc5848a 0x1ab438f848e8187 0xacc01081d0950b)) (q (w 0x8e41a741d18562 0xf7c2e142438486 0x126424a8702998f 0x17a42f882f69993) (w 0x2a960f18aa485ef 0xb12665c33f117d 0x1892666c29b01fa 0x29aa312c5510aae))) (q (q (w 0x15542a98b63154a 0x334617e8956999f 0x82a669c52b0a45 0x13c2904cd58392) (w 0x15542a98cd78a46 0x2c0e1c68b0299b3 0x18ca66dc1eb1371 0x17ec47b4cdd951e)) (q (w 0x14241678bb091ef 0x154410c85370a0e 0x17d210cc8b70aaa 0x10dc4334cdf8556) (w 0x158c4ab48678bce 0x146c5bb863099c3 0x238c4b48915058e 0x7ac14d8a6b0d36)))) (q (q (q (w 0xb641678c311096 0x162c1dc83b50762 0xb1c3658a6a96ef 0x212c07e81eb0536) (w 0xec416c82cf1862 0x2ddc43e83b9076a 0x22dc419826f0bf6 0x86644d82191166)) (q (w 0x15462ab85510c45 0x86445d834b0c49 0x86431e88be8433 0x8661a385530aae) (w 0x198411982fd0d5d 0x25a415884fb0076 0x1a7434d89630e82 0xa6c45d81c9040a))) (q (q (w 0xb3c312884b03d6 0x13b42a3826f0696 0xe5201dc8330432 0x336c15883310466) (w 0x25a447189630536 0x1a743a084fb0d36 0x81410cc4ed0392 0xee01d88b68cc3)) (q (w 0xee01d82d7116d 0x1d0439d8c9909fd 0x156c105869d12c6 0x189442588bb0392) (w 0x2dde137834b059e 0x1dac3528997199d 0x22ca3b5c5cb0ee6 0x14b45b7853116ee))))) (q (q (q (q (w 0x1ac1da83b10772 0xec45385351066 0x82c4c382b096ef 0x832667c1c90536) (w 0x154c5bb852319b2 0xee01d88a70aaa 0x116a5bbc0fd1721 0x156c2e24cd981fa)) (q (w 0x33960e0850899c7 0x339e16385e51845 0xec4618803b116d 0x22da01dc3b9076a) (w 0x141a01dc03b05b2 0x1c121d8c5091762 0x6dc38243b9886a 0x33a6096817a9763))) (q (q (w 0x1432675c37513c9 0x3fc22b4ced86e2 0x33c621b803099df 0x1982679c25912ad) (w 0x2a42330c1eb0392 0x1ac1054a9186f6 0x23744b48a9099eb 0x33de35887649523)) (q (w 0x2b2267cc58f12ad 0xe5267dc9c11486 0xbf40e48c1b12d6 0x25ae2ad87790606) (w 0x1aca67ec96915d1 0x120454746b391ba 0x302c1b483a2951f 0x1e3446e83e7132e)))) (q (q (q (w 0x33fe43285470f0e 0x279a680c5f30889 0x255c1f383770de6 0xb3c425830305fa) (w 0x12042438cff1546 0x151c24d8a551352 0x17ec208855b10ca 0xdcc2214cff80d6)) (q (w 0x22fc665863c9a07 0x145a2a9c5530aae 0x1d043a78c1b03fe 0x25a43a18bae917f) (w 0x13b43c3878d0f1e 0x23342f08514975f 0x1e6c38a874f1837 0x254a665c49b18fe))) (q (q (w 0x126c2694d0584f2 0x1daa684c4111a0f 0x7f427a853f0ab6 0x29bc337476b8b76) (w 0x2414484877a9a17 0x26564ca8a768ef7 0x1e6c2f0874f0a29 0xdec2c58a77132a)) (q (w 0xad464c873c8a2b 0x1d044b181c90ab6 0x34360e482b0932b 0x212c0f582191459) (w 0x229c44d806b059e 0x14f429885371066 0x1f642a985f71166 0x7a41f283849167)))))) (q (q (q (q (q (w 0x1da451683a10b86 0x2654378869d0dea 0xbf418182730d5e 0x1de42ad876b19fe) (w 0x1ac20885511176 0x1f642a985f70a8e 0xa6c16b88331166 0x18921c2c2cf1096)) (q (w 0x23ec45d87550f86 0x72414d855312d6 0xb3c42582d71066 0x20cc4ca86cc8c4b) (w 0xb3c425829b05ae 0x194400b84648de3 0x3cc43e86af0962 0x2c1c66681e903ca))) (q (q (w 0xcbc37889b9058a 0xc143fa81ab069e 0x1de417c82fd0606 0xe1444685511176) (w 0x151c40b8625114e 0x22cc3ec803b10ca 0x212c14d82d71066 0x27544e3403b859e)) (q (w 0xaac05f843e870b 0x22ec665887d17a2 0x155411085570aa2 0x154c459858b059e) (w 0xec44d852d114e 0x2bb428d40bf8bee 0x88607e837b058e 0x88443e84b110cd)))) (q (q (q (w 0x162c0f580bf111a 0xec44d852d114e 0xb5c42588330536 0x154c2fb83b5059e) (w 0xe4201dc8b30fb2 0xb6401d40bf8092 0x88603088708077 0x7721dac8710d55)) (q (w 0xbe41594547805e 0x154e24d8cd88aa3 0x2cf42aac29d0561 0x1654318455795f6) (w 0x26cc6594595893a 0x1bc633487568c4b 0x27623b5c06b0745 0x18623e1c6ab03d2))) (q (q (w 0x25b23ecc5fd08d2 0x135e26b84db0902 0x1fd607b80fb0ca5 0x205e2ff82fd0c35) (w 0x164c355483392ae 0x21962fd8a769097 0x21f62e4822d0b85 0x170a446c48b1425)) (q (w 0xdf44ec489b8792 0x7cc3358694914f 0xee01d88b69167 0xb2245bc0eb146d) (w 0xb40b448bb83c6 0x265619f8c4892d7 0x29dc4eac5db0a2d 0x7ac5484a138b16))))) (q (q (q (q (w 0x2bee12c85c89523 0x35a583c10113b1 0x145a06bc6450cda 0x172a336c25104b2) (w 0x10442694bd18466 0x33fe080865299b3 0x82a687c4b71869 0x1b7c19a4d1180ca)) (q (w 0x1b7e2e188b0866b 0x822689c26f069d 0x5da0e9c20703a6 0x84436e4d15826e) (w 0xc7c56e42118616 0xddc1d5430b970a 0x2b7615086ae8dbb 0x14200dc01b16d9))) (q (q (w 0x1dd25b6c08b00da 0x170a2a7c54f0a9a 0xeaa1eec3dd07ca 0x18d41f28b858c02) (w 0x16942944d178c6e 0xa6c0e188f49a33 0x22c02848f58392 0x14ac2d08a3e80a3)) (q (w 0x347636b84ee9a37 0x1aaa68fc37706f6 0x1552690c27704e6 0x177c30c455585fa) (w 0x70c18082b89a47 0x2d607f80b49a4b 0x334a693c5a10c79 0xe7a669c4f10b42)))) (q (q (q (w 0x146a694c37d00b6 0x9344dc4d2b83d6 0x34be2f485069a5b 0x2c12698c52b0a0d) (w 0x15f40ee4b0581fe 0x34c62788d309a67 0x88a19cc03b0671 0xec49042238076)) (q (w 0x276e01d89da9243 0x27c218bc03b062d 0xec4d349f18076 0xc3601d830c934f) (w 0x1e02544c03b1511 0xec18a47818076 0x2b8e01d8ae2862b 0x217a004c03b0011))) (q (q (w 0xec434485f8076 0x3e01d800e90d3 0x2b42009c03b0025 0xec4d24ad18076) (w 0x2e6601d8b98934b 0x30fa5f1c03b17c5 0xec6574c3f8076 0x95e01d8256995f)) (q (w 0x1dd201dc03b1935 0x2c3c4294c9b8542 0x167c13985ca9a6b 0x17fc64d4d378b86) (w 0x6640d087d09937 0x34ee00487349a73 0x128a184c6690611 0x4c37f44a3964e)))))))) (q (q (q (q (q (q (q (w 0x4c007870e9a7b 0x17a431d4d3f8012 0x6740c987a49a83 0x64c0d087ec8f4b) (w 0x4c0078d3a9a87 0x15602a83a09a77 0x1b8a01bc0370741 0x30b26a2c0090026)) (q (w 0x5e40bf4d478686 0xac204bc107012e 0x3c69e41798bbe 0x5e430e45df8012) (w 0x35261be84589a7b 0x2922617c343185d 0xd0c6524a498806 0x30be6178ae2994b))) (q (q (w 0x13fa6a4c1011a91 0x2440524d4b8ab6 0x353e09b82229a9b 0xc5c0b4816300f6) (w 0x354e11d862a9aa3 0x351212bc13504ad 0x163c2e44d45801e 0x355e12881f29aab)) (q (w 0x95a6accca1160a 0x164c31942578206 0x95e00882569ab7 0x17126aec2310561) (w 0x15bc6974d5f8b26 0x35861e083989a5f 0x14926b1cb99069d 0x359629a8c899912)))) (q (q (q (w 0x215a6b3c2f30a45 0x29e428d4d698046 0x1d443cf8a129ad7 0x211a6b6c7170e32) (w 0x29de53b86311856 0x21b2615c03f0221 0x1dba6b7c103020e 0x2baa6b8c41b0842)) (q (w 0x308a575c223139a 0x3f408f49439286 0x35d625a876e9ae7 0x18ac30385750edd) (w 0x35e60c487ba9aef 0x305a599c06f1665 0x88a6bdc3e706ee 0x27bc5254d7d8afa))) (q (q (w 0x40e08186ee93df 0x35fe28483d30b09 0x1df431183cf18e5 0x360e1bd8c229b03) (w 0x33726afc2e31abd 0xa2c5994cdd964e 0x10241c089649667 0x7bc28b4d858932)) (q (w 0x15846704d878b1e 0x95612a863299c3 0x190a6c4c5271155 0x2e040914d8b8b66) (w 0x363602c8ad69703 0x1dba57ecafd15c5 0x276a6c7c4a90966 0x3646544831f0b52))))) (q (q (q (q (w 0x4826c9c493127d 0x16242934d9580b2 0x36661be8cbc9b2f 0x2b226cdc9fd023d) (w 0x94436d4ac99832 0x33346cec2c71833 0x1bc6378856a9b3f 0x294e2088a531199)) (q (w 0x30062e183631801 0xdec46685db0db1 0x105c26e46d98a2a 0xd044ee4da18312) (w 0x277620f84e88683 0x2d026d1c1a109c5 0x4e40b04da5896e 0x36a61818c189b4f))) (q (q (w 0x365a6d5c6971991 0x1bdc2e14d9786ea 0x36b61f9876e8def 0x217a6d7c38f0a51) (w 0xcbc4e24db184fe 0x8be1178210938b 0x30226d9c4130741 0x1d9c2e14db585e6)) (q (w 0x162c36c4db787ce 0x36e6337811e8db3 0x27ce2e189f309b5 0x2c2374c6e917a9) (w 0x71c47a4dbb92d2 0x273e4e7845691eb 0x36f60f4837d1429 0xe3a0afc02b02bd)))) (q (q (q (w 0x1a455f4dbf8092 0x370e2098ac49b83 0x37162988537112d 0x1d2439f86a51b75) (w 0x36ee27681c909f6 0x18fc6e3cc4b0671 0x173e2e78ad09b93 0x2792568c5af0c79)) (q (w 0xff44314dcb80d2 0x2ea26e6c6050c7a 0x27646904c87990e 0x277e0c489de9b9f) (w 0x217e1a7828310bd 0x1cea5b8cb710241 0xad239dc2b912ce 0x15dc19c4dd191ea))) (q (q (w 0x37564fe81209ba7 0x31c44a5cdd31295 0x375e04a82229ba7 0x376608081e9139d) (w 0x142a4dec5591379 0x1492699c5071a66 0x16bc3264ddb8096 0x25a448a8a129bbb)) (q (w 0x37866b385249bbf 0x1e0419083391bb9 0x378e4908d629bbb 0x2e626d8cdb1069d) (w 0xeec11147af8f5e 0x18245ea85a50b46 0x15d42bb85e90c0e 0x379e2bb82229bcb)))))) (q (q (q (q (q (w 0x1dba143c28714e9 0x58c0b481390106 0xec411a850894eb 0x365e0f18d96846b) (w 0x2fea6f4c6071a89 0x17e43744bfb8a56 0x1da42e246e98bd2 0x37b62da864c9bd7)) (q (w 0x35f26f4cde90ef9 0x15ec3114d7d8c12 0x188c2f483b09bdf 0x336c3678bf08763) (w 0x15e02b812297e3 0x1df269fc4bd1a7d 0x35f4315477d879e 0x37b218bc3170c4e))) (q (q (w 0x1df43114d7d9b9a 0x15f46a98a0c8efb 0x354e11d850c941b 0x2a62098c4710261) (w 0x11c620383e70b22 0x33e254cc3631a65 0x1f41ec4cf98b1a 0x37b60e182b09a67)) (q (w 0x23e2071c0e31409 0x4046de48f98b5a 0x2541358dae940b 0x131453940998132) (w 0x343e0cf8d0e94e7 0x2baa05ac2a30169 0x14c46f249f193e2 0xd661ac8d1e95d7)))) (q (q (q (w 0x338204bc00b012d 0x152c67c4ce18a92 0x266131809899f3 0x3562131c33f0615) (w 0x101c6bd430b8002 0x2c60e480b09a3f 0x99a68bc3551a2d 0x10d405a42679686)) (q (w 0x2cce0c88b32816b 0x25a1acc54d06b1 0x36412b40978766 0x95e5ad8d1681b3) (w 0x31922a6c3231b21 0xfbc2904c6580d6 0x18ac3048de69a2f 0x1a840584d598c4e))) (q (q (w 0x12ac6ba4d7b92d2 0x364657685189aeb 0x167a6d7c9770cdd 0x4e40bd4dbd99ee) (w 0x379e0e382b49bcb 0x3f44a185e31429 0x13141a18d8a9287 0x14b42d68bd49b17)) (q (w 0x162c6954df189e2 0x107c6ba4df386f6 0x37d60cd84e909c6 0x6560ca8d7509c9) (w 0x1b426fbc41b0edd 0x12ac2714df98eda 0x13c45e58bfa9bf7 0xc5458582229797))))) (q (q (q (q (w 0x2c2e2f48626862b 0x286a6fec5f70fb9 0x1cea50dc06b0392 0x1cee0e489630e82) (w 0x1cec31387990dd1 0x23f647e811e9bff 0xa7c07b8d9b0569 0x10d407b88fc9c03)) (q (w 0x235646a811e81ef 0x32aa47ec2e912ad 0x37ae6f58cab92c6 0x2dba701c5f7106d) (w 0x13a464e8c6f1bf6 0x31bc6fd8d449c0b 0x241a703c4e9193a 0x382627484e318de))) (q (q (w 0x2912705c02f0895 0x126c69a4e0d81be 0x19cc08f4d358926 0x38466ee89249c1f) (w 0x384e03584111741 0x382e1b88e0b1449 0x38560bf80910f01 0xdaa70bc285069d)) (q (w 0xf946794e19878a 0x1e4075816899e7 0x3876049817e9c37 0x24c0bf83f10159) (w 0x15ec1b6850c9c3f 0x2bae57586269c43 0x149a711c40d0b85 0xb464b4e25871e)))) (q (q (q (w 0x13c40eb8a249c4f 0x17a40df8c3e9c53 0x38ac6b387cc9c57 0xf2a3e6c32f187e) (w 0x359e2ae8365081a 0x127c219860108e9 0xbec18086ae88eb 0x1b241b4895c8c03)) (q (w 0x1c9c381495d839e 0x38ae22b87830866 0x38b646e849b07ce 0xaca717c3cd06e5) (w 0x10d43484e31853a 0x365e6cb89469c67 0x28ba71ac5531722 0xccc7194a2f81be))) (q (q (w 0x237461e8b9108ae 0x262a719c0fd0172 0x38d271bc04d0092 0x126c07e88dd122a) (w 0x16046fb80ae9c6b 0x189c4908607048a 0x160640e885f0c56 0x37de36a87a10c69)) (q (w 0x1a440be812d0169 0xb1c24989210122 0x1afc36388e31c66 0xc843c085510492) (w 0x20743dd82910b02 0xa6c0fe80b90a22 0x47c0c0812100a6 0x164030806701fa))))))) (q (q (q (q (q (q (w 0x2d616b80fd0242 0xcbc49385511b61 0x19bc4b188e3199a 0x132414d80b50ce2) (w 0x5f205ac2d7103a 0xfcc1f8826d1a9e 0x2ccc4908db08b03 0xc8c70d8a2f10da)) (q (w 0x6140c487f90f76 0x207407e811f0302 0x38ca599c0b51122 0x14bc01e889f0d92) (w 0x237471a8b910aa6 0x2ccc338866f12c6 0x3f428888910936 0x2d605a829b03fa))) (q (q (w 0x207405a8e111191 0xb5c42740b585ae 0x10d46e840b5816a 0x2e424d833108ae) (w 0x2cce14d82c703d2 0x37a26a7c0b505b5 0x14c42748c9d0842 0x60470187a90a5a)) (q (w 0x48408f8c6500ce 0x6847034db181fa 0x1cec0d08e049ba3 0x19c46a78dd118b2) (w 0x353c05a8db1016a 0xcbc6fb8ccc9b63 0xc8c313885f0bf2 0x6040c287a90fca)))) (q (q (q (w 0x3f4090811f00ce 0x38ca6e8c49b1002 0x14b401e882d12ba 0x237471a8b910aa6) (w 0x19c433789630e82 0x3f4288849b1ba2 0x3744708883a9ba3 0x2a626e8c8011056)) (q (w 0xfe41c7839f000a 0x14b453d852306ea 0x2cca54cc88709e2 0x23126f4c49b16b6) (w 0x228c58a8a7b19d6 0x22643c186aa99d7 0x29ec16f81c3038e 0x116c1ba82b3056a))) (q (q (w 0x37a467588630926 0xcbc0f182511532 0x1be46608ccd058e 0x258c47188dd122a) (w 0x1ac338866f0cea 0x2e42268dd118ca 0x353c14d80b501fa 0x6847044a999b62)) (q (w 0x215c1b48e2c99d7 0x2e471a8531109a 0x384a6a7c84901fa 0x31c43f3884d030a) (w 0x21146a78853180a 0xcbc0f1837514f6 0x34d461e8b9108b6 0x237437c8ceb1086))))) (q (q (q (q (w 0x19c433786750e82 0x213c4118c6500d6 0x2d607e80b51532 0x1f7254cc03d08b5) (w 0x31bc6184ceb816a 0x34e46fd8c9d09d2 0x194c12b4c318992 0x23741b2836908aa)) (q (w 0xad43e986bf0fd2 0x37642c488f51812 0x18dc58285db0c06 0x1f5c05c8635067a) (w 0x1f4a582c49b0536 0x353e6608d3598b2 0x38b42f083690fd1 0x1afc46e849b08ae))) (q (q (w 0x27626d8c6c50e8a 0x27045168d2100c6 0x36c408080ff0582 0x1b14350829b0172) (w 0x2f526d8c1c90662 0x15642d284fb09d6 0x7246ff86230f02 0x1f6c29886e90a62)) (q (w 0x1d143eb87c51b62 0xb5c3e38d4f0d8a 0x206a275c29b0936 0x10441f38d091136) (w 0x2c542c487db05d2 0x2e430987d31812 0x1ccc362876d0d7e 0xb5c3e38d4f0d8e)))) (q (q (q (w 0xa6c6758c310fa2 0x2c12174c0b50f92 0x1afc17488e309d6 0x30c43e8829b1a9e) (w 0x33ac3e482d70f8e 0x28341d842e9816a 0x1f6c20885c30ab2 0x14b46048b150b12)) (q (w 0x1db466087d309e2 0xba43d0879d0cbe 0x1f2414d82d70f8e 0x2d46758c310fa2) (w 0xba470887e085d3 0xdca05ac0b50f8a 0x1fe2174c42b195e 0x7243bb43b181a2))) (q (q (w 0x3c009835a89d7 0x1ba61b8836d0776 0x2694009835f0891 0x1dde1dd800f0012) (w 0xe8c1d083651b31 0xd541ab84549137 0x1e0c1f28b7a86ab 0x189a1abc45b128e)) (q (w 0x1fe44d2c3231216 0x2c16373836a941b 0x1cda5bdcc8f08ad 0x3ec02b46658cca) (w 0x115c12c833c80af 0x26da1abc357128e 0x70c0d849b78872 0xf42a941b18392)))))) (q (q (q (q (q (w 0x3f446e8b911c66 0x3445064c318936 0x38ca506c0b5018e 0x237407e8b911532) (w 0x2836506884e9533 0x1dfa511c49b1445 0x2bac6214c8f98b2 0x31c6478a0c99d7)) (q (w 0x24541ab4d4f816a 0xc8c675435791ba 0x283458a8d4e99d7 0x323e58a8c8e941b) (w 0x19bc0914d4f818e 0x2c544264d9986ae 0x2e414d81b09b63 0x37465ce81228363))) (q (q (w 0xdcc0168029014d 0x15620a80548053 0x127c6ecc43308ad 0x35e34180d69bd3) (w 0x172c2e485651095 0x15963818d21081a 0x3542425c43519dd 0x2b945ab4cef8322)) (q (w 0x1f725abccb109b6 0x353c05a4cb1941a 0x7944dc40b59962 0x2340524cb18666) (w 0xf341f9800e811b 0x2cb60808b2c9a9f 0x110a6a8c4750ac9 0xeec6ffc35f06b6)))) (q (q (q (w 0x380e00780090026 0x13a464e8739083e 0x2e1a0cdc19b1c0b 0x15dc6f14b878d62) (w 0x378e313862b0c12 0x33606680d50ca1 0x360463785eb1a05 0x39c094852d09d2)) (q (w 0x4a658a8c8f0bee 0x3432066c0cd0c01 0xb643f04d818536 0xe564b483949c0f) (w 0x110a704c81d1c21 0x15ec4884e338872 0x1b6a71dcca31c73 0xacc6668d870602))) (q (q (w 0x19bc4b188e312d2 0x3f414d811f0ce2 0x47a71ec4ed01a2 0xa6c0f58e3f9b5e) (w 0x1d440584e4181fa 0x390e36886a10163 0x263a6e9cddd1ba5 0x24a26eec11f13fa)) (q (w 0xfdc1c749298122 0x340dd81bf0a52 0x1b06360811e9c8b 0xa6c07e818501a2) (w 0x5dc23c813e9c8f 0x36c1ad809502fe 0x2562218031088a 0x116a16dc2ad05b5))))) (q (q (q (q (w 0x391c3ee4ad795ae 0x2f2a16ac2d51c93 0x226a5e5c56f0a56 0x13541b483770906) (w 0x1a42098dc30742 0x254061817689ab 0x9b40f182c701e6 0x1eec0c384d4812b)) (q (w 0x1ccc42580950122 0x1b1c47188dd0df2 0x227c68686bf0d8a 0x39240cc829b1796) (w 0x169449082d5106e 0xc443c087f91732 0xab417c83230642 0x126c40e88b510d6))) (q (q (w 0x64c6f140959192 0x3440c28e4085ab 0x370e20987b69797 0x374c2d08e451871) (w 0x17845584dd38c0a 0x26240bf4ab18862 0x26260488e1f02ee 0xc9c5858d190629)) (q (w 0x3f44ef4d19863a 0x391633c89de9c83 0xfaa724c0670f75 0x34626bbc31d1aee) (w 0x48c3378b9103c6 0x3f420e83ef1346 0x1cdc21a84d49a33 0x19d433c89010df2)))) (q (q (q (w 0x1ac2bc81230f76 0x15bc2bb889f1242 0x207445a886b0baa 0xce401d44d5830a) (w 0x10e42fa403b8642 0x252e01d894a9203 0x392e3f28e470f8d 0x3c1af80f10891)) (q (w 0x1ba41dd80130012 0x2ec1554e4d8af6 0x110a727c5f50892 0x39463118031178a) (w 0x30c2729c5e51369 0x30f43648251178e 0x19bc4b188e31722 0x3f407b811f0ce2))) (q (q (w 0x3440c2830105f6 0x1f9441687c71c96 0x113441d8a3d1062 0x276207bc0b90536) (w 0xcc43558b3d00ba 0x32845968cb1045a 0x390c6dd89b9040e 0xa6c0f582190cc2)) (q (w 0x2d8202ec1c90172 0x174c5ea87450ab2 0xd2c15885a50d8a 0xc0629882f90f02) (w 0x1743ea85311bf9 0x16ec3eb87e10fa6 0x1b4410c80b080bb 0x2f2c16387fd0fde)))))))))) (q (q (q (q (q (q (w 0x2c607e829b03d6 0x3440c28d9b1981 0x2f2e44b87f116c3 0x1f8c1808aeb0c55) (w 0x30f2180c1c916c2 0x258c47188dd1666 0x47c575c6710cde 0x1fbc24d80d1030a)) (q (w 0x2f2c18088a31132 0x3dc02e80fd0162 0x36ec409405d8536 0x378c2ac88011022) (w 0x33ac0c983231886 0x14dc2fb405d80ba 0x2c416c805c8163 0x36ec54e8d0c80bb))) (q (q (w 0x290c51640f78536 0x2e446dc43019596 0x28d651a83a09487 0x285416385e11b21) (w 0x126c5758c64942b 0x61471e4a9d81fa 0x250c2f28a1495d7 0x2cce00980f09287)) (q (w 0x2cca618c3630e79 0x1ce420f87770012 0xc8c1a684e9193a 0x151c2244b338336) (w 0x12a461c45478a1a 0x2b2e0f58aca99d7 0x364640e89271bc5 0x366e0e5836909f9)))) (q (q (q (w 0xb526acc7811ab1 0xcfc2d342d58646 0x37f607e8ddc9b73 0x340a71ec1831851) (w 0x162460d4e4b8062 0x250e07e89429837 0xdec4a14e5583d6 0x1b40464e5783d6)) (q (w 0xe2c294408d876e 0x32f21dbc5b103f2 0x2dc0784e598866 0xd3c58c85229cb7) (w 0x25164a28ccc9633 0xb12479c8f318c9 0x17a415d4e5d964e 0x15bc5f0895515de))) (q (q (w 0x17ac72542bb8a6e 0x18ac31385751cbf 0xd342744b339666 0x398e313877d1cc3) (w 0x110c6378e611699 0x2ccc73185eb1c96 0x189c5e28b889667 0xaf40778e4b8c56)) (q (w 0x1df46378e5e9cc3 0x181c56c8e328efb 0x189c2808b8895b3 0x39346364e5f8c56) (w 0xeec1af4c6d8dd2 0x17ac6f7800f1cc7 0x31b42218e0d116e 0x397c2fb4c6d8dd2))))) (q (q (q (q (w 0x9e40328c5c9bdf 0x1d5432f80f698bb 0x318e20c8c6281ef 0xc5272fc0c70241) (w 0x1240bf4327864e 0x31e61978c788093 0xeaa69fc4c51a7d 0x1f52732c40b080a)) (q (w 0x1372733c7f1030a 0x9a734c40b0912 0x35ca735c0ab0482 0x177436c4d73830a) (w 0x2e2431345158a2a 0x1b8613786e08db3 0x23f25c4c1eb1bbd 0x34342ae85bd053a))) (q (q (w 0x13ae13b827309d6 0x2d2c31485eb142d 0x16f619180e5034a 0xae2248c7230921) (w 0x2762391c14d0296 0xda442b48fd965a 0x17c3fa4b4b80c6 0xd544258cfe9bbf)) (q (w 0x122424183ab1c5a 0xd5468483e71696 0x2d6e48a8b5b11ba 0x166a573c05f15cd) (w 0x112a2cdc63104b2 0x13c42a14cff81ca 0x15640e0850d0a1e 0x2b142e5820b06c6)))) (q (q (q (w 0xaca562c27900d2 0x3544ae4e6d8c02 0x38ae1bb8e2a92bb 0x1b7a583c0ff160d) (w 0xdaa36fc5490a96 0x7e1d08399003e 0x194a613c0fd184d 0x1f52737c0d30196)) (q (w 0xf342834e71816a 0xcf44da4e73879e 0x151e6a98546867b 0x2e7a4dac43913f5) (w 0x10d463a49fb80c2 0x29bc317845a973f 0x9e46884c7591ba 0xffc1fe817c9a23))) (q (q (w 0x4fc0f1832f0a52 0xa9c15282c7058a 0xe3a09fc2990be2 0x354e2908523009e) (w 0x1122715ce2b08b5 0x8fc2f58583169a 0xc745ac83eb0c56 0xedc19d8b188b07)) (q (w 0x28743284b1992a2 0x8741934a1d964a 0x141415f421d843e 0x2d660ed8cec8a0b) (w 0x227c4558dbb109d 0x332676c2d9106e 0x27046608d0d049a 0x1a9432f805b19b6)))))) (q (q (q (q (w 0x1d5418087f90daa 0x2b2c0f5829b1886 0x227c41b88ab109e 0x3de07b8aca80b7) (w 0x44c34185f700b5 0x16e67685490ab2 0x33b666080cd1a19 0x28f441a85151075)) (q (w 0x28f6226882b105e 0x16e02d82d90a81 0x252c73ac4930c7d 0x614068883511aa) (w 0x181460287e515d6 0x3f440088310c5a 0x252c02e8a3c9297 0x20bc41687c706f6))) (q (q (w 0x252e02d882b106e 0x3de72b80f70fa5 0x1f5460280fd1795 0xa6c30280f71112) (w 0x145402e87da81ef 0x1f743e887e10936 0x31c3bf4a3d9cae 0x22bc3ea8a9d00ba)) (q (w 0x28f44558889114a 0x17602d894b01ee 0x3de3e48e571045 0x16e02d805d108e) (w 0x1ada02ec49b0a29 0x1bcc1cf494b8cd2 0x2bae02e87da947b 0x16a5e5c77d18e5)))) (q (q (q (w 0xb343ee405b9666 0x39de02d82cf00b6 0x39dc1bd8e55106d 0x16a73bc05b059e) (w 0x16e73b88ab059e 0x382404a81991bc5 0x16c42780b5103a 0x33c1378b72812b)) (q (w 0x34646cc84d50396 0x1f74035818501fa 0x23242d1849b059a 0x113418e8dd31aee) (w 0x227c40e886b0a22 0x257c3fc85bb106e 0x2d204ac05b012a 0x136a26ac95f0b7a))) (q (w 0x126c2088d090e46 0x237448a833c8b7b 0x149c1ba85bd0e56 0x1a9432f89c103c6) (w 0x126c4b985890392 0x67b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(13,1333088032240345093),(15,12102523333613684621382),(19,515044718053547161499015979150),(20,68916446482411162749247630),(24,1720453),(27,1477224662940442631),(29,1148557009375174818),(36,8191250689517230932103),(40,7305658333200229924999),(42,1477242804882251783),(43,10330568516987066195975),(45,1139537164864127063),(46,572019281996030039),(63,6936754982421794029701),(70,36391186522030295863961056291794813060),(74,76473708761178721034707031),(75,8191286701821307068551),(76,1040455773099253903),(88,16712081637),(89,1270064574820999191),(90,1139537711398584407),(92,67),(95,126457663250575),(96,12081062043),(97,116010960257179),(102,262463237855265752723526688774),(107,1033125766064871882756),(108,999887088743817363),(110,118209647976595),(113,6936696433977102311557),(123,6641584554842633461812),(129,8412404431376664789092),(148,1139547610426384537),(152,1270067325613342747),(153,155039394127890),(159,51512270613088359956207215455285510166),(169,703187724824897537175839735820),(175,56825601668094157741260933),(182,1004406081533935756),(184,12987016787982039588881),(188,1387176309222187044),(202,1117016416606322845),(205,139104395993241),(216,51509734987502575367690101888523583492),(217,76775681939149551442460846),(218,9335137996365679403184),(219,218259904036963),(232,51177306242105847302383458256748167174),(233,732948758531360015135107252228),(238,810742502202318980),(239,1026915284316102788),(240,1026919682362613892),(246,2150190453584585897409895756611588),(249,10847144907794660253702),(253,95668787273862),(256,8412530502476195242009),(262,11879637126),(264,37480611392548597035008028),(268,10957937993567776972841),(270,139104395681973),(272,1787965337627713545),(273,102266259734690),(279,37480611392548597034950684),(282,71335183677961894102442152),(289,130304879992992),(297,170427658133519),(298,14093884496541143916583),(299,123324527485173324740878398),(301,129359121261711106125381646),(305,1148550411030118557),(307,59152937974807478921969944492704645156),(323,8892267488468502978696),(341,102266662445202),(349,1139547611097505960),(353,170428396429350),(360,136905104335045),(361,4169428084752600719427),(362,139104395477149),(365,136350717378613),(368,13209264933140576059430),(369,1720444884831576111),(370,1337598229742911508),(371,126941712344346214680379418),(372,594280135930717298615394074821),(374,14899929286),(376,14020097521897922011165),(377,1144046262788087982),(378,34156213174253781957345348),(379,1022421581635739802),(384,31133566489221897969254408),(388,32038784983802034472189980),(389,11438305440071300743187),(390,103915996954786),(394,1139510223205400738),(395,1139536611484385437),(403,1139543209024012450),(406,1135011022027219100),(410,1765480327390117934),(412,140200551743650),(414,39554475261152600597714243128580064730878289715229),(416,9408839379524223475862),(424,122060220809351),(425,1585389670891126816),(426,188022797295683),(427,8376949636931804880066890956980228),(428,3689794720588882346055),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(437,1459221259950268420),(441,125358017388676),(450,34155733486812333420478472),(452,8191322758109539254407),(455,117661570228358),(456,126457663250566),(458,124825391359385098214801449),(469,15053020595190753755202),(472,1116978473051824149),(474,262463237744553761984097738756),(475,1040455772629491847),(476,15385134050510213890067),(477,119860593524899),(485,129661279064764051601522700),(494,1657386792527716423),(499,1860056472676393039),(501,16980590773),(502,128452427041132916653998094),(534,131956429430928),(535,1482899),(542,122060489285782),(543,126458266828947),(562,8523395679379461947524),(567,1585320401255948368),(568,572019280922140720),(569,327704),(570,15495837029652341907482),(573,118211594543254),(574,38387453493361538668937248),(584,307041169708493860410606764060),(593,2150173131189928839054456693186604),(594,311992929939422362203222278210),(618,9335133492216497152087),(619,8276094665860639745236720700375072),(620,2287567419519688425480),(629,285878858081645571737486952815558175745989177428549673),(631,222108194734179),(633,122060220784775),(642,71637304308265030409142420),(650,572019281996005463),(654,1080995317846433966),(655,136904701436071),(675,584376917884746612275928268968),(678,631422266376491896438263136413),(679,227056332455986),(680,1387212592636117012),(681,12618144956902162350105),(682,1387177408666705956),(683,51177813416250324855320107964411707408),(687,2576128491667288936085707345477676),(690,65804250032558405567460275649184743465),(693,13429734148748914294828),(694,13429788191944442740780),(700,132503903371409),(703,8449626711987856973988),(704,34730280319139297086324912641604296846),(705,1139542662422372500),(706,1135039063399170220),(707,1135037413527748780),(714,14093884496543895789647),(717,7748786679091591283086777245089855),(718,13503584177088541343790),(719,13503584176538181550126),(723,140203907473598),(730,1080995317645164718),(731,1144046262788145326),(732,1144045712428351662),(734,7140170789937151957300901136597021),(735,1589840493758890006),(743,1148550411768438946),(751,1135026966690889852),(755,14899929223),(768,14905446626656480772125),(776,1144052860663316666),(786,4237626170582651432904893260144566382616428548),(802,1751936540138848260),(803,8191210140627708854419),(804,1769950938648330244),(805,1612345298226110505),(806,140204713033918),(807,124824616366432827151122451),(808,1823994134176776196),(809,1842008532686258180),(810,1724931989905834064),(811,15385147558008749203476),(812,209460992057364),(813,463922444504473622),(814,3514653),(815,3547445),(816,4685936921012739637289),(817,3514641),(818,2892049),(819,126033542186047456325828627),(820,1751958533056086060),(821,1769972931565568044),(822,1612345298024652847),(825,2892057),(827,3514649),(828,3547417),(831,3318043),(832,3350811),(833,548888),(834,1715933587817988144),(835,3547421),(838,3318049),(840,252559716987521837668862312452),(843,3252519),(847,3023145),(848,3481897),(850,3547433),(851,128452426897000134244352014),(852,126035017979635242799349786),(853,1783483730447679532),(854,14352044320389790793794),(855,1819512527466643500),(856,1842030525603495980),(857,1860043276791988246),(858,14794766178158820032578),(862,1333122117302255624),(864,18135842874288826065534996),(865,1384472),(868,11363649242107861958661),(869,2548009),(871,3137847),(874,3547447),(875,14942340130748496445506),(876,16980148412),(877,4649056922774018572332),(878,123314344715807602564980802),(879,202326246514768),(880,103364830945329),(881,756685010740740136),(882,3252549),(884,125908712800453),(886,14462706768234515324934),(887,1026900988382969956),(888,277331515939669825596911108140),(891,1481746407194722384),(892,3481929),(893,2941257),(895,1134987379439861884),(896,224307217989731),(897,14610298737421724516418),(898,1878068121400131634),(899,1945622115810689074),(900,139104932896916),(901,1080944183911415920),(902,963850593599782998),(903,1035908187637710950),(904,29319919527919614859411478),(906,3449175),(908,3514711),(910,684627416702812184),(915,1603343596529541197),(916,1008886589873487968),(921,3514721),(922,810728206269186100),(924,16980517083),(925,15385724023708385091604),(926,13134568224770857803817),(928,3416421),(929,3449189),(930,3481957),(931,14429692057),(933,1117020816129425449),(935,3449191),(936,3481959),(940,2271899778577775274351287710793772),(944,51177427936563469212387987540404125700),(949,1477224662806372377),(950,3481969),(951,136354073264332),(954,1860053722890649650),(955,1026940575633997972),(956,4612194980714644938793),(957,14130777969297078075414),(958,139104328909009),(959,139104328908948),(960,139100905914530),(961,119998505593084561080893444),(962,8855473082259450224692),(964,6936718953624775065733),(965,1148557009308385490),(970,1724940787072729168),(971,1337631218984419376),(978,10804756496),(979,34156139337704901708029969),(982,62871706577752443885592712),(983,9335137994713928704162),(993,2150098843603384418182525842767876),(997,138554573168781),(998,519993664776104054319951489514255309619327),(1004,1711436585126060123),(1012,30528992813381748808515604),(1018,15089828501747556081668),(1023,76776087722471078795387035),(1025,140203907317905),(1028,118211593429015),(1029,8301958157414907936913),(1035,1711436585125765173),(1037,61147003104704680988997221355635703874),(1043,139104865452158),(1049,517249969098023311461261407400700556984364),(1055,15385147566807594008612),(1061,188022797295635),(1067,1477242806694608904),(1069,3579082725450399875080),(1071,9334908288591199469713),(1073,140204712902846),(1074,14093884498193834369118),(1075,126458737123534),(1076,102266460979345),(1078,136349240836228),(1079,72845344589573134576918664),(1080,1787965337627713540),(1081,1657454962584191024),(1086,1657386792661942317),(1094,12987070831177568067609),(1101,446468079719961639672241948649216935002116),(1107,14647106646730057334788),(1113,262474118076930293647676858374),(1115,15369216133),(1117,170435509993494),(1119,8539926918379562255679575762018345),(1126,1540287703718486098),(1127,29319919527889374464344072),(1128,1720444885033271358),(1129,71637304344289428509073540),(1130,28412966809682178847457300),(1131,28412966809682178847457288),(1132,108313439240333),(1133,1148536116574019782),(1134,3383639),(1135,2810185),(1136,1481735960290443286),(1137,3383607),(1138,2547993),(1139,2287634973514098982932),(1140,3416445),(1141,3121505),(1142,1589839396126687324),(1143,37783433354953239219109920),(1144,37783433323428041827393568),(1145,26296092156692521535348756),(1146,51510160965148391581751650419803832326),(1147,14093884498193834369086),(1148,1148544913472381135),(1149,13208440776058035019817),(1150,983018086153642805922355101700),(1151,28412966863725374375903240),(1152,137454121869490),(1153,12618969113984703447062),(1154,1544804497485185046),(1155,1013432525396541492),(1156,1540282755446104086),(1157,2056340),(1158,1139543212782297220),(1159,170428463489046),(1160,17114833132),(1161,17114521753),(1162,3383679),(1163,3137917),(1164,3121521),(1165,37783433377478385121067088),(1166,11363464594523139842073),(1167,138549270642784),(1168,12819202210),(1169,1612349146651205702),(1170,17114833084),(1171,16644317280),(1172,77077913186856835860447377),(1173,38388006967749042118574128),(1174,1253416),(1175,17114833077),(1176,123709488251030),(1177,3137889),(1178,1724931989905735712),(1179,2089185),(1180,3449141),(1181,17114521750),(1182,810730404755193908),(1183,17114808542),(1184,17114808535),(1185,463918595072901145),(1186,26296424243128442590273556),(1187,115465033918161135642271766),(1188,1761428),(1189,1373656164356964396),(1190,3121511),(1191,7010469897823791005838),(1192,103365838430368),(1193,38388006967750141026107440),(1194,139104396026044),(1195,262470492037476332793191841836),(1196,896315842521899142),(1197,140202833264782),(1198,13135468944695325073413),(1199,16980025501),(1200,1720444883154198590),(1201,3416373),(1202,29319919505397767626555414),(1203,16979435581),(1204,3383655),(1205,7268863929742976516229),(1206,123314603042287727034376258),(1207,1607841698397339686),(1208,1139532766213980314),(1209,38387564232374426289029168),(1210,115465033918152339079282710),(1211,227052506890262),(1212,3121461),(1213,37783433305389451108917273),(1214,309521885785527021147976441885),(1215,1391681012522254396),(1216,37783433282875301464145940),(1217,14020088513049064284205),(1218,14899929238),(1219,2531625),(1220,42207532655818064223487422742362464392),(1221,628941247698974383220416757902),(1222,37783433305389451108974621),(1223,169328817643540),(1224,13540387581146570522690),(1225,2271904730338006202848682145497134),(1226,17114710241),(1227,3449161),(1228,3579091739247529984008),(1229,38388006895683750760792096),(1230,3579091732649788833800),(1231,140204713033950),(1232,4686022485557972975654),(1233,83572547723273),(1234,16979828884),(1235,76171182117838041390874820),(1236,37783433354953239219109968),(1237,1878069772278267964),(1238,1589839396126556220),(1239,37783433305410893599178784),(1240,169328817643556),(1241,14021128846212858257453),(1242,17114554525),(1243,137453853434013),(1244,170428463489062),(1245,13134545706772720951337),(1246,1044961022798831685),(1247,2810167),(1248,10920927384338698674214),(1249,37782916796576829731733536),(1250,96767761178685),(1251,1585329197751697440),(1252,37783433305411993916112928),(1253,1544788004811014176),(1254,1148555905367113890),(1255,3468379744108309430294),(1256,3468379737511440990233),(1257,3514697),(1258,1612356293946564646),(1259,12987016787982039621649),(1260,1787965337157812228),(1261,76171219038349435975631020),(1262,132506252320928),(1263,10330613552982870114321),(1264,1616830753696718873),(1265,1720480069539807342),(1266,1477242806694625288),(1267,12101573072442370629657),(1268,846779545021554828),(1269,1477242806694625348),(1270,37783101282034714921107488),(1271,940942028867029695485570678852),(1272,9408654724793481052317),(1273,34156213174251582665654304),(1274,34156139337732942207516704),(1275,4169401060404446363656),(1276,4169401061503958286368),(1277,1477236207812550661),(1278,2531609),(1279,3800484180132679155720),(1280,2695449),(1281,71333560125763489279221905),(1282,391858250913751047),(1283,92368640614409),(1284,29319845686869884097691656),(1285,13024369627894126944264),(1286,9335092931777203462169),(1287,1148554810352263390),(1288,1337586683192983560),(1289,115465624213973144219402278),(1290,3800421130838011592726),(1291,14094147737),(1292,1261030437799796743),(1293,30527332525343723378384916),(1294,1002816059063645395572853194758),(1295,170427859386390),(1296,1720341),(1297,15200689127221835259936),(1298,1044961022799282309),(1299,1540278906014556182),(1300,1261030437799796758),(1301,10330415389651463372805),(1302,10920927384338228887560),(1303,103364831715475),(1304,7674638256168252850185),(1305,62870636653085369849487502),(1306,2951794321361308139528),(1307,15369142405),(1308,999903581619470359),(1309,10920927384338228887577),(1310,226504093499400),(1311,1071984270167023814),(1312,594278926303732231058777817224),(1313,28412966665566990771601428),(1314,1212563),(1315,986391683225854100),(1316,180333933830214),(1317,14020088513050473963612),(1318,124258908332187),(1319,14020088513050473570349),(1320,1585320401457348685),(1321,34155954870293305429254226),(1322,38387896287284599256899625),(1323,123709488234656),(1324,15101255830),(1325,1044961022799618212),(1326,1212485),(1327,1661854653530554376),(1328,14430011540),(1329,1603340847750209572),(1330,14020097521898996146236),(1331,1085498367650930864),(1332,1337586683192967176),(1333,1333091880732508185),(1334,1612349146651058246),(1335,15237506057473788264470),(1336,1477242804882251784),(1337,1148531716178313370),(1338,74961001721437225607209108),(1339,7748497031952146794153035915051060),(1340,3137895),(1341,1121523316177813670),(1342,6936754982421794029713),(1343,1607853794636169276),(1344,118210788761747),(1345,14430027926),(1346,262472305979671133941301526556),(1347,508966136084504593),(1348,103915527094429),(1349,17114808545),(1350,6936754985170774499476),(1351,21104030009139818081447655068085469228),(1352,1860043277261791273),(1353,138003139313814),(1354,34156213174254881468710950),(1355,21104030014092485154287791127778426921),(1356,1022576859608056048776135254020),(1357,38388006967746293204910118),(1358,314468810091766570104551317524),(1359,16712081577),(1360,1085491220154278048),(1361,14020088513050473963580),(1362,1071983720074371111),(1363,628946084066479763374172848263),(1364,13134568224771730079753),(1365,8781505959783715618961),(1366,1044962122310148135),(1367,9224227824150620029085),(1368,1603362837983027236),(1369,846779545021554836),(1370,1139548160853319868),(1371,1080981565830127687),(1372,37783433377477284535599152),(1373,140203706310846),(1374,180333128056840),(1375,1477242804748034056),(1376,1139534414541717664),(1377,38388006967749041380261936),(1378,500950148459655933253255014664145278935057),(1379,140204511314031),(1380,38387896273771052065603622),(1381,1612345298226176041),(1382,7748791668935346780246467230171215),(1383,8855121781692070961176),(1384,1148555359436652719),(1385,9298239956233342033961),(1386,8855473062466562695209),(1387,3468379743010139848712),(1388,139103859155163),(1389,1720444885033402430),(1390,1819512526996881452),(1391,1396256087116570646),(1392,1130533264211607716),(1393,1148539962448511138),(1394,12987079838376621506589),(1395,10330361346456203501573),(1396,1612349146651205673),(1397,72541157559089942221217816),(1398,2941239),(1399,9335174030110768922792),(1400,136354408882380),(1401,139102919516317),(1402,3023129),(1403,968371786755506323),(1404,136351925542928),(1405,13577312588992816218159),(1406,1148550411030200482),(1407,122408425186410819356295234),(1408,119688342092277903713206338),(1409,1040453574143393927),(1410,1747451636101980164),(1411,1787976885251268612),(1412,9408956492909435797708),(1413,16980402364),(1414,8191210140627239051399),(1415,17114833118),(1416,17114833111),(1417,140202162667718),(1418,16712081639),(1419,1612345298024710185),(1420,5152326320672602221541980976185479),(1421,17114710238),(1422,208915598762076),(1423,34714098371530974360876913147404806476809793323014),(1424,140200350449821),(1425,1117010919182401686),(1426,14942159953224739758086),(1427,314468809833471633322033012780),(1428,10367579136663048814640),(1429,1720545490481061935),(1430,1396163716596441095),(1431,140200350449824),(1432,53199119357155448965939336),(1433,139103523578036),(1434,12987016787981905797152),(1435,14429888669),(1436,136353871487108),(1437,1711436584052031547),(1438,33853833920188962826453008),(1439,13134568224769045602309),(1440,15101313181),(1441,195720251220004),(1442,170427591024662),(1443,13577366650332836921392),(1444,1396143375564267558),(1445,12101573074643205824517),(1446,139101979844796),(1447,108211847827261846859669536),(1448,1135029716073300092),(1449,9408924972660920287408),(1450,76473413554704755757129876),(1451,8032705751221024315005588545470493),(1452,1062975421308903557),(1453,4605588504079753854456319683979341674307723293),(1454,1148550411634589886),(1455,14428971029),(1456,250093206342352544623625445398),(1457,1477224662940590105),(1458,14020088513049668231213),(1459,114861087508179586625601596),(1460,1477234009393643528),(1461,1477234008655077393),(1462,7305658334849832984711),(1463,1026940575633997924),(1464,14508622630532926236950536),(1466,118210654806173),(1467,1860038328989302809),(1468,114852565098902885035974693),(1469,1540312442730110998),(1470,14093884496543492988990),(1471,1720444884026376251),(1472,2951785314162053398536),(1473,8892262985418631422092),(1474,123315119627687931564097602),(1475,277332120402588641210264829996),(1476,15237582624166085640233),(1477,981902380337037398),(1478,3579091732649654616072),(1479,1148548762098712766),(1480,1860038328989302806),(1481,122060220711062),(1482,64983341896018965379096584),(1483,1117010918779699332),(1484,132503634845858),(1485,999917328869679127),(1486,1265564827913945120),(1487,1540282755445891091),(1488,29319919473846178935898120),(1489,1040449725516660871),(1490,127008023134343),(1491,1080983771162443888),(1492,8560329705973257404550),(1493,15436906723),(1494,9408965509455546138830),(1495,115154353777909426801123369),(1496,126045163959114853190877234),(1497,38387896273767753061204000),(1498,1720444885033402462),(1499,7564011834922329342097),(1500,140204713058509),(1501,8892267488468502978700),(1502,6493974569610130817159),(1503,1144046262788169902),(1504,1261025489527685127),(1505,1603350193599430733),(1506,130307430326404),(1507,421967749342159459622477478531062644752388),(1508,1612345298024800335),(1509,1139542662422732953),(1510,7674638256168252850309),(1511,1117012568382750917),(1512,13577312588992682000429),(1513,8412683654553561759844),(1514,1121527164670107874),(1515,131407076188294),(1516,131407277514886),(1517,1585320401456857105),(1518,1585320401456799761),(1519,38388006967749042118557776),(1520,139105000104165),(1521,1148550411634221218),(1522,15101255833),(1523,8892375604549595537584),(1524,1540298698834763798),(1525,7010550965915685666961),(1526,1035946125889290374),(1527,1612350795918622799),(1528,38387564200847577482436649),(1529,34156213124709237045723168),(1530,309514329740872988338164072470),(1531,14698446996),(1532,8892375604550803300525),(1533,1085497268072390820),(1534,1860038328989663254),(1535,1540287703248216083),(1536,911199133069738041490151178309),(1537,1540287703718486038),(1538,17114833053),(1539,1657421977235603564),(1540,136905171460325),(1541,56826646987983072070380302455355416580),(1542,33249260510085932839911446),(1543,38387896287284599861264464),(1544,1720389),(1545,1761476),(1546,1477242804748099601),(1547,226504764604424),(1548,4649056922774018555943),(1549,13209409119247152169047),(1550,29319919527921814218211350),(1551,4612122917624860639254),(1552,4612194978516762591264),(1553,1540278906820018201),(1554,15101313177),(1555,10330568523584135995417),(1556,1261025489527685137),(1557,963853893275631753),(1558,1148550411030347951),(1559,9408839371278020509846),(1560,13134969048988199067689),(1561,1761301),(1562,1085491220153893009),(1563,8301967182757513920662),(1564,1148555360108077278),(1565,1148548761964372158),(1566,1860038328989499417),(1567,1139548157497426082),(1568,15385147558008279416877),(1569,16980476061),(1570,131957436235919),(1571,16980590749),(1572,140203706294462),(1573,140204712960173),(1574,1544801748974714930),(1575,138003609215111),(1576,1855516035382657044),(1577,1013431975841890449),(1578,2924853),(1579,1013409432498028692),(1580,16711999717),(1581,36875853429412795251048468),(1582,15348199998626644303889),(1583,123709957996701),(1584,140202833739936),(1585,132506252337312),(1586,1261055727171215380),(1587,140203706212542),(1588,140201759989950),(1589,1540353673946349590),(1590,9335083945472294289560),(1591,16980254925),(1592,1148557009375518910),(1593,15101198489),(1594,124826276812123779587629078),(1595,1337631219118637104),(1596,140195182403647),(1597,1135039063399170237),(1598,572024229797994543),(1599,14093884498193632993367),(1600,238047623168022),(1601,12987070831176628568093),(1602,10330307299411780313096),(1603,72241878051680067519840390),(1604,8560329705974331129990),(1605,8560320698774741164228),(1606,1657456062096048208),(1607,139104932913300),(1608,1148554810352263394),(1609,131957302001805),(1610,37783101282034714920910880),(1611,16845930644),(1612,565269),(1613,1860055372158091323),(1614,15101190304),(1615,3800484190578643615766),(1616,170430141087763),(1617,140204377366732),(1618,1148555359436914863),(1619,1085491220154261664),(1620,1657386790648406055),(1621,15385071001762416369684),(1622,314473646385412920766806753312),(1623,1013429776952729733),(1624,1396185707030372393),(1625,262463237744553761983627837444),(1626,1612345298024448007),(1627,8412679160296561352741),(1628,1657386792662081584),(1629,1008926177124515936),(1630,262470492037476332790507159556),(1631,855787295105851537),(1632,11363649242107862130708),(1633,1387164214124421140),(1634,1067448230181314708),(1635,13577312605488510918735),(1636,119687567288493311217205314),(1637,4686036005155699957847),(1638,1396163717401845785),(1639,3726512548007251353608),(1640,20771337592410081520240228794185924652),(1641,1148550411634647206),(1642,10920927384338698674184),(1643,1071984270166999175),(1644,1585329197751713884),(1645,1396172513494868009),(1646,519972560624343503778511660765192823193644),(1647,9224389965831766179986),(1648,309519165997544756919495245870),(1649,13577366650333441073200),(1650,1062977070778040357),(1651,103374594950228147397926934),(1652,999903581619535899),(1653,9408965510005369086171),(1654,51177428023221085351112044226535464966),(1655,9334836216703174738065),(1656,1761413),(1657,2251609936497299083896645445173292),(1658,1333091880732491801),(1659,1652879341253935148),(1660,279808000370424893023302664236),(1661,33249260523574189116170278),(1662,1860047126156582953),(1663,13154623641),(1664,1466516),(1665,125358420099204),(1666,314474553079809155285872091153),(1667,12987079838376689066064),(1668,12987079847173117673559),(1669,10367565622014466637846),(1670,11363649245956354228265),(1671,140203907621009),(1672,10920981420936351916049),(1673,104466222415921),(1674,7010605009111415439502),(1675,8781695141208057848015),(1677,1148550411634647238),(1678,262474119626695511910847709250),(1679,572019280922140680),(1680,14610330271413866733609),(1681,1711436585126035507),(1682,11363433064927097757716),(1683,1148555360108077246),(1684,1477228511097069575),(1685,1612349146650951721),(1686,1396145024831709222),(1687,9335183037310225391812),(1688,1085497268072390852),(1689,8707800064226497896593),(1690,1121523311009628184),(1691,7464832944337904382840132212473897),(1692,10805313560),(1693,981897982156111924),(1694,114859316620739711664037924),(1695,1148544363783618662),(1696,140203706310878),(1697,10805313564),(1698,981897982156013608),(1699,140203907596463),(1700,188022327492615),(1701,13134644792563807584292),(1702,6494042131851214160008),(1703,1076480171736342663),(1704,38368834028402258560458010998061378164864372252698),(1705,8781695141208057888974),(1706,13577312601638340788271),(1707,10847144917140509089798),(1708,139104395575458),(1709,14093884496544566591535),(1710,11363685274753373192237),(1711,115465993148859566883962927),(1712,1477231810236170308),(1713,8892186430823780860064),(1714,75264155684703894810968198),(1715,15827815377532200001548),(1716,12101573072439082024965),(1717,1724939137335214118),(1718,12655038453846748413990),(1719,136349710737540),(1720,1117016417277452433),(1721,10330613578271906013204),(1722,136354543165644),(1724,1116971878934913049),(1725,15681592505930850148393),(1726,9408979020254427988142),(1727,623994323909329235073576566948),(1728,1387164214594281513),(1729,1540287703248683033),(1730,34155954870289456265691158),(1731,1612350795918622767),(1732,9150657044827889516646),(1733,140204511453359),(1734,1544778657351016455),(1735,1148554259522642124),(1736,1139547061341356128),(1737,17114808415),(1738,1261021641035644935),(1739,63477573957288180182837350397078986774),(1741,1603336999258103813),(1742,767560909431247135197869998102),(1743,51510140682745134901314672666249207830),(1744,12987016787981905371153),(1745,1843422),(1746,17114603677),(1747,986376289861664908),(1748,38085775481295445602770983),(1749,89162190343223924555874370),(1750,1117024113858846924),(1751,154484739457046),(1752,1121523312888774708),(1753,1477234008789229576),(1754,76775977105068579482034350),(1755,38387564232380473133367375),(1756,17114734799),(1757,486445391383273513),(1758,311994441502579288907440308268),(1759,117661570228367),(1760,1477242804748230673),(1761,1035907085978312785),(1762,1121528814003601508),(1763,1148557008569884834),(1764,9408979025751919280290),(1765,12101573072442370629649),(1766,140204712779966),(1767,2292174748450383325177172637827076),(1768,29319919473846178935914504),(1770,1391626030229389320),(1771,837764099563708551),(1772,1540282755714834454),(1773,8560329705973257265287),(1774,2213847997219260776468),(1775,123615875086324775648419849),(1776,76775645027646455489609894),(1778,8191340761509778399382),(1779,11363433067675876753413),(1780,1540300897656692758),(1781,279807698323486957053413761044),(1782,11363464594523139973161),(1783,139104932896956),(1784,1148554809681158351),(1785,13208440776058034905129),(1786,136355616923801),(1787,1400689311288639550),(1788,3023159),(1789,15101288608),(1790,3210003713942310035476),(1791,89070240841860),(1792,26296092093637178211598355),(1793,14631420108),(1794,139104395993248),(1795,139654687866904),(1796,140204713115879),(1797,127558718603397),(1798,1286291),(1799,1589788262325731348),(1800,140204712976546),(1801,34155733495824480947347476),(1802,626464762272005048428536184977),(1803,1085471976418828448),(1804,1459221261091119108),(1805,846764701413154949),(1806,8191286718314249896081),(1807,62568921720526574835605640),(1808,1139536614974398628),(1809,1657386792662171725),(1810,71939646596769812619509894),(1811,137998642552965),(1812,1044962122512277637),(1813,59157582676319694354885823030234365956),(1814,562205623375348596550740609662451175309316),(1815,125358352932996),(1816,1387141674538803220),(1817,1794244),(1818,124830151204862002941583385),(1819,76775054650753708889211015),(1820,140204712960205),(1821,1148557009845264607),(1822,1261023840260243473),(1823,1844845561750659186708),(1824,10330613578272711319569),(1825,1400676115739484201),(1826,15975317239537992908817),(1827,3579060196456140087321),(1828,136349105725449),(1829,139103523274884),(1830,626469297182805269617078141080),(1831,9224389965832437317812),(1832,139104999997650),(1833,12618144956902162350131),(1834,463918595072925721),(1835,56630687637529),(1836,2150150844642001512495151921020932),(1837,6641530511650326749316),(1838,51510160965155645874642697679431630870),(1839,1261089810957910024),(1840,139103523217557),(1841,65894242622850078675615876),(1842,15053020599039849799746),(1843,8486204919017993150497),(1844,1585320400316006429),(1845,515044718533180521813973803150),(1846,1000348642941646050462498267156),(1847,15089733919008555704326),(1848,9334863232799689334808),(1849,1044961022799651021),(1850,140204511314015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25842ed860304cd 0xcf43a487a10c6a 0x11c424d89730b26 0x2d6c35f42678392) (w 0x1bf439b87490b7a 0x38b219ec1c90936 0x1cb439587410582 0x270410585bd00c6)) (q (w 0x99c19e86a50cbe 0x22d4435884f0392 0x136c71a872a84cf 0x104416687dd030a) (w 0x126c26a87f91182 0xbec5838d20867b 0xf9c4ae8e2d09d6 0x1cac32f8741122a))) (q (q (w 0x22d443587370e5a 0x1be43a28b5a89d7 0x13ac2de86bf0d8a 0xcf442782670392) (w 0x1fe4460889f0936 0x2322133c83709aa 0x1514133833d9c12 0x256448805b012a)) (q (w 0x2d2133cab108ad 0xb6402d8095059e 0xb6405a4095812a 0x398409480b489ab) (w 0x4a604a805b191e 0x90c19788bb0f99 0x2c644718915062a 0x3f463289270cde)))) (q (q (q (w 0x2d43ee8837103a 0x249431588c91616 0x38407782bd10da 0x160c05a84c9018e) (w 0x16c05a8545012a 0x90e04a8bcb0252 0x37d405a831d1b21 0x254264805b0486)) (q (w 0xcc431a405b8252 0x6a427240958c06 0xaf625789848487 0xc5645884110dbd) (w 0x2d0a275c5a3147d 0xc144e445838e82 0x7943e145bd8916 0x1c8e25584e08dbf))) (q (q (w 0x18823e1c4b518a5 0xf1c2b547cd91d2 0x1b7c43882c69177 0x257614d80cb01a6) (w 0x21c43a283691a95 0x257466081210d8a 0x1de418182fd0d56 0xa6c0e4806b1962)) (q (w 0xccc0f78ac892e7 0xecc39c842a9383 0x138c0cf84df075e 0x6f40df85f4947f) (w 0x15dc190862a837b 0x33c407884448643 0x32741dd4577886e 0x15dc19181ab169a))))) (q (q (q (q (w 0x15de008880d1826 0x1ac516824b0415 0xd6c6094ac98392 0x32bc00780130776) (w 0x31bc21543bb8842 0x327425383bb1c0a 0xeee0d68c7309c6 0x188a51fc4a7147d)) (q (w 0x164431b46239526 0xc147234637893a 0x16b41c385209527 0x158c2ad81d09633) (w 0x7c41c1894283a3 0x1e6445f879a8707 0x13b4432858b1256 0xb6442748bf8ab6))) (q (q (w 0x346c0278cd296b7 0x2f2e374844296e7 0x117a629c3031bd9 0x1bf2639c35d06be) (w 0x10545624c8f8cbe 0x1ac43ad856c958b 0x3466296850a8adb 0x33426bbccf90b85)) (q (w 0xa6c4a24cd18606 0x12fc25c8d3a928b 0x366629d88109b23 0x29ea6e9c4370379) (w 0x36d610d81bb1b6a 0x378e66d8aed1595 0x37b61bd841112c9 0x32226e9c6051ba5)))) (q (q (q (w 0x32260df81bb001a 0xe626b0c3c51ac1 0x146a5e4cbc906f2 0x2f6a702c1f106fe) (w 0xb644364bdb830e 0x1c716c7c51c13 0x320a730c00d0022 0x33842e14c838822)) (q (w 0x39e61f783909cef 0x34ac4918d991001 0x6fc0dc8a5a9247 0x49252dc5090b0a) (w 0x366608f82218442 0x14a273dc37708b5 0x10440df81bb191a 0x1c0c409855d191b))) (q (q (w 0xdd41bd83770ed2 0x116c3c187410866 0x20544038e2b08ae 0x27941fd8a309cfb) (w 0x541ba838f07de 0x172c1378279191a 0x1b8c094881f0ab6 0x3400380111aca)) (q (w 0x113420881bf0376 0x1c5c3b686f909ea 0xb5c4004a31903a 0x28c43878acb1cff) (w 0x1c00884db0302 0x1c5c3a88411001a 0x28c646e881d0e56 0x3402d8d651039)))))) (q (q (q (q (q (w 0x359622681bf0376 0x13e43a087691919 0x204c6b2881f0ab6 0x17841ba837b06d2) (w 0x28c422b845b1cfa 0x37c41c744f989ea 0x6ec0068db514f6 0xdec72a8e7e8377)) (q (w 0x16ec0dd870f1cc2 0x113400680070022 0x296a27cc4f91022 0x6e60df81b9042a) (w 0x1c00884f910d9 0x6ec09441bf801a 0x4a6226881d05ae 0x1f120ddc3050ef1))) (q (q (w 0x6fc07e821585b2 0x34003801110da 0x46455e8a60837f 0x252c13d44f9818e) (w 0x207416788049297 0x296e07889489463 0x9e41a7819d0029 0x7ac1978a6b04de)) (q (w 0x14ec38786e319b6 0x442dd81b90a5a 0x1c3a55ec00d000e 0x36d42ac85f9181e) (w 0x249431586271042 0x3400380110b76 0x1b543528abc991b 0x110c1b188570dfa)))) (q (q (q (w 0x14ec371843700d6 0x10442dd8c8d0372 0x4400381bf0e1a 0x2af640e8a31001a) (w 0xd8c1598c8f10ad 0x25240358443018e 0x6e429d86e3086e 0x1c0df870d0b76)) (q (w 0x207414d800d0022 0xc8c52d4c8d9462 0x1c3455e82f9191a 0x340088007037e) (w 0x8540898a31055a 0xc8c5a64a5b903a 0x3304647876a957b 0xd8c06382d70dc6))) (q (q (w 0x4437784431292 0x323621b800d000e 0x6fc386881d0822 0x4452d8a310536) (w 0x340a0dfc00d000e 0x852518c611075e 0x6f20dfc81d037e 0x126c38684371462)) (q (w 0x3400380111042 0x31c6f54215843e 0x16242f5826f088a 0xcfc320863f069e) (w 0xc1400a87e3034e 0x7243bc87a705f2 0xb5c16786e30e6a 0x1c742ad8493042a))))) (q (q (q (q (w 0x6fc40f86ef05b2 0x21b40068011000e 0x5600680070022 0x3422f8bd91635) (w 0x443868215886e 0x6fc249800d000e 0x1f8e2dd80150372 0x1c3c3718e571cc1)) (q (w 0x1f8c40e852d0a76 0x6e400680070022 0x18420dcc5bb002a 0x87c43381bd0766) (w 0x36d443647e3886e 0x126c38687e31463 0x16ec00a81b91042 0x124c00680070022))) (q (q (w 0x16ec5184015837e 0x6e60068011000e 0x1b8c49186fb13cd 0x17dc22f853b06ea) (w 0x1c3c730858b103a 0x126c38684370372 0x3400380111042 0x35f20dcc1bf0926)) (q (w 0x374c4068129067e 0xcc45bf41298436 0x1cd414d8c8c8a77 0x207416c871d059e) (w 0x20840dc849b0e1a 0x442dd80150252 0x6fc208800d000e 0x1d0453186c8802b)))) (q (q (q (w 0x1b12094c1cf12c6 0x32ca0dcc6bf1af6 0xbf406981bf8196 0x26c46608c5303d2) (w 0x1a9432f8ac9145a 0x1ac0e48815100e 0x31c22541cf8536 0x28c614d8cc11247)) (q (w 0x319407982bd0e19 0x201c4b988210242 0x1ac00a880f102a 0x248c0068011000e) (w 0x1afc36388e30cee 0x1d2439e83631462 0x2ccc40f855b039e 0xb5c3718015101e))) (q (q (w 0xb3c39a82d90e3a 0x3400880070dde 0x1f8c2538610839f 0x6f621b81bd043e) (w 0x8562fb84af0429 0x8540de8a3f0aed 0x1b8c72b870d059e 0x1c3c730811305ae)) (q (w 0x73c00a880f18b2 0x56008800d000e 0x338a0e7c1a114ad 0x56c72542159232) (w 0x1dfc3be80f109d2 0x1c00a886c82b7 0x318200ac00d0022 0xabc6a5421f8342))))))) (q (q (q (q (q (q (w 0xd7c1ae8b12857b 0x1f8e5f789568aef 0x149429082650b6d 0x201e00a8dfe84cb) (w 0x205639a82cf10d9 0x1b543a887a11425 0x19e471e49738da2 0x28c6257845e9427)) (q (w 0x295e20b82790b95 0x293c18181cd02f1 0x143411d8a8c82f3 0x357c4ab423b998a) (w 0x298e2ee845894b7 0x269a480c60b1201 0x10cc64d4a8d9916 0x2c6e06586489627))) (q (q (w 0x2dfe5d38009100d 0x2e9e4b188e91a79 0x212a630c5db0c39 0x115a645c30b1b56) (w 0x35c4ec80fd1992 0x32c0e48e0081af 0x1c26384877e991b 0x1372647ca110415)) (q (w 0x33162058cb3890e 0x13aa671c06b1ba1 0x395c4574d03870e 0x232416788529a7b) (w 0x784019844a9acb 0x221472b88af0a5a 0xab42fb8445086e 0xb941034d7b9076)))) (q (q (q (w 0x78429688af03d6 0x17dc6bd80c7005e 0x1ac15681c10536 0x287a172c7e11076) (w 0xa6c4794a1f83d6 0xb9617288c891e7 0x35ee05783f50149 0x64c0b44d7d834e)) (q (w 0x14dc2b885069b57 0x10f625d843c9b6b 0x28524c6c5f91319 0xb926e8c1eb06f6) (w 0x1862172c8c905b2 0x13b43f44dd394c6 0x126420289648fd3 0x7c46d781229bd7))) (q (q (w 0xb5c17241f180b2 0x32c34842e59192 0xcc01784469b5f 0xb946b24033886e) (w 0x14841fe845e85cb 0x1af603586bc9acb 0x28b26edcddb1751 0x2ba508c06b1422)) (q (w 0xae2054c0a902de 0x1b7a0b7c0d1060a 0x63c06c4dff85fa 0x36766ce82c481b3) (w 0x1fa21dfc3bf06d5 0x31b459947e98392 0x396c0d58a3f193a 0x380621b844519e2))))) (q (q (q (q (w 0x1ba268cc4f11a31 0x7ac4b74e4b8976 0x34324b7c4ed1376 0x39620dcc29b0372) (w 0x13f438281cb086a 0x97402841cb8e82 0x976045898b1312 0x13f611482270571)) (q (w 0x23745bb8aad08b5 0x30043b549bb81fa 0x208c4dd86f30ece 0x104429684f105ae) (w 0x112a556cc090b12 0x106c69d4e5986da 0x364c22b4d3b8842 0x35066a085289cfb))) (q (q (w 0x13d442882d700b5 0x373425c8bca9cff 0x371c21b885110c6 0x10dc7288851100a) (w 0x2102728c8510c0a 0x39fe4228e511cfe 0x211c5ad82d701ed 0x210473f8c5916b7)) (q (w 0x371c6e64e519ca2 0x208c67e866e9b8f 0x240a67ec2d7023e 0x240e0f58d6d12e6) (w 0x214c02e80b11099 0x35b6428805b1ca2 0x21446b684d5108d 0x43463944d585ae)))) (q (q (q (w 0x28d2232c465021e 0x261422f80f306ea 0x20244ce4c73886e 0x2026639849319c6) (w 0x10dc035884d0822 0x135442082d71046 0x3c600280f098e7 0x11ec21f8391088a)) (q (w 0x21026b6c43708c6 0x111273fc4d519e2 0x35b473f8e819cb6 0x61421b8c73162a) (w 0x1f9c26a88410226 0x31cc16c87c898e7 0xc45e28c4298e7 0xb826b6c4370886))) (q (q (w 0x310a170c6d50e9e 0x10dc22185f70a02 0x31cc26a884110a2 0x13b44f085188a03) (w 0x31cc2808d6c93c3 0x135642884d51082 0x214426a8b331085 0x37c72d450189ea)) (q (w 0x33c452c870902b6 0x124c1a684e282b7 0x2c46f7884d0a2a 0x214472888531082) (w 0x140442284d51086 0x31b4700847a94b3 0x211452c8a3f086e 0x210c16c88510a02)))))) (q (q (q (q (q (w 0x31640ad450189aa 0x211c05a8841162a 0x135442182d90a02 0x3cc49e415b90a2) (w 0xc472d893089ab 0x140616c84371292 0x140628084b11681 0x21462548d3b09d1)) (q (w 0x138a498c99510a5 0x12bc32083498692 0x38f45a087e6927b 0x12dc2e387730cf2) (w 0x156c07e841504f2 0x395c4238c59108a 0x171e0ad82d90f92 0x214452cc1af09c5))) (q (q (w 0x21342e387ab035e 0x1f2472b88470b42 0x124c6d145c785b2 0x313c5ec8a3090a3) (w 0x18fa639c4af0bd6 0x12bc2fb8c730692 0xb6407b4349927a 0xb5c42385011082)) (q (w 0x292c53b884481ef 0x1cb439588e9122a 0x56c2fd8d09127b 0x279c37d851a94ef) (w 0x56c2fd893c8a37 0x24f64d684d28df7 0x6244ef84171739 0x21146cd8e2a973b)))) (q (q (q (w 0xdd42f0884714f6 0x116c22b81e303d6 0x1cac3a088dd16ee 0x3f4424883d0e5a) (w 0x2d2c0e586f498e7 0x17742f08c0b06d2 0x242422b81e906ee 0x3f446e8b7708b6)) (q (w 0xf744c88d368397 0x72c379876713ca 0x211c55688450ab6 0x212441e806b1cae) (w 0x134c243848102b6 0x213c639815b0c5a 0x1f2416b88230822 0x1dca1eec84f05b2))) (q (q (w 0xa3465c87ab1c8a 0x2a24571834f04de 0x162472b88470b5e 0x124c19f81930c82) (w 0xb5c411880507ba 0x210416c87c901fa 0x2aec5ea4991909e 0x26446d28842955b)) (q (w 0x2aee15086de9323 0x14c4278854d1641 0x31ce4028c9117c6 0x21346398e57108d) (w 0xb643e488411322 0x264642782d71046 0x2ba2639c4c304c5 0x2b1e4b4833f158e))))) (q (q (q (q (w 0x2f8c2988a671b21 0x283e40285a1141e 0x2ba64c8880518e5 0x117a633cc671321) (w 0x18fc2f585f70a3a 0x2ba4633825f0986 0x97e1a3884f1322 0x9ac0be81571291)) (q (w 0x64c320834f1512 0x2644402833f0986 0x383c4e3415784be 0x18b426a8949018e) (w 0x6140ad848b089a 0x55c3f382d90f92 0x97e42783491086 0xa842ce897d19ed))) (q (q (w 0x2b1c163864b0bf2 0x33f412c88e312d2 0x211426c866f09da 0x14dc063806b1452) (w 0x21242fb894909aa 0x56c245844d0c5a 0x1f240ab87e7030a 0x7ac1a4884305b2)) (q (w 0x283c42382d71046 0x97e427825f109a 0x21044278b1516b5 0x16242e3434984be) (w 0x97c420862d1262 0x210c42782d71046 0x19e439b89c689ab 0x17ac22280c71ae6)))) (q (q (q (w 0x1f240c283dd1b26 0x213426a848b05b2 0x1f9c12f88410692 0x55e427815b02ae) (w 0x1bcc6328c9910ad 0x121c24081cb0cde 0x3164426884514ee 0x395c0358847162a)) (q (w 0x208c0ad8849107a 0x55c429849b05ae 0x72e42782d90f92 0x97e19883330611) (w 0x17ec2ad84111351 0x30cc420430982b6 0x2f3439a43498396 0x117c0878173021a))) (q (q (w 0xdd40ce843708c6 0x72c42081eb13c2 0xb643e482d71046 0x2c5442743dd909e) (w 0x23a45bc86bc89ab 0x14643aa874d0d4a 0x7ac27683dd0726 0x1eac14b84d5108e)) (q (w 0x208c2fd84030826 0x55c42982d90f92 0xf7642782d702b6 0x48410382c10c69) (w 0x13dc33c86a5122a 0x26644d487370e56 0x17ec03583dd09a6 0xb643e482d71046)))))))) (q (q (q (q (q (q (q (w 0x56c1a4815710a6 0xc244264349909e 0x55c429884f0692 0x213437d8cd88613) (w 0x214c18488450162 0x2112184c84f02ae 0x118c374837513c2 0x7ac260810f0976)) (q (w 0x211a1a4c363086e 0x1cd42f38349174a 0x2524221803101be 0x56c24587e7086e) (w 0x56c5258db08693 0x28a426783a087bb 0x1e4c3c68679132e 0x34621eec06b07ba))) (q (q (w 0xdd41ee884506e2 0x2614019845f01e6 0x20142328493086e 0xc24249815b0bf6) (w 0x1f240e588410692 0x213c16b882305b2 0x3372019c15710a6 0x18742b485670586)) (q (w 0x1b54474879d0c32 0x17ec3aa874d0ea2 0x14641ba82ec87bb 0x212441e84ed07ba) (w 0xcc42381eb02b6 0xc242498497093a 0x1f240e588410692 0x214c16b882305b2)))) (q (q (q (w 0x1e6a1eec84f02ae 0xb8631987a105c2 0x2c9c3b682770b89 0x2f7c30c840f0f1e) (w 0xb84198833319c2 0x2114058884d0f0a 0xcc42381eb07ba 0xd241848497093a)) (q (w 0x208c3e481cb1082 0x212441e82d705b2 0x56c0ab88530bf6 0x16944ed4033909e) (w 0x23420e5ca89063e 0x169460443098ef6 0xf7609c817c8693 0x172a207c2f90af1))) (q (q (w 0x3f418444cf84ee 0x16245da44d58936 0x148c027820c89b3 0x11ac5fe404f8a42) (w 0x172c5618a850ece 0x13a44838403077a 0x212441e81411682 0x208c0358d1f01fa)) (q (w 0x2c54426855b05ae 0x6840ad8c59108a 0x214c07b82d90f92 0xcc421884f02ae) (w 0x1eac5098772841b 0x12ac2018d3b0b96 0x8343f384e309d2 0x2c54426855b01fa))))) (q (q (q (q (w 0x6840ad8c59108a 0x213c07b82d90f92 0x1e0a106c0331086 0x23743a18c65167e) (w 0x1e4c3c3878d0cf2 0x34841a782f90c36 0xcc40d0820d04de 0x3f42ad8309065e)) (q (w 0x2c544118845109a 0x212441e82d718b2 0xb643e4815b0bf6 0x213c019884301ee) (w 0x210a07bc15710a6 0x55e42780330a02 0x55c420885101ed 0x1eba019c0331086))) (q (q (w 0x17d207bc2850f02 0x2dc05d846108ee 0x1ba42b88d308177 0x83670784dc82af) (w 0x11de030805913b1 0x13de68d8b73071d 0x39aa280c19102f9 0x1466141819d0122)) (q (w 0x340a28ec297197d 0x166c31a45678a56 0x90612080868b37 0x11841ba84931339) (w 0x2dc1ae459d88c6 0x2de17685e7130a 0x3c209dc13b15ed 0x62461440f18016)))) (q (q (q (w 0x17165808b5686bb 0x2aa2e3c13d15ed 0x2a244f4464b8116 0x2eb237dc28310d2) (w 0xdc453047358c16 0x30fc134899e8ef7 0x25223c2c6050c7e 0x1eae21b8031016e)) (q (w 0x16f21c4c10f0711 0x23a45b345bd8bf6 0x9a42db47af8e82 0x1f9e0698b1a8f93) (w 0x64443483371a29 0x208e5038120900b 0x20f63e780d10fd5 0xd6a420c0e1057d))) (q (q (w 0x1c2a421c50b144a 0x210c0ed870b900e 0x5600a88189087 0x3a2bfc1d90afd) (w 0x141a40cc5ad1202 0x234c68c48458dd2 0x14b427886e9108a 0x21260688c84908f)) (q (w 0x90a426c5e51a91 0x355c1634243884a 0xda41cc484f858a 0x1b5c1f383e10ad6) (w 0xdc4ec456b8a96 0x10d44ab856b07c2 0x2ed422d84550866 0x1ac4355855f0eb6)))))) (q (q (q (q (q (w 0xde48a88dd0d5e 0xf8646882591769 0x38a22b5c13702f9 0xaa409d475b8a5e) (w 0x38e0d180e28277 0x23e2154c52b09d5 0x15242b644b38966 0x15b61c38d6489d7)) (q (w 0x30ba428c54b170d 0xddc6f54853802a 0x1bee0d386fa91a7 0x290a3c1c3550f05) (w 0xfd42c048f981fa 0x7c607c81f087eb 0x4fa1aac3551c55 0x7f4562413f8766))) (q (q (w 0x24063058cea8b03 0x241e2a78d1d0e09 0x1d941d5849f0b35 0x11a430e4931970a) (w 0x3f4388497d8bfa 0x26462fd8a4a8e23 0x24724cfcb490409 0x2b8455a491d860a)) (q (w 0x12bc1a849e18ade 0x115c1f184a293d3 0x238c46e8c23199a 0x12c42714a0f81fa) (w 0xe841df839e9427 0x12f40c78de4877f 0x30545008120831f 0xe0c3294a0180ce)))) (q (q (q (w 0xb5c41c4a438756 0x2b162d789cc94ef 0x2b1e0f5858b05c1 0x2ba653586cb0591) (w 0x247e264891f1425 0x220a57bc4371795 0xb643ef8e57123e 0xb3c0ad491f94ee)) (q (w 0x2c6e72182c682b7 0x112c1e684390eed 0x6ac2748c9d088a 0x2cfe06380d10ff6) (w 0x11940e78dfb195d 0x6bc47988830962 0x1b14350820b15a6 0x72458a8b3f1982))) (q (q (w 0x31640ad88a10536 0x1ac48f88ad103e 0x73e16c87df14ee 0x262a48fc1eb19f5) (w 0x264134838f009a 0x2ea204cc2f307f2 0x126c48142f3871e 0x1684556490381fa)) (q (w 0x182c25e863e955b 0x2cfe02e88ac95a7 0x492467c06b119d 0x32ca5a4c11f1bbe) (w 0x126424a83ab12da 0xf5c2c344d789ae 0x126c1f04245848a 0x161e19f8b5c87af))))) (q (q (q (q (w 0x145a4b6c5f91515 0x366a545c58f03ce 0xddc5b44b578bc2 0x237451382c496b7) (w 0xdbc2254a2791c6 0x1cb42ee89aa96bb 0x10141bb899c9357 0x2de620284da96d3)) (q (w 0x121c26983c30c31 0x2e162b184ce8787 0x365227bcdb909ed 0xecc39a4b8781f2) (w 0x1724116894a8e6b 0xfec05f4ba98b86 0x109c1f88096817f 0x1b405680a507a2))) (q (q (w 0x1a944cf40978116 0xca4cfc1e50daa 0x325c623430d861a 0xfdc2948540975b) (w 0x9a420c8aa10bae 0xa144a88d631716 0xc9c10e85750c0e 0x18ac1f589551616)) (q (w 0xcc165831d101a 0x9a618e8032843b 0x2fe218ec4871585 0x2aaa193c4f10a56) (w 0xa341a745418b4a 0x182c31f49518632 0xa8419886a89557 0x213459642a18c06)))) (q (q (q (w 0x1aa64388a288c07 0x21363a088dd06a9 0x6440be81591775 0x1bec6a64bbb8122) (w 0x41c0814bcd9512 0x10e417580c48207 0x22c5b782230dde 0x20440bb80930122)) (q (w 0x26dc1778222820f 0x24c0b9809116de 0x5ce03e807b1022 0x21a413681e316ed) (w 0xbae4088a89061e 0xf0c219823112ad 0x17ec4e780950c36 0x22840f1829b0562))) (q (q (w 0x21a4124826d0066 0x2a2418d8323061e 0xbe442e88111132 0xbac39586bf0f0e) (w 0xbae38a8b7a8463 0xbbe4da84c516dd 0x2dbc1ed83fd0461 0xbac3cd84450872)) (q (w 0x124c08187d301e6 0x5cc0be82ef1146 0x1ec03c815d020e 0x8c603e81590322) (w 0xbae25584b516dd 0x8c443b810f17a5 0x5cc0be82eb110e 0x1f403d8191020e))))))) (q (q (q (q (q (q (w 0x41e0ac815d00f2 0x57626084bb16dd 0x1ec4088921020d 0x5ce52286ee820f) (w 0x225c44e89031059 0x2b429482970522 0x1f4c0b9803f0096 0x4dc17b81770206)) (q (w 0x40e43b88870322 0x9b40208a2f0ddd 0x40c1118869015a 0xff41f883f71146) (w 0x1e417782eb02ba 0x41c5238b6f0126 0x1ec490807d0322 0xfd405641039022))) (q (q (w 0x4d4377803f0096 0x15ac0be817f10d2 0x2dbc04989210206 0x1ec0c88811148e) (w 0x12e083807900fa 0x40e0c88107069d 0x40c1488a9d1059 0x574451888710ee)) (q (w 0x22640be82ef05d6 0x554063807d0322 0x3b401980e50fa6 0x12c06f86ef0116) (w 0x1ec408892100f2 0x5645f58a888097 0x37c0b041038322 0x12e09a804b0322)))) (q (q (q (w 0x15aa083c33b1511 0x556434828d1242 0x2ed20aec4bf1611 0x42c5d14173922a) (w 0xa8e1518aba8463 0x1cd2175c2cf0065 0x19459e42ef8972 0x3ac06f870a85ef)) (q (w 0xfde0f58b1a87eb 0x277c1058c530aad 0x155e33c86a50cbe 0x8b465882c305ed) (w 0x390c0dc82070a92 0x7246dd86610432 0x15cc0d9422d83d6 0x6ce1a389210676))) (q (q (w 0x8d20e5c34b0395 0x25e44c142358b9a 0x64c3e042c398a6 0xfde14d83f685ef) (w 0x165c0f78b2b0d4d 0x112a2b5c33304a6 0xee22e6c6171862 0x2a2455943b9853e)) (q (w 0x1a9e0c982851732 0x346239ac487151d 0x77429684f11afe 0x16dc1ff8a329023) (w 0x2e8a1ffc213177e 0x5fa42ec38d1bb6 0x394c158404d809a 0x1e843cd865f0e2a))))) (q (q (q (q (w 0x300442b497998fe 0x13c45ea85890822 0x13c470549838a5a 0x1db44c14a8f8a5a) (w 0x1e6c3ce89971307 0x260e37c89829567 0x2aaa449c1cf1125 0x272c22d4aab8952)) (q (w 0x386c51788069397 0x4a437a8856900f 0x4a6030836901a6 0x1e5e13c87971a21) (w 0x173255dc3731c65 0x1d0441f8cab018e 0x29544ab45cd8392 0x2c2621084e8907f))) (q (q (w 0x2c6e2fe849511dd 0xc1c17f827312ad 0x2c6c4fa836506ee 0x61442d89f71386) (w 0x156c03584110916 0x2c6e3ca8c7e93eb 0x1c0a5b7cb5b1135 0x32c08b847711a6)) (q (w 0xe1c2608466977f 0x2026035880897a7 0x220a100c2010065 0x36da3bfc0c70efe) (w 0x121c24086d70b22 0x17ec52a89a90d5e 0x122c17b4a558822 0x16f217bc18109ba)))) (q (q (q (w 0x2cf467a4bd5830e 0x168c1c3852697d7 0x2106153884097f3 0x373a5fec4951bb1) (w 0x197c5968cf50aaa 0x32c06986d50d4a 0x72439e88f30e92 0x232c019855b0536)) (q (w 0x228c02d82cf1c0e 0x7f445e80b918b2 0x20ea45ec363118a 0x276a45ec8bd05ae) (w 0x14c410985a51812 0xa6c4cf855693b7 0x2ac420580d68aaf 0x1c6c3a48d290746))) (q (q (w 0x32c06985570dfa 0x2e40e48b6111e6 0x300607e806b0536 0x1daa45ecb151179) (w 0x335427f8c238b82 0x1b1435086f90e8a 0x1ac0e4829b1982 0x381c41d88a30066)) (q (w 0x231416b8c59059e 0x31546a54c29962a 0x30a2617c1c91982 0x22f44428949018e) (w 0xa6c61748bd86c6 0xe1c26082ec9853 0x1d0447489ee870f 0xb3401949ef8ab6)))))) (q (q (q (q (q (w 0xcc0e488f2859b 0x112c1678e07018e 0xb5c60988851076 0xb9445e8d191146) (w 0xd9450280d685cb 0x2d8405c8c011562 0x34c06580c70536 0x155c3a4871b11e6)) (q (w 0x35e07e806b0392 0x237437c8c8b1135 0x19bc33a836511c6 0x234c60f81231702) (w 0x1d9a2abc0fd0172 0x302a426c769109a 0x205c4a548bd9cf6 0x1c4c3a088e91366))) (q (q (w 0x172c2e1824f117a 0x30062ad8129109a 0x1a6408f88e5109d 0xa6c05c86d7177e) (w 0x239602c80fd11a6 0x33341638da90565 0xa6c07e86d30d8e 0x2d765ae8008977f)) (q (w 0x20c0b4816b02cd 0x59e1be8a348107 0x5ae080837d08b5 0x24f624085fd1279) (w 0x20ca617c4c308c9 0x19243764833949e 0x13c411a804e8ddb 0x8d616c87d0809f)))) (q (q (q (w 0x172a618c2d90fb5 0x124c20188d10dc2 0x1e643e08b4109d2 0xbe42e683050ed2) (w 0xb92370c55b0ef2 0x1b0c3e386e1126e 0x333a370c2cf0066 0x268c56787c1060a)) (q (w 0xcc37081af0356 0xb643e387d3059e 0x8d429685310d86 0x8d62fb85311862) (w 0x17dc29682cf1665 0x8d444982d90fa2 0xb1415182c8846b 0x16b461d42a38172))) (q (q (w 0x1df63be84e88dc3 0x30ce2d683ef1a81 0x197c4cf8b2d19d9 0x72414d80b90daa) (w 0x2e41818dfe933f 0x295261fc2b11877 0x344a52ac55b0936 0xb9417b85cb067e)) (q (w 0x173452a872d0ed2 0x1de417c82fd0606 0x1f7c3eb80b90ab6 0x1f1c1678033016a) (w 0x2c543ed84110d86 0xb6469a82d9046a 0x20641d7884685ef 0x69c5d288069033))))) (q (q (q (q (w 0x1f043b485cb159e 0x1de417c83050b9a 0x156c21b82cf0066 0x8d420882f70f9e) (w 0x1b0c16c87c70fb6 0xe7405489a28b9b 0xf5437a83750696 0x1dc39d8623169a)) (q (w 0xd8c1b983cd178a 0x1eac01880c71cb6 0x1f143e384451826 0xb3c27a8d6d086e) (w 0x8d42088ba50f9e 0xbdc3e784370d86 0xb643ef815b05b2 0x56e16c87db0b9a))) (q (q (w 0x15b437480bb06b5 0x304c4a48e0b10ba 0x14b427886c3086e 0x1f3c3e2815b0fa6) (w 0x2ee58a82d905ee 0x1eba0adc4390889 0x1c2a11ac55b14ba 0x156c416404b8096)) (q (w 0xe765478c2e85ef 0x288a004c0091cc5 0x1104282456d9c6a 0x60447f44418be6) (w 0x137e26f84e90926 0x21a282c67118c9 0x21e05680a7046e 0x4e009800f16fd)))) (q (q (q (w 0x11f2053c1a91611 0x8de58087030b22 0x149629280990a45 0x9dc0e2c1c519e9) (w 0x173434f84ce8b9b 0x12042fe89a8899f 0x23845ad45cd892a 0x7122f9c49906ee)) (q (w 0x3e40f941c596ca 0x3b6076803283e7 0x3072004c00f0011 0x338234fc4950906) (w 0x1d6c17946c38b22 0x1b22179c4f1000a 0x1b260308a2b13fa 0x1aac202859908f9))) (q (q (w 0x48223ecb010e06 0x1b222ccc6d30cee 0x7a450846c981a6 0x454163473b81f2) (w 0x1a6c4b188e31982 0x1ac14d8a2d0d3a 0x27641b287028eb7 0x258431b8b4b0ed6)) (q (w 0x1afc36289150df2 0x3d408a82c11982 0x1d6c208829b0172 0x18de6ea8cc0822b) (w 0x310c36c80eb1789 0x1c2658a83230e12 0x288431b47c589ea 0x1ac3ad81e9022a))))))))) (q (q (q (q (q (q (q (q (w 0x10dc58887e505ca 0x1fac3f987f705ae 0xab4506829b030a 0x2c5405d811305d6) (w 0x238620884da90bb 0x543d5849310ba 0xbe415986c70e66 0xc46098bc50c56)) (q (w 0x31c14d84f5086e 0x23fe1758b151292 0x1be447f8b6b0f71 0xd2c15980af0d8a) (w 0x18ac1ea82f9069a 0x38bc5e2807706e6 0x304c01880c706c6 0xa6c0898ba51292))) (q (q (w 0xbac27a8b150176 0x20a247fc43705ae 0xb5c47f877f1436 0xab450686130536) (w 0x2c5405d811305d6 0x1dfe3e2885d09ea 0xdcc03b83d50151 0x1eac60980311c5e)) (q (w 0x344413787b3174a 0x330436286a119aa 0x10dc03581c901a2 0x21d4447882b0fda) (w 0xa6c16b87091666 0x44c17582ad141a 0x13d458a80150176 0x2ccc44340a98efe)))) (q (q (q (w 0x1dfe17582ad18b2 0x10443f781851011 0x2274384882d086e 0x283416b8c5910ee) (w 0x2ec08982eb055a 0x20b2384c77f162a 0x1dfe44e84111012 0x18da054c0a90e11)) (q (w 0xb1a384c0d300be 0xa6c36a865f187e 0x19f4099897a8f8b 0x3d407c80190006) (w 0x49408f815302a2 0x122c36386770cba 0xa6c05c891d060a 0x2ec0c282eb01a2))) (q (q (w 0x2c5400a87aa8007 0x164459340198962 0x293c2b084850267 0x186c30e86350c62) (w 0x124c25b82e50bf6 0x21fc43d89150172 0x1afc32f87930032 0xc1405d829b123a)) (q (w 0x1ec20a9cb1505d6 0x20a465b8d1114b2 0x54c2fb85350a5a 0x1a8458a801910fe) (w 0xbac14d891d0d8a 0xd8c60941538176 0x1d14182855b16ce 0x247432f87930d8a))))) (q (q (q (q (w 0xbac14d80a91126 0xe7444346358176 0x203c58a888f0c6a 0x119425d8844873b) (w 0x13c42968a8f0ab2 0xc1431a88870c36 0x17ec407865f0f26 0x24741ce82e5070e)) (q (w 0xbac14d80a91126 0x2c5444743878176 0x224c0a98875070e 0xc44141538152) (w 0x26121c3c1530152 0x20e21cec0f316a2 0x61420882d71012 0x2a400184370176))) (q (q (w 0x119458a88c288cb 0x2a40a983870006 0x37c5d286fe82a7 0x33c421b80a9088a) (w 0x213a1c3c0a90ff6 0x2e8a232c6791782 0x37c31b870b01e6 0x33c40358445018e)) (q (w 0xa6c3fb889d106a 0x2c5421b80bb05d6 0x1ac31b463585ae 0x32ac37a89e68c6f) (w 0x37c54087e506ea 0x11140638ba50e16 0x156c21b82eb0176 0xe1e21b8031070e)))) (q (q (q (w 0x33c43da8ba50095 0xe1c3bf87ef0312 0x2c5421b80bb0c6a 0x18da025cc5905ae) (w 0x30ec08a83878196 0x11bc4ab411583d2 0x214417e861c88df 0x2df431981c5099a)) (q (w 0x2454350879311a2 0x1b1432f81e50582 0x286c660875b0d7e 0x7162fd829b0c6e) (w 0xb9c48a8961025d 0x155419886bf1272 0x4be2fd829b05fa 0x2df431989b310a1))) (q (q (w 0x1d143c9832f1962 0x197c1a788e3122a 0x360413786bf0d8a 0x32c2173c5fb199e) (w 0x30ec3558a2d0d96 0x19ec09782e70606 0x1d6c39d412f8392 0x34c09789d903d2)) (q (w 0x4be03581c50196 0x1ca2025c1530095 0x33c422280df174a 0x12c00c87ed086e) (w 0x32ac62e401982a6 0x112c05380c70f62 0x1c347178e33001e 0x2d72025c8771c1a)))))) (q (q (q (q (q (w 0x12c01880eb0872 0x32dc43f88770ab6 0x31642748c9d1052 0x2ec17582d7162a) (w 0x1fac0d580a91106 0x2e2a025c1530032 0x321c5698005108e 0xab46f882d7067e)) (q (w 0x302429684f105d6 0x38dc53d41c58032 0x243c163832f03c6 0x321c514866f11c6) (w 0x2ec175829b1052 0x12c604852d09e2 0x640a987eb0326 0x2acc4f142e7838a))) (q (q (w 0xaa41fe887f02fe 0x54c3f581930b12 0x220c0e282e50bf6 0x2ec414806b0152) (w 0x11c28f82e701e6 0x302429682d7190e 0x13c400c804b10ea 0x11c05885b6808f)) (q (w 0xb5c64381c503f2 0x13c400c8c090a5a 0x11c0588524808f 0x54c3f58193038a) (w 0x64025852d09e2 0x20440aa83fe808f 0x22c0588099154e 0x71416b8c87000a)))) (q (q (q (w 0x2ec0c081890f62 0x203405482eb055a 0x14b427881530fd6 0x6402588751812) (w 0xcfc5564047808e 0x4bc41440998a62 0xb940c981cb05ae 0x14442dd85310132)) (q (w 0x2a444182eb0172 0x54c3f5887b101a 0x21dc05d804b10ea 0x20a2097c019008e) (w 0xbac3ad815385ae 0x6405d804710ee 0x20a408a8778838b 0x21ec14d81c505ae))) (q (q (w 0x2a4441855b0252 0x4bc43f804710ee 0x2ec025887505d6 0x11f208ac2e50032) (w 0x120424386af0666 0x32c17e865113b2 0x1de4267873b192a 0x2e44148cb71436)) (q (w 0x4a4208887b0536 0x11f20e2c8770ab6 0x32541998481090e 0xc0c17e82af0d5e) (w 0x16440b942a98172 0x12043818b010f0e 0xaa44f68c210c36 0x2e4065865113b2))))) (q (q (q (q (w 0x5ce2fd855b0252 0x356a154c6590c35 0xb9e19985930f2a 0x1aac45988711c7d) (w 0x5cc154830305fa 0xb9c094829b0172 0x5ce208855b0bf6 0x28d4337803d12ed)) (q (w 0xff607c80590246 0x4540e281fd02e6 0xbac14d851105ca 0x2ec43d80a91106) (w 0x21fc02588750822 0x640238877025e 0xbac5088152822b 0x6405d804710ee))) (q (q (w 0x172c12786ae82e7 0x1db40bc88170b86 0x1b34368896311d2 0x5e436d41c58ab6) (w 0x45c32f88e9131e 0x136c4ce87370e5a 0x9642cf83e907ca 0x2e4438875f0822)) (q (w 0x20a212cc55b0252 0x205c35782d71592 0x1a9432f88e902f2 0x9642e187730ed2) (w 0x3d432881c51372 0x21ec05c851102e6 0x454316855b0252 0x21dc1fe80a91106)))) (q (q (q (w 0x4bc43f8411008e 0xa6c00c804b10ea 0x54a0b9c0bb05d6 0x96600c817303ca) (w 0x96435586a91165 0x197c4748179102e 0x14443b987690cf2 0x156c094887b0172)) (q (w 0x21dc1fe80a91106 0x4bc43f8411008e 0xa6c00c804b10ea 0x9660b980bb05d6) (w 0x286c267895d1a41 0x13f21ffc29b0172 0xffc45986910196 0x11f614d83fd0172))) (q (q (w 0xbf46c08daf131d 0xff42ad80b908fa 0xffc459447d8536 0x1d143c988171366) (w 0x156c23e86c50cbe 0x36f21ffc29b07fa 0x205c4d984db07d2 0x1b4c3a088e90e66)) (q (w 0x172c65483ff0d9a 0x14440b982590b86 0x156c094841110f6 0x11c43b80a91106) (w 0x21d4175812f10fe 0x18b400c80bb0096 0x3d41c34115822a 0x20a43bc875b1876))))))) (q (q (q (q (q (q (w 0x21ec14d811505ae 0x2a4441855b0252 0x4bc43f804710ee 0x2ec025887505d6) (w 0x11dc09140198032 0x1b244728556808f 0x12e07e8c1f0536 0x1cb208ac2d71061)) (q (w 0x121c1b289c713de 0x144408a804a825f 0x4bc208801905d6 0x113c2a7404b8176) (w 0x28d417e866f0dbe 0x28445148ce3191a 0x12c0358779099e 0x156c07e80b90822))) (q (q (w 0xbac14d80190d92 0x160c338404b8176 0x48c18182fd0dbe 0x7243bc8a11191a) (w 0x1b2407e80b900d6 0xe5c3d7412f8536 0x1a5442786cd038a 0x47c02c87e70ca2)) (q (w 0x1b242ad80b90246 0x17f450741738536 0x5e455183650bba 0x19bc4b188e90f5e) (w 0x9662ad80b90ce2 0x96408f80cb02e5 0x22ca0b9c12f01fa 0x19bc47182c704a2)))) (q (q (q (w 0x406588e7023e 0x101c41940018536 0x35241fe8a630e4e 0x9443ec869106fa) (w 0x237466682c706aa 0x19bc3a088e911c6 0x156c07e80b90ce2 0x966097829b0d92)) (q (w 0x1b340e287411551 0x1f9c3288695109e 0x48c08f8059055e 0xc0c17e800104b2) (w 0x12c097811502e6 0xa6c05c85110d92 0xbac05d801901fa 0xfe440c404b8ab6))) (q (q (w 0xaac1098a7b1bc2 0x2a40028811042e 0x321c00582eb055a 0x13c400c844d0a5a) (w 0xb5c62c882c8017 0x4c432741158096 0x71c0d88783086a 0x1abc4ae867f11e6)) (q (w 0x79446e80b90d56 0xa6c07e88e3058e 0x4c662c8898825f 0x13bc26b8b13091d) (w 0x276432886530e42 0x71c30e85610196 0x15542ff88171bba 0x2cb4098812f05fa))))) (q (q (q (q (w 0x238c39b891d18a6 0x19bc33c896311d2 0x45403581230ce2 0xa6c05c85110096) (w 0xbac05d801901fa 0x215c1bb8a848097 0x326c1b583bf0866 0x194432284ef0dce)) (q (w 0x71c30e85610196 0x15542ff8817131e 0x314c596812f05fa 0x258c47488e30df2) (w 0x2e4338866f0cea 0xdaa08ac06b0536 0x1db46e085cb078e 0x5ce13c84150df2))) (q (q (w 0x205c30e8561091d 0xbf40c681730f1e 0x158448d41738bfe 0x17cc2cf8703090e) (w 0x326c21981730822 0x1d7439084ef0dce 0x276432886450d12 0x333459683310fce)) (q (w 0x1ac14d80b911c6 0x319406980cb01fa 0x5ce2ff820f022a 0x215c107c6ad1609) (w 0x313212cc5f30902 0x25f4328845709de 0xefc247837d0866 0xaae30e86e70e3e)))) (q (q (q (w 0x7a45b185c10411 0x964155864506fa 0x1bcc40b861d0ac2 0x17fc0b987870d36) (w 0x1ac14d80b905fa 0x319406980cb01fa 0xdf41df4173822a 0x82469086e513b2)) (q (w 0x4bc36f869b0de6 0x33d212cc06b0172 0x9dc0e18c53130e 0x3446ea891c8557) (w 0x34c0658258870f 0xaac08a817318ca 0xa6c07e806b070e 0x6405d85110262))) (q (q (w 0x20b208ac04b05d6 0x45662c811505ae 0xaa2098c4871801 0x12a40094173860a) (w 0x96605384e3193a 0x344182896d0551 0xbac05d8da50fca 0x17dc29a81150ab6)) (q (w 0x5ce0688172872f 0x327422583cd0025 0xf1e0638dfb09d2 0x280433783691531) (w 0x4c21087a91046 0x37ec2748c9d0926 0xf1c2dd80fd1682 0xb942fd81730fca)))))) (q (q (q (q (q (w 0x16ec1758511072e 0x2ec00c804b0302 0x17dc29a81150ab6 0x126c09889a8872f) (w 0x156c20885cd0bf6 0x2ae4266884c8263 0xbe41a7826f0b96 0x10440c080fd0552)) (q (w 0x39f2154c55b0252 0x6407e85f90bba 0x2efc38c82a90176 0x62409882e5067e) (w 0x20c41cb882b0096 0xbac00c80fd022a 0x17dc29a80b90176 0xb1c0bc8c188553))) (q (q (w 0x197c4748235199a 0x2dbc37e86f50daa 0xaa406380cb0232 0x4a40c485cd0262) (w 0x20c41cb882b0822 0xa6c05c85f70a6a 0x6402582eb01fa 0x4a608a855b0176)) (q (w 0x1e3c18a848f1639 0x2d0c3a087450ed2 0x1b7c39083a50752 0xbf40f480cb13b2) (w 0xaac3848637070e 0x1ac0e487790eb6 0xa6c05c81150252 0x16ec05d801901fa)))) (q (q (q (w 0x2842025c04b05d6 0x11a430f8c3b0eb6 0x11644ec83770e06 0xd942ed85e1140a) (w 0x1e4c1aa873d09f6 0x32c3e2871b0e92 0x156c31b87090392 0x45607e829b0172)) (q (w 0x78c16389830da1 0xa6c0fe806b0016 0x2ec2dd80fd05d6 0x12c4498c090032) (w 0x2a40258a770152 0x348416f89048017 0x1cfc66a8d8106aa 0x1592094c69b0d7e))) (q (q (w 0x237448a8bfd012a 0x1d6c0f489d90252 0xb9424d8ce3109a 0x1c2420888b90172) (w 0x18dc065806b0be6 0x6407e82d71072 0x12c449800b1142 0x2ec175829b0152)) (q (w 0x1bd43a084fe8253 0x1c0c44d855d06ca 0x23745968bfd13b2 0x17cc20880b911c6) (w 0x9bc17c8b208263 0x1a6c35f8cd51b02 0x32c3fd81290262 0x18dc38481c916c2))))) (q (q (q (q (w 0x228416b883900d6 0x12c44988b90016 0x3f405482eb0536 0x230a005c0bb0032) (w 0x12e054800b0132 0x149c52385a30bbd 0x22f41ba81cb077a 0x2ff42a984f103c6)) (q (w 0x2e446e89bb16ee 0x126c45c881f01fa 0x2e0c2ef40998326 0x291c490808300f6) (w 0xa5c4ed8a890af2 0x26433789df0f7a 0x34c06887fb0326 0xb5c41c8a9d018e))) (q (q (w 0x230c298804b05ca 0xbac449881f1172 0x2ec00c80fd0152 0x33543da404b8016) (w 0x15e41a7826f009e 0x2a22027c1fd055a 0xbac02781cb0692 0x2ec644806b0152)) (q (w 0x1e0a027c019089a 0x2e4355895d137e 0x13a041c0d301fa 0x20c45887f30a62) (w 0x12c001800b18ca 0x6407e82eb13be 0x277c62987a50176 0xa6c337869b0d7e)))) (q (q (q (w 0x6400180fd05d6 0xd5a001c04b0176 0x14c4296889d0e12 0x2e428880031c6a) (w 0x126c00580fd0536 0x13541998331065e 0x2ec02582eb0032 0x14c429a88348007)) (q (w 0x26fc427404f8016 0x3f403080590f06 0x16241ed8e248107 0x31fc49881e30133) (w 0xd41be879f13a2 0x1aac3c189d90e32 0x113405c85110d62 0x1354199833101fa))) (q (q (w 0x126c2fd87870786 0x34c0658e350e56 0xc0c6ae861a8153 0x2a404181208253) (w 0x19bc24d80fd0a22 0x4a433586950d56 0x17ec71a87870d7e 0x135419883330536)) (q (w 0xc02782d71062 0x2c00c80bb05d6 0x2c5445840038096 0x314c09740838016) (w 0x99a054c29b123a 0x1c6c3a48b410926 0x31c06587c50fee 0x18dc38481c9070e)))))))) (q (q (q (q (q (q (w 0x13c447889d00d6 0x20c2fb85310a5a 0x6407e82eb0536 0xc025800b0176) (w 0xf34174400385ca 0x112c22284df0966 0x2274001815b1562 0x2c05d801901fa)) (q (w 0xc06b888e8007 0x31c06587c50e92 0x1ac31b87090392 0x14b402788b1113a) (w 0x3f4175829b0a62 0x2ec00c804b0016 0x158459340038bee 0x12c428a88288017))) (q (q (w 0x281c6d940198926 0x36e4433404b8f52 0x2f22027c0030986 0x10cc32983ab1822) (w 0x17ac2fc87050772 0xa6c666832f0c7a 0x20c441282cf0066 0x27ec001882f0706)) (q (w 0x1d0437c87511786 0x1c6c38987170daa 0x20e4606845b0b12 0x13c414805b06f6) (w 0x20bc29b882d09da 0xca041c4930006 0x124c13140bb8636 0x2a2206bc80108b6)))) (q (q (q (w 0xcbc0f1851d1252 0x3f414d8ccd058e 0xd743d482eb052e 0x35c38d86d50cf2) (w 0xc417837b1002 0x35e415882901fa 0xcbc4318bbf1071 0x235447386770926)) (q (w 0xb3c01980d1184e 0x20ac06b87e5030a 0x20bc1bd862d1062 0x35e41480fd0006) (w 0x377450381811869 0x2ccc41c8305070e 0x3442fb85370106 0x20a407e82ad0536))) (q (q (w 0x2d02097c2eb01ae 0x4bc3f285f70106 0x11cc41480fd01ae 0x61c4d7404f809e) (w 0x1ea43f284130916 0x20045cc8297061e 0x13c41d82f90bf6 0xcc14d897a8107)) (q (w 0x35e16c87c7059e 0x35a097c0b11059 0x20ac027883b0bf6 0x3a045f640d78fca) (w 0xc22280f10062 0xb3c02d8829086e 0x16c41482d91ada 0x20b2098c4f51072))))) (q (q (q (q (w 0x4c641c81310576 0x9b437c80910095 0x154c2c481e30e2e 0xdec66580fd193e) (w 0x43401886e28097 0x6242ce8179821e 0x10dc3d48a070826 0x2440bc817683d3)) (q (w 0x20a421b87ff03d2 0x20c1a28a890096 0x2eac41786131002 0xa6c001812f09ea) (w 0x11cc16780330326 0x35c027883b1056 0x1eac414404b8262 0xcbc0ba84d50107))) (q (q (w 0x11ba0bac83b1002 0x23a438287370252 0x19e41b2837912c6 0x2e0416e8a350ce2) (w 0x2e64209818906ba 0x14741a787a9140e 0x20c441280f302ea 0xa6c09784ed1002)) (q (w 0x17ec001882f18fa 0x11cc16780330326 0x35c027883b1056 0x2f720bac04b0262) (w 0x224249809f0cca 0x5dc0bd84130312 0xd1c09b87a9140e 0x20041378b99052e)))) (q (q (q (w 0x184466f40898326 0x10dc4c284bb087e 0xcbc19b84d51052 0x12c0ba8089069e) (w 0x184c23982cf0326 0x35c415804f1076 0x4bc27a8bab0262 0xaec599404b8006)) (q (w 0x318c6a2404f859e 0x12c0d08dfb13ba 0x12dc00c883a8097 0x20d4001882f09c6) (w 0x219200cc1a10096 0x158400f40898caa 0xcdc557409f8ab6 0x1eaa06bc31b054a))) (q (q (w 0x4be40088ef0926 0x27c1ba88db15ed 0x10444e3872f132e 0xbbc097855b105a) (w 0x27e41a8003086e 0x307c26b8ce111d9 0x27c41480fd1b0a 0x20c441286b10dd6)) (q (w 0x27e001882f106a 0x1cdc12686d51371 0x7bc20889c717e6 0x20bc41a809f0b1e) (w 0x27e17e83030006 0x24fc41484930e21 0x17e42ee812f9282 0x12c00c882b013e)))))) (q (q (w 0x27e167803308e6 0x17e400c812f1055 0x26ba097c4730bba 0x20ac04f812f0822) (w 0x27e02588350032 0x20a407e8d851485 0x8406380cb1292 0x20c441282b10566)) (w 0x8614d8003105e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614339893546772234066331958608314387),(1,2040039),(4,981900731069595794),(5,21104030014093391959346481738845511724),(7,119860593524871),(9,131956026753228),(10,1966243),(12,136904298528808),(13,1333088032240345093),(15,12102523333613684621382),(16,3434653709727249282462127361315150826439966745),(19,515044718053547161499015979150),(20,68916446482411162749247630),(24,1720453),(25,1474612),(27,37728668508700704392643821735495566170989969915948),(29,1148557009375174818),(35,119996218070688392208891922),(36,8191250689517230932103),(37,136905372270632),(38,8191250689517230866567),(39,1139547611097473192),(40,7305658333200229924999),(42,1477242804882251783),(43,10330568516987066195975),(45,139103523110999),(46,572019281996030039),(63,6936754982421794029701),(65,999891487125323816),(67,515044717463179285298995593348),(68,314474553079777631738687881296),(70,36391186522030295863961056291794813060),(74,210015244501051),(75,594278925196855526843680432263),(76,70126220897272134661693519),(79,77078208235654780293546016),(83,123708816728209),(84,8377397775155182643885397751701529),(88,16712081637),(89,1270064574820999191),(90,1139537711398584407),(91,999917325649092740),(92,67),(93,12684861492),(95,15436669071),(96,12081062043),(97,116010960257179),(102,262463237855265752723526688774),(107,137451504312477),(108,122056328028307),(110,118209647976595),(113,846763051877277829),(118,10537312308),(120,810733705035423879),(123,1139543212245262498),(129,57430950030624209373372557),(131,105016045355165),(138,309519165886913837020068782105),(148,114859316620756203868667949),(153,2576145827664243249198766473338924),(157,118210050556051),(159,6288118967999384568070849650982934),(169,136903559659560),(170,67101913865685123478986894),(171,8892371100950639263949),(173,1794196),(174,1148554259388358860),(175,56825601668094157741260933),(179,26297088199798911525781511),(181,188022797295623),(182,1004406081533935756),(183,11363757328497979400217),(184,12987016787982039588881),(185,4612235516959112011801),(199,9408825870374407446678),(202,1117016416606322845),(205,139104395993241),(216,51509734987502575367690101888523583492),(217,76775681921134053354365090),(218,9335137996365679403184),(219,218259904036963),(220,463926290983329833),(221,4612194980714175078429),(222,9372081023009488036003),(223,17613609726801040847736056702350442500),(226,1000349550337257283003001471029),(229,623994626140793147029099659421),(231,138555177050236),(232,419248647526212502388084480795719975976966),(233,732948758531360015135107252228),(238,810742502202318980),(239,1026915284316102788),(240,1026919682362613892),(246,2150190453584585897409895756611588),(248,463898251557543943),(249,88859811084653856798482455),(253,95668787273862),(256,8412152194057900466201),(262,29319845686869884097708052),(263,262473514794756239832709087236),(264,37480611392548597035008028),(266,14056981996249889415216),(268,10957937993567776972841),(270,626472622171562597210433175604),(271,17114603728),(272,119996218070688392208900116),(273,102266259734690),(278,38387527307363277749952537),(279,37480611392548597034950684),(280,1040449725516685447),(283,539028372989374369486206884551102074175520),(285,69219341984059482428383380),(288,918838238302544004),(289,1085491220153868433),(290,138554371768461),(297,170427658133519),(298,14093884496541143916583),(299,123324527485173324740878398),(300,9408920465208237072529),(301,129359121261711106125381646),(302,42207532655818064186526375102639046791),(303,38387305766268417840873500),(305,1148550411030118557),(306,76775645027646455489872070),(308,16980090932),(323,8892267488468502978696),(336,1878070867628875802),(337,93695662009124756369096708),(350,881451091072472774498098520085),(353,37783433282871452972195881),(358,1253428),(360,136905104335045),(361,4169428084752600719427),(362,139104395477149),(365,136350717378613),(368,4686022494356817559590),(369,1720444884831576111),(371,4686022496006420693039),(373,2039860),(374,14899929286),(376,14020097521897922011165),(377,8560329707623598899333),(378,34156213174253781957345348),(379,8412471971076014710824),(384,31133566489221897969254408),(388,4686035996358532907030),(389,11438305440071300743187),(390,103915527094324),(394,202326246514785),(395,1139536611484385437),(398,314474553079800149735885086768),(400,16980517037),(403,1085494519158710445),(406,1135011022027219100),(410,1765480327390117934),(412,140200551743650),(414,139104865804414),(416,9408839379524223475862),(424,122060220809351),(425,1585389670891126816),(426,7221384604042931439805398318759940),(427,8376949636931804880066890956980228),(428,3689794720588882346055),(429,887298196832829572),(430,1261061223655587857),(431,950348591616016516),(432,124804368744580),(437,1459221259950268420),(441,125358017388676),(449,56630687506439),(450,34155733486812333420478472),(451,37780887443024900887068680),(452,999917328870793351),(455,117661570228358),(456,126457663250566),(458,124825391359385098214801449),(462,1135025312054083607),(469,15053020595190753755202),(472,1116978473051824149),(474,262463237744553761984097738756),(475,1040455772629491847),(476,15385134050510213914643),(477,139103322169497),(479,12102523333613012975620),(481,114860939934234693262360653),(485,129661279064764051601522700),(491,14093884498192760496175),(494,8191340761509778399374),(496,1720444885033271343),(499,1860056472676393039),(501,16980590773),(502,128452427041132916653998094),(506,131951932645510),(507,463926290513469462),(519,132503903019069),(534,131956429430928),(535,1482899),(542,14698602646),(544,8744788131264694026421),(562,8783050970065341332007852102066198),(568,572019280922140720),(569,327704),(570,15495837029652341907482),(571,1787965337627672585),(573,118211594543254),(584,307041169708493860410606764060),(593,2150173131189928839054456693186604),(594,311992929939422362203222278210),(618,4686035998007800348697),(619,8276094665860639745236720230613024),(620,1720506457818898526),(629,37480722248663321169739820),(631,222108194734179),(633,122060220784775),(635,1148550411634647254),(636,12102032430256030425109),(638,1387137825576951828),(640,8191210138978240045198),(642,1873545276493602836),(650,572019281996005463),(652,7674764372902751207569),(653,279807698139001511263187812377),(669,210015244632123),(672,72846303883324159557943441),(675,584376917884746612275928268968),(678,631422266376491896438263136413),(680,1387212592636117012),(682,1387177408666705956),(687,2576128491667288936085707345477676),(690,65804250032558405567460275649184743465),(691,1085494519158989007),(693,128462463042712374295805999),(694,574473998380409086857487581209),(699,9408807840581996822660),(700,132503903371409),(703,8449626711987857039533),(704,7464738912279247243005853398540305),(706,1135039063399170220),(707,140203907670238),(714,14093884496543895789647),(716,1400633229484130312),(717,945896811412547764048678862926),(723,140203907473598),(730,1080995317645164718),(731,1144046262788145326),(732,1144045712428351662),(734,38388006895683748143300637),(735,1589840493758890006),(738,8032705751221024314995692940820509),(739,986406527840714899),(743,1148550411768438946),(755,14899929223),(761,436896997912526856),(768,14905446626656480772125),(769,1540401502701821959),(785,1139540462526840982),(786,4237626170582651432904893260144566382616428548),(802,1751936540138848260),(803,8191210140627708854419),(804,1769950938648330244),(805,7674638256168252833927),(806,140204713033918),(808,1823994134176776196),(809,1842008532686258180),(811,15385147558008749203476),(812,209460992057364),(813,463922444504473622),(814,3514653),(815,3547445),(816,4685936921012739637289),(817,3514641),(819,126033542186047456325828627),(820,1751958533056086060),(821,1769972931565568044),(822,1612345298024652847),(825,2892057),(827,3514649),(828,3547417),(832,3350811),(833,548888),(834,1715933587817988144),(835,3547421),(838,3318049),(840,252559716987521837668862312452),(843,3252519),(847,3579078225696647258134),(848,3481897),(850,3547433),(851,1085464827848269972),(853,1783483730447679532),(855,1819512527466643500),(856,1842030525603495980),(857,1860043276791988246),(858,14794766178158820032578),(862,1333122117302255641),(864,18135842874288826065534996),(865,2576175538829833561149505236582446),(868,3726481021159518445573),(871,3137847),(874,3547447),(875,14942340130748496445506),(876,16980148412),(878,123314344715807602564980802),(879,262463237744544753136515039236),(880,1148544913673674942),(882,3252549),(884,125908712800453),(886,252565762797351157964002607108),(887,1026900988382969956),(888,277331515939669825596911108140),(891,1481746407194722384),(892,3481929),(893,797226205023707276),(896,224307217989731),(897,14610298737421724516418),(898,1878068121400131634),(899,1945622115810689074),(901,131951194325124),(902,963850593599782998),(903,1035908187637710950),(906,3449175),(908,3514711),(910,684627416702812184),(913,123709756670112),(916,1008886589873487968),(921,3514721),(922,2576175538225075449395465035399212),(924,16980517083),(926,13134568224770857803817),(928,3416421),(929,3449189),(931,14429692057),(933,1117020816129425449),(935,3449191),(936,3481959),(940,2271899778577775274351287710793772),(941,3726481016212118839321),(944,51177427936563469212387987540404125700),(949,1477224662806372377),(950,3481969),(951,136354073264332),(954,1860053722890649650),(955,1026940575633997972),(956,4612194980714644938793),(957,125908510998661),(958,1139542662422732960),(960,139100905914530),(961,14648255077280829849604),(962,140204712902818),(964,6936718953624775065733),(965,1148557009308385490),(971,34156139261143708042731537),(978,10804756496),(979,34156139337704901708029969),(981,14899929250),(982,62871706577752443885592712),(983,15385147566807593812028),(993,123708950970513),(996,1144046262788145343),(997,138554573168781),(998,1878069771338743868),(1004,1711436585126060123),(1009,487303126926414804873430394193598350737452),(1011,14499438108649850052614),(1012,31133566403653505653219348),(1018,15089828501747556081668),(1025,140203907317905),(1026,6530877071554545590414),(1027,6936696433976565350513),(1028,64987510873690423223910425),(1029,8301958157414907936913),(1034,80273342496820),(1035,1711436585125765173),(1037,61147003104704680988997221355635703874),(1043,139104865452158),(1049,4237311749177297981555786200275051154778791982),(1054,7895909108658213396501),(1055,11602029745596728857628841806401344117648094756905),(1056,103366241058963),(1057,594281345004146879235148103814),(1060,10330415388002196004872),(1061,188022797295635),(1063,93702598165043754723098630),(1064,33854018585804027250196524),(1065,9408920463559774961814),(1067,1477242806694608904),(1069,3579082725450399875080),(1071,9334908288591199469713),(1074,14093884498193834369118),(1076,102266460979345),(1078,136349240836228),(1079,72845344589573134576918664),(1080,1787965337627713540),(1081,1657454962584191024),(1086,1657386792661942317),(1094,12987070831177568067609),(1097,138555176222816),(1107,14647106646730057334788),(1113,262474118076930293647676858374),(1115,15369216133),(1117,13429734148748914237484),(1118,56826646987983072070371289755791048708),(1119,38388006967746293205286953),(1126,1540287703718486098),(1127,29319919527894322736472084),(1128,1720444885033271358),(1129,436896997912608790),(1130,28412966809682178847457300),(1131,28412966809682178847457288),(1132,108313439240333),(1134,3383639),(1135,2810185),(1136,1585329197751713824),(1137,3383607),(1139,2287634973514098982932),(1140,3416445),(1141,3121505),(1144,37783433323428041827393568),(1146,51510160965148391581751650419803832326),(1147,14093884498193834369086),(1148,3468379719917845553172),(1149,13208440776058035019817),(1150,983018086153642805922355101700),(1152,1148550411634614491),(1153,38387564200849228427501593),(1154,1544804497485185046),(1155,567659611894114294978831787170373013356594),(1156,1540282755446104086),(1157,2056340),(1158,1139543212782297220),(1159,170428463489046),(1160,17114833132),(1161,17114521753),(1162,3383679),(1163,3137917),(1164,3121521),(1165,37783433377478385121067088),(1166,11363757328498918924313),(1167,4058747622506614882345),(1168,12819202210),(1169,1605653),(1170,17114833084),(1171,16644317280),(1173,38388006967749042118574128),(1174,1253416),(1175,17114833077),(1177,3137889),(1178,1724931989905735712),(1179,2089185),(1181,17114521750),(1182,4612122919274396909628),(1183,17114808542),(1184,17114808535),(1185,463918595072901145),(1186,3210012724991264759828),(1187,115465033918161135642271766),(1188,1761428),(1189,32038674262801896899411984),(1190,3121511),(1191,7010469897823791005838),(1192,855783446613852305),(1193,38388006967750141026107440),(1194,139104396026044),(1195,262470492037476332793191841836),(1196,896315842521899142),(1197,140202833264782),(1199,16980025501),(1201,3416373),(1202,29319919505397767626555414),(1203,16979435581),(1204,3383655),(1205,7268863929742976516229),(1207,3800484181234002862121),(1208,1139532766213980314),(1209,11474446833129337110566),(1210,115465033918152339079282710),(1212,2576175537922622588514282166984740),(1213,37783433305389451108917273),(1215,1391681012522254396),(1216,37783433282875301464145940),(1220,42207532655818064223487422742362464392),(1221,628941247698974383220416757902),(1222,75864707303714712369528861),(1223,169328817643540),(1224,14020097521898996146268),(1225,2271904730338006202848682145497134),(1226,17114710241),(1227,3449161),(1228,3579091739247529984008),(1229,38388006895683750760792096),(1230,3579091732649788833800),(1231,130870131137938629264220189),(1232,4686022485557972975654),(1234,16979828884),(1235,76171182117838041390874820),(1236,37783433354953239219109968),(1237,1589839394113216572),(1238,1589839396126556220),(1239,37783433305410893599178784),(1240,169328817643556),(1242,17114554525),(1243,137453853434013),(1244,170428463489062),(1246,1044961022798831685),(1248,4686022494356817879087),(1249,37782916796576829731733536),(1250,96767761178685),(1251,1585329197751697440),(1252,37783433305411993916112928),(1253,29319919527919614054105110),(1254,1148555905367113890),(1255,3468379744108309430294),(1256,3468379737511440990233),(1257,3514697),(1258,1612356293946564646),(1259,12987016787982039621649),(1260,1787965337157812228),(1262,132506252320928),(1264,9335137994714465665188),(1266,1477242806694625288),(1267,12101573072442370629657),(1268,1148541614467727495),(1269,1477242806694625348),(1270,37783101282034714921107488),(1272,9408654724793481052317),(1273,34156213174251582665654304),(1274,20771479608898340437385978775421034521),(1275,4169401060404446363656),(1276,4169401061503958286368),(1279,3800484180132679155720),(1280,4169270419178391765009),(1281,71333560125763489279221905),(1284,29319845686869884097691656),(1285,13024369627894126944264),(1289,15101255840),(1290,3800421130838011592726),(1291,14094147737),(1292,1261030437799796743),(1293,30527332525343723378384916),(1294,1002816059063645395572853194758),(1295,1396172512890789910),(1296,1720341),(1298,1044961022799282309),(1299,1860034479557951510),(1300,1261030437799796758),(1301,10330415389651463372805),(1303,103364831715475),(1304,1148541614467727558),(1305,62870636653085369849487502),(1306,2951794321361308139528),(1307,15369142405),(1308,999903581619470359),(1309,10920927384338228887577),(1310,226504093499400),(1311,139103322202327),(1312,594278926303732231058777817224),(1314,1212563),(1315,986391683225854100),(1316,180333933830214),(1317,14020088513050473963612),(1318,124258908332187),(1319,14020088513050473570349),(1320,1585320401457348685),(1321,34155954870293305429254226),(1323,13577312604388260651025),(1325,34897455101275552221723189660698893114725278105644),(1326,1212485),(1327,1661854653530554376),(1328,14430011540),(1329,1540298698364862486),(1330,14020097521898996146236),(1331,1085498367650930864),(1332,1337586683192967176),(1333,1333091880732508185),(1334,1612349146651058246),(1335,15237506057473788264470),(1336,1477242804882251784),(1337,1148531716178313370),(1338,74961001721437225607209108),(1340,3137895),(1342,6936754982421794029713),(1343,1607853794636169276),(1345,14430027926),(1346,262472305979671133941301526556),(1347,508966136084504593),(1348,103915527094429),(1349,13208377720165357707305),(1350,76171182117838041390915780),(1352,1860043277261791273),(1353,4612122915423555657753),(1354,34156213174254881468710950),(1355,21104030014092485154287791127778426921),(1356,1022576859608056048776135254020),(1357,38388006967746293204910118),(1358,314468810091766570104551317524),(1359,16712081577),(1360,1085491220154278048),(1361,14020088513050473963580),(1362,1071983720074371111),(1365,140202833830078),(1370,1139548160853319868),(1371,1080981565830127687),(1373,125359024078980),(1374,139101979844765),(1375,1477242804748034056),(1376,1139534414541717664),(1377,38388006967749041380261936),(1378,9408970012505484394658),(1379,4686022496006085001257),(1380,10920927384338631565337),(1381,1612345298226176041),(1382,7748791668935346780246467230171215),(1383,8855121781692070961176),(1384,1148555359436652719),(1385,17114554558),(1386,8855473062466562695209),(1387,3468379743010139848712),(1388,139103859155163),(1389,1720444885033402430),(1390,1819512526996881452),(1391,1396256087116570646),(1392,1130533264211607716),(1393,1148539962448511138),(1394,12987079838376621506589),(1395,10330361346456203501573),(1396,2287612460464636895254),(1397,72541157559089942221217816),(1398,2941239),(1399,9335174030110768922792),(1400,136354408882380),(1401,139102919516317),(1402,3023129),(1403,125908712874190),(1404,136351925542928),(1405,13577312588992816218159),(1406,1148550411030200482),(1407,122408425186410819356295234),(1408,119688342092277903713206338),(1409,1040453574143393927),(1411,1787976885251268612),(1413,16980402364),(1414,8191210140627239051399),(1415,17114833118),(1416,17114833111),(1419,1612345298024710185),(1420,9408884439714182652111),(1421,314474553079809162983594713168),(1423,34714098371530974360876913147404806476809793323014),(1424,140200350449821),(1425,1117010919182401686),(1426,14942159953224739758086),(1427,314468809833471633322033012780),(1428,10367579136663048814640),(1429,1720545490481061935),(1430,1396163716596441095),(1431,140200350449824),(1432,53199119357155448965939336),(1434,12987016787981905797152),(1435,14429888669),(1436,136353871487108),(1437,1711436584052031547),(1438,33853833920188962826453008),(1439,76170812710020874381303895),(1440,15101313181),(1442,170427591024662),(1443,13577366650332836921392),(1444,1012719580152844817852717539348),(1446,139101979844796),(1447,108211847827261846859669536),(1449,9408924972660920287408),(1450,76473413554704755757129876),(1451,1603336998251470853),(1452,1062975421308903557),(1453,1477234009930588168),(1454,119860593066117),(1455,14428971029),(1457,1477224662940590105),(1458,14020088513049668231213),(1460,3579091736498683510792),(1462,7305658334849832984711),(1464,14508622630532926236950536),(1465,1148550411634647175),(1466,118210654806173),(1467,1860038328989302809),(1468,1585320401457242144),(1469,1540312442730110998),(1472,2951785314162053398536),(1473,8892262985418631422092),(1474,13577366650331427348521),(1475,153933305774087),(1476,15237582624166085640233),(1477,981902380337037398),(1478,3579091732649654616072),(1479,1148548762098712766),(1480,1860038328989302806),(1481,122060220711062),(1482,64983341896018965379096584),(1483,1117010918779699332),(1485,999917328869679127),(1486,34155733495824480477560849),(1487,1540282755445891091),(1488,29319919473846178935898120),(1491,15385147558008749203492),(1492,7464206541842064321420503518871568),(1493,15436906723),(1494,139101375537300),(1495,115154353777909426801123369),(1496,126045163959114853190877234),(1497,38387896273767753061204000),(1498,1720444885033402462),(1499,7564011834922329342097),(1500,140204713058509),(1501,596754201993243226928542097553),(1502,6493974569610130817159),(1503,1059714759403766823952855539732),(1506,130307430326404),(1507,421967749342159459622477478531062644752388),(1509,125908712833230),(1510,57127722442533372173582472),(1511,1117012568382750917),(1512,13577312588992682000429),(1513,1040449725517127830),(1514,38388006895683748143276049),(1515,131407076188294),(1516,131407277514886),(1517,1585320401456832529),(1518,1585320401456799761),(1519,38388006967749042118557776),(1520,139105000104165),(1521,1148550411634221218),(1522,15101255833),(1523,8892375604549595537584),(1524,1540298698834763798),(1525,49183707736378315734712009431451901968),(1526,1035946125889290374),(1527,1612350795918622799),(1528,38387564200847577482436649),(1529,34156213124709237045723168),(1530,309514329740872988338164072470),(1531,14698446996),(1532,8892375605649576943782),(1533,1085497268072390820),(1534,1540284404982276118),(1535,1540287703248216083),(1537,1540287703718486038),(1538,17114833053),(1539,1657421977235603564),(1541,56826646987983072070380302455355416580),(1543,38387896287284599861264464),(1545,1761476),(1546,1477242804748099601),(1547,226504764604424),(1549,13209409119247152169047),(1552,4612194978516762591264),(1553,99136086663489996751970329),(1554,15101313177),(1555,10330568523584135995417),(1556,37783101282018769385103380),(1557,963853893275631753),(1558,1148550411030347951),(1560,136905304703000),(1561,9408879931165612040358),(1563,8301967182757513920662),(1564,1148555360108077278),(1565,309517048606306346713332465668),(1566,1860038328989499417),(1568,15385147558008279416877),(1569,16980476061),(1570,131957436235919),(1571,16980590749),(1572,140203706294462),(1573,140204712960173),(1575,138003609215111),(1576,1855516035382657044),(1577,11363757328498919055401),(1579,1013409432498028692),(1581,36875853429412795251048468),(1583,123709957996701),(1584,1711436584522055740),(1586,1261055727171215380),(1588,140201759989950),(1589,1540353673946349590),(1590,9335083945472294289560),(1591,16980254925),(1592,1148557009375518910),(1593,1148550410560356509),(1594,124826276812123779587629078),(1595,1337631219118637104),(1596,140195182403647),(1597,1135039063399170237),(1598,572024229797994543),(1600,238047623168022),(1601,12987070839973862440989),(1607,14508622630536774728990728),(1609,131957302001805),(1610,37783101282034714920910880),(1611,16845930644),(1614,15101190304),(1616,170430141087763),(1617,140204377366732),(1618,1148555359436914863),(1619,1085491220154261664),(1620,1657386790648406055),(1622,314473646385412920766806753312),(1624,1396185707030372393),(1626,1612345298024448007),(1627,8412679160296561352741),(1628,1657386792662081584),(1629,1008926177124515936),(1630,262470492037476332790507159556),(1632,11363649242107862130708),(1633,1387164214124421140),(1634,1585335794821341216),(1635,13577312605488510918735),(1636,119687567288493311217205314),(1638,1396163717401845785),(1639,3726512548007251353608),(1640,2535563670948496279326199803977774),(1641,1148550411634647206),(1642,10920927384338698674184),(1643,1071984270166999175),(1644,1585329197751713884),(1645,1396172513494868009),(1648,309519165997544756919495245870),(1649,29319919473851127208026134),(1650,1062977070778040357),(1651,103374594950228147397926934),(1652,999903581619535899),(1655,9334836216703174738065),(1656,1761413),(1657,2251609936497299083896645445173292),(1658,1333091880732491801),(1660,279808000370424893023302664236),(1663,13154623641),(1664,1466516),(1666,314474553079809155285872091153),(1667,12987079838376689066064),(1668,12987079847173117673559),(1669,10367565622014466637846),(1670,11363649245956354228265),(1671,140203907621009),(1675,8781695141208057848015),(1679,572019280922140680),(1680,14610330271413866733609),(1681,1711436585126035507),(1682,11363433064927097757716),(1683,1148555360108077246),(1684,1477228511097069575),(1685,1612349146650951721),(1686,1396145024831709222),(1687,9335183037310225391812),(1689,8707800064226497896593),(1692,10805313560),(1694,9371981886633818791961),(1695,1148544363783618662),(1697,10805313564),(1698,981897982156013608),(1699,140203907596463),(1703,1076480171736342663),(1704,38368834028402258560458010998061378164864372252698),(1705,8781695141208057888974),(1706,13577312601638340788271),(1708,139104395575458),(1711,115465993148859566883962927),(1712,180326148710470),(1715,15827815377532200001548),(1716,12101573072439082024965),(1717,1724939137335214118),(1718,139103523496093),(1719,136349710737540),(1720,1117016417277452433),(1722,136354543165644),(1723,61146779985817524438604509915531132972),(1724,1116971878934913049),(1725,7637744768020833730696),(1726,7637744766371566289032),(1728,1387164214594281513),(1729,1540287703248683033),(1731,1612350795918622767),(1732,9150657044827889516646),(1733,140204511453359),(1734,1544778657351016455),(1735,1148554259522642124),(1739,63477573957288180182837350397078986774),(1740,14647975838707079127060),(1742,93696400077055434808459286),(1743,51510140682745134901314672666249207830),(1744,12987016787981905371153),(1746,17114603677),(1747,986376289861664908),(1749,103364630315148),(1750,1117024113858846924),(1754,9187564042126802657476),(1756,17114734799),(1757,486445391383273513),(1758,311994441502579288907440308268),(1759,117661570228367),(1761,1035907085978312785),(1762,1121528814003601508),(1763,1148557008570015906),(1764,9408979025751919280290),(1765,12101573072442370629649),(1766,140204712779966),(1768,463918593730748438),(1769,940937797626638517488289628182),(1770,1391626030229389320),(1771,837764099563708551),(1774,2213847997219260776468),(1776,76775645027646455489609894),(1777,3800484190579449045033),(1779,11363433067675876753413),(1780,1540300897656692758),(1782,34155954870293305093259286),(1785,13208440776058034905129),(1786,136355616923801),(1787,1400689311288639550),(1788,3023159),(1789,15101288608),(1790,3210003713942310035476),(1793,14631420108),(1794,196819964190727),(1795,139654687866904),(1796,84122438516868),(1797,127558718603397),(1798,1286291),(1800,140204712976546),(1801,34155733495824480947347476),(1802,626464762272005048428536184977),(1803,1085471976418828448),(1804,1459221261091119108),(1805,846764701413154949),(1806,8191286718314249896081),(1807,62568921720526574835605640),(1808,1139536614974398628),(1809,1657386792662171725),(1811,137998642552965),(1814,734167012603887640),(1815,125358352932996),(1816,1387141674538803220),(1818,124830151204862002941583385),(1820,140204712960205),(1821,1148557009845264607),(1822,1261023840260243473),(1824,10330613578272711319569),(1827,3579060196456140087321),(1828,136349105725449),(1829,1031446924644434117),(1830,626469297182805269617078141080),(1831,9224389965832437317812),(1834,463918595072925721),(1835,56630687637529),(1836,15369609364),(1837,6641530511650326749316),(1838,51510160965155645874642697679431630870),(1839,1261089810957910024),(1840,1335320),(1842,15053020599039849799746),(1843,8486204919017993150497),(1844,1585320400316006429),(1846,1000348642941646050462498267156),(1847,15089733919008555704326),(1848,9334863232799689334808),(1849,1044961022799651021),(1850,140204511314015),(1851,61147023387114284271687726732105170990),(1852,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c06382211bb9 0x1ccc2188b4f088a 0x1b1c4b487750cee 0x20c441280210d7e) (w 0x4be14d8003105e 0x1e4c5a78d871065 0x2a52098c7370eaa 0x20a0bac1ef1a5a)) (q (w 0x10244f984930932 0x4c436a817512ae 0x185c18182fd19f2 0x20044188825025e) (w 0x121c2408003105e 0x1eac6c188288107 0x1d9c24988dd025f 0xbf467c85c313e6))) (q (q (w 0x200441286170606 0x121c2408003105e 0x124c09741318822 0x1b1c46e873309b6) (w 0x104409880210d7e 0xc41788010bc2 0x2382097c4870902 0x89419c863f0926)) (q (w 0x1ccc6c38b4f12ae 0x8435f86c712d2 0x20c2fc85ff0c2a 0x27c2408487025e) (w 0x20ac4008831104a 0x11cc02588350032 0xb3c0198003105e 0x17bc0ee850c8043)))) (q (q (q (w 0xf3429f8443116e 0x2a2404880ab079e 0x1f437d834f063e 0x55461580ac8107) (w 0x24c63487ab02fe 0x38340418d45098a 0x17dc02580031002 0x26d419f82cf05b2)) (q (w 0x6140c487e50f52 0x20ac23980210302 0x17441440218032 0x303c37482f68107) (w 0x1eac24984c10976 0x2004208805d1052 0x17ec41a8003105e 0x6441580211076))) (q (q (w 0x304c041409f8096 0x20ac001882f013e 0x20ec02588350032 0xc29f40218042) (w 0x1eaa041c5f70096 0x200456c8af70982 0x8441c80830bee 0x27e17c8e468107)) (q (w 0x301449284730fca 0xb3c01980191056 0x8441c80831052 0x8402e883a8043) (w 0x12c41a8003105e 0x20c41480191056 0x69c14b87ac8033 0x130c08686468043))))) (q (q (q (q (w 0x2bea025c193067e 0x131470e4083968a 0x4c664b8642825f 0x48200cc019106d) (w 0x2120aac06101a6 0x64c5238da7063e 0x10c73c4175875e 0x2fc03d8a33014a)) (q (w 0xdbc6d38776814b 0x64403c8a610ef6 0x7a659b803282f3 0xca11ac4c315f9) (w 0xb8c2e4424d854e 0xc9401942678b26 0xaa618c8032854f 0xca155c2bf0065))) (q (q (w 0x38401940e981d2 0x3be077803281c3 0xca15dc2cb0065 0xc4c01942a5854a) (w 0x7660ec8032857f 0x7720edc1db0065 0xab40f041dd855a 0xb2e194803283c3)) (q (w 0xcb2060c2ad0181 0x37401942cf855a 0xb765ba803281bb 0xca172c42f0065) (w 0x315c01942e9925e 0xbde1f5803285df 0xca187c2ad15dd 0x2564019431392be)))) (q (q (q (w 0xc6e4f880328633 0x393218fc2ad1c9d 0xab47384325855a 0xcb615685468653) (w 0xca19bc2ad18d9 0x2d64019413f827e 0x2d615680b48693 0xca1cbc2ad1cb5)) (q (w 0x15fc01943a59086 0x3c615680f08753 0xca156c9510065 0xc9c01943c79082) (w 0xfae2208032864f 0x30ea019c0d70065 0x2a941d040d7838e 0x70c15c43f98412))) (q (q (w 0x1d64564895687fb 0x1026033884887ff 0x1ec44a9827902a5 0x221420184210b16) (w 0x138c49b84e90926 0x1ec20a9c00310f2 0x29c41484031a0a 0x21e42c582d709d2)) (q (w 0x3cc64040a78006 0x311442b817f0dfa 0x13140c988750c82 0xc2dd833f1b4a) (w 0xbac14d806b06c6 0x221416b882903d6 0x263a217c00310f2 0x32c41da443f9246)))))) (q (q (q (q (q (w 0x199a1dac29b058e 0x21c44ec811b028a 0x1ac5358e051a42 0x21fc2c585170bc2) (w 0x21ec0e081c713c2 0x20a40f5829b10aa 0xbec001887905ae 0x1d4435086cd05d6)) (q (w 0xad436986770da2 0xbac14d8cc110ee 0x221208dc2d71052 0xa6c6f34145924a) (w 0x110616b882905d6 0x116629b8d2f1569 0x21ec17d811b0769 0xc43c81eb10aa))) (q (q (w 0x20a417581451a4a 0x8ba08dc44105ae 0x1e8415982b50a76 0x184c14d887b0daa) (w 0x203418b82490282 0x21dc22c887f0b16 0xbac31585591b76 0xc43c82d71052)) (q (w 0x8be1918925110a 0x30dc3d887a710e9 0x3e40c988f510be 0xcbc19880f301ea) (w 0x203443d89b9058e 0x2494442829b10aa 0x1106191862b0ab2 0x110411780c71759)))) (q (q (q (w 0xc5c2bd887f1716 0x181c6dd887708b2 0x203431586270ab2 0xb5c41481eb05d6) (w 0x8be191800310f2 0x44c06389a51079 0x215c43a444185d6 0xb46168862a88b3)) (q (w 0xa6c22087e910ee 0xd8c16b882905d6 0x258c2a8800310f2 0xbac14d84410d9a) (w 0x2b4c1e9801288df 0x221448886051b16 0x9dc02f83b488fb 0x1b143508205040e))) (q (q (w 0x11f419888f50572 0x203443d82f90f02 0x3d44dc832f10aa 0x7ac23782c701f2) (w 0x1fa443b830f10fe 0xd8c175829b0882 0xb5c414800310f2 0x11043f4887705a2)) (q (w 0x20a4175829b06c6 0x17e001887905ae 0x2eaa102c33111e9 0x30406185f51c72) (w 0x1e04188826b02ee 0x2e2c492834d0646 0x3cc6e6864d15a6 0xa6c40682c7067e))))) (q (q (q (q (w 0xb5c41481eb05d6 0x2214302800310f2 0x51441e85508187 0x30c3668963045e) (w 0x17c175829b0226 0x46e17c811a8187 0x8bc3f5883d0566 0xa6c08986cd12c6)) (q (w 0xae20a2c05f05d6 0x8bc3f5883d0236 0xcc447a805f0226 0x21ec07a80c31372) (w 0x51416380f910aa 0x20a40f582eb0536 0x17e001887905ae 0x46e36286a10d79))) (q (q (w 0x3d407c88f500be 0x5144dc82c70662 0xa6c42a887b0186 0xb5c41481eb05d6) (w 0x20a202fc00310f2 0xc43c82d70236 0xdac0a984588187 0x191437386f9077a)) (q (w 0x1ec40ce812f1716 0x1a84035820904f2 0xcbc56980f30d8a 0x21544dc8205110a) (w 0x30c0e481c710f6 0x238c16380f501f2 0x20a40f5829b0d7e 0x220c001887905ae)))) (q (q (q (w 0x143a08dc2eb00be 0x15c413785d9079a 0x169c0358b8b0412 0x2b4c08d887f0a6e) (w 0x70465b8205110a 0xcbc07a80f90186 0x238c35089b9058e 0x215443d86bf0d8a)) (q (w 0x20a40f582eb0536 0x30e001887905ae 0x2f1a08dc0b110fd 0x81419882b501a6) (w 0x7ac14d89b91962 0x1a6a0a2c0f901ea 0x32dc51d8555072a 0xa6c62981eb10ee))) (q (q (w 0x220c061811b1052 0xbac001887900be 0xd8c21f411b85ae 0x1be435e8857055e) (w 0xc43c86d10d42 0x163c63b415380d6 0x5de69086ab14d6 0x482117c599058d)) (q (w 0xb1c369867702a6 0xc43c81eb0536 0x219444242d180d6 0x21d45a082590926) (w 0x9e43d881a705a2 0x30c48e87eb14d6 0x46c2dd805f1106 0x1b543d086d10d42))))))) (q (q (q (q (q (q (w 0x7ac175829b058e 0xc43c82d71052 0x71c438817684b3 0x7ac4c782b505fa) (w 0x5de208829b18a6 0x112c0a2842f0dd1 0x5dc063815302b6 0xc43c885510f6)) (q (w 0x1fac16b882918a6 0x17c44180c3123a 0x96408d82eb0536 0x2214053800e828b) (w 0x12ac49b8c9d0926 0x1c340a288751682 0x1fac0c98e0d116e 0x17c44180c3123a))) (q (q (w 0x3e08d82eb0536 0x21da053c0d31bcd 0x1aac2c7891f001e 0x215443d88711a42) (w 0xc43c811b18a6 0x155416b8829014e 0xa6c061805f1106 0x32da02fc25905d6)) (q (w 0xbac16b805f001e 0x26e419883b4801f 0x1af402fc1c70386 0x1afc36288e30d42) (w 0x46e2fd897a8187 0x5165608c9d0025 0x54e15282bf0555 0x23220bbc5190619)))) (q (q (q (w 0x39c51b4259867e 0xb460188396857f 0x23745c88d9708b5 0x12e431d430d922a) (w 0x2434609430f8c16 0x2cc21cac62b19e2 0x85e10b87bb15f2 0xed600782d90f9d)) (q (w 0x1d444ea442f9102 0x7ac66d86d105c2 0x178c545876085c3 0xae415981c3038e) (w 0x11061398d54887f 0x1166182848b0cad 0x105e20b818709b9 0x2621d84390011))) (q (q (w 0x10e60f181eb1b11 0x11be46e8915128d 0x39ba23ec2bb0031 0x135c02bcb4900ae) (w 0x25a453684548953 0x12642c6838111ba 0x237424d89468703 0x27c49244b3922a)) (q (w 0x1cdc33c8c26813f 0x135e0ec82aa899f 0x275226fc0f31725 0x102c1cc44ff9952) (w 0xb8c12589d48a2f 0xb8e33687e28497 0x220228ec1a11939 0x1ba4196451f9806))))) (q (q (q (q (w 0x2f842f485eb0c0e 0x10bc02d856f12aa 0x363c616432d8a3a 0x149640e83391772) (w 0x25141598c750d7d 0xb541a783b105f2 0x149446489271242 0x20744558d5906f6)) (q (w 0xa6c26480fd05ae 0x2d4190832d0526 0xcb40fe8473085e 0x2f64311419b8336) (w 0x31bc2ba81b50baa 0xa143b780f1072e 0x356451f84450646 0x20746788437072a))) (q (q (w 0x66e0cd83bb0a3a 0x13e0cd8a9f009d 0x1df20cdcb4d0db1 0x13c28e834d066e) (w 0x37ea0cdc19b075e 0x4c3038627069a 0x66e027851d0336 0x6b431386070289)) (q (w 0x2320dac19b009e 0x24434844501b6 0x31bc21582410026 0x1e043be84e9057e) (w 0x6b40da83110646 0x147402780150336 0x66e1f98d16811b 0xbdc30382690289)))) (q (q (q (w 0x8720a2c08d0342 0xe544aa82eb00b6 0x9a40d082bb028a 0x15ec009408d811a) (w 0x6d607e88d4828b 0x25a10ec37b1a55 0x1d402d4097832e 0x245412a89b880b7)) (q (w 0x5e203ac33311c6 0xebc215417981d6 0x7b465a42418766 0xa7414f81c7087e) (w 0x7b615982b90bc6 0x3e607a80f90c89 0x9560358a690d79 0x39a403088710b89))) (q (q (w 0x19dc3998125023e 0xa765768b16850b 0x416082810b10d9 0x42e4368d6f1619) (w 0x34aa15dc7910c41 0xbde2c5886514f2 0x263a15bca21056d 0x17a461c43119442)) (q (w 0x339a196c4bf1632 0x1484291837503c6 0x12ec65d433781fa 0xa3c123434d8982) (w 0xe5619c834e851f 0x205c52782e311ed 0x1d9c4748969122a 0x170c24384810ed2)))))) (q (q (q (q (q (w 0x17ec2ad84ed17be 0x2f7a171c58b0822 0x243a1d8c561090e 0x2b8431443b39bee) (w 0x1fa408b89fe87e7 0x8040e4829b07ee 0xe44518443f8dde 0xdcc0de8437075a)) (q (w 0x21b20dec0030162 0x6472b88130006 0x21b225fc70d06b6 0x1c2c1ad8613037a) (w 0x6f4046881e837b 0x14f42e841bd86b6 0xc73085b9097e 0x6f41ad821b0e16))) (q (q (w 0xf4c1e683ad10da 0x87c41041bd8c5a 0xdcc1ad83cd037a 0x1c2c058881c837b) (w 0x1c2a0dec1bd06b6 0x10fc00c421b953e 0x6f439483630436 0xd6c40e80030e1e)) (q (w 0xd6a0dec35b1c5a 0x395c387421b9c5a 0x21b410d81bd0006 0x86e16b8018837b) (w 0x6f61ad881d037a 0x21b40de80b10e15 0xb5e19f8c70837b 0xd321adc4c109e5)))) (q (q (q (w 0x3ac5ae434d8962 0x55e1d68156879b 0x820cfc19f0f85 0x18146e440218846) (w 0xfc61f88c32887f 0x1bc2258c54b1b79 0x165c4e044bf8a92 0xe9600a83a489e7)) (q (w 0x201a28ec54b1325 0x12645b445218322 0x40e08381028a47 0x1b0a125c24f0495) (w 0x2ec0bb424f8b26 0x14960ce8bcc82ef 0x620d8c1c70361 0xa2400c452d8a7a))) (q (q (w 0xa2e14580188513 0x6213fc27f0031 0xa4c00c42918522 0x14c629c80188527) (w 0x62297c52f0031 0xa5400c45338a66 0xa061408018852b 0x62039c0730031)) (q (w 0x7d400c406f80de 0x7de0fb801883eb 0x620eac1d50031 0x7f40fd401983ae) (w 0x77e0fe81de83af 0x7820eec1fd03b9 0x7f42a241e183fa 0x14d60fe854283f7))))) (q (q (q (q (w 0x1da29cc1fd0a7d 0x7f416d407783fa 0x607a800083fb 0x2e4a16dc5bb0b01) (w 0x8fc0ee453d8986 0x75a11fc5070a16 0x14dc11f426184c2 0x14fe29685f68a0f)) (q (w 0x1d6c12a45438e16 0x141c37781c903d6 0x298438780c70a86 0xd840de870b0006) (w 0x18920dece090e3a 0x2b2466a85550072 0xe603581c91476 0x14fa1b0c1bd10d9))) (q (q (w 0x21b4001870f1cae 0x1c34704871d0e16 0x141e40a836186c2 0x3244ec82a11aa1) (w 0x2e406781490286 0x12461e284908a7f 0xf41bd81550d21 0x48400e82b4807b)) (q (w 0x15cc5fd401d81a6 0x11fe307847e82ab 0x14022a1c607188d 0x99c4ab45018122) (w 0x17ec243849d0996 0xc16c87d484cf 0x61c0a780a08a8b 0x2d1c5aa88c68143)))) (q (q (q (w 0x330406380a10ff2 0xbe44b186630ee6 0x333c34e86a30d4a 0xa6c2dd827919aa) (w 0x28627a841300d2 0x53e2b8836d0a1d 0x143e14985310bb1 0x151e3dd8e4914e1)) (q (w 0x143e20f85710a1d 0x18fa2a5c6fb0c95 0x7722a7c641158a 0x14341ec823d0056) (w 0xf660a5853e83bb 0x13c42978ce5056d 0x299430d889f0ab2 0x13d40db42b78bf6))) (q (q (w 0xb421883730eea 0x5a422286ab07aa 0x141a29fc2f905fa 0x2da2a9c0eb01be) (w 0xfdc10d40b781d6 0x4342bb8371110e 0x130c1a880b714c2 0x10dc0018889101e)) (q (w 0x2244175893b01e6 0x1e4c6308b16816f 0xd4635f865f12d2 0x14bc27880191449) (w 0x118c1ba82f68033 0x10dc2f3810f0926 0xd341b68c128aaf 0x8cc0348b3c869b)))))))) (q (q (q (q (q (q (q (w 0x19846dd8219040e 0x8660f581c90372 0x53a14ec29d19b5 0x154c4a4455d8a6e) (w 0x15ce21b8bec8aa7 0x10e01f80431505 0x15de47b858b1ad5 0x4d409b8dd70a0d)) (q (w 0x88a2bfc17b02fe 0xb64448458184fe 0xcd633583348b07 0x2ef22c6c2fd1c61) (w 0x375415c458f80de 0x15a40e684fa8b2f 0x13ee181856914fe 0x36aa2ccc6e914c1))) (q (q (w 0x2eb42b78bc5005a 0x3443fe83231886 0x514488402d818e 0x5166e3843f0972) (w 0x10fe0a284370f15 0x18342d782890445 0x167631f8641069e 0x116a2cfce571159)) (q (w 0x11122d3cb9f007a 0x10dc17689e90632 0x4a00ac015095e 0x329a176c6e11556) (w 0x8743ea44af8356 0x299c20c8e02843b 0x2404299829316a6 0xb3c2dc45c18b42)))) (q (q (q (w 0x284a2dcc34f0baa 0x29c60545c58342 0x172646685e50866 0x172e6fd84b51c05) (w 0x2f420aac1d502a9 0x2f5c22f41d58452 0x18fc32085eb189e 0x1f404780128453)) (q (w 0x4a047c64b015a 0x4e04784210836 0x141a047c0931c05 0x1e0088007001a) (w 0x3619f84c30451 0xd3c30682890b01 0x185c6bb40118c7e 0x380a114c481090e))) (q (q (w 0x63e0cb818f025e 0x35ec12383cf084d 0x1f420cbc07b015e 0xcb470142478b06) (w 0x14cc53385a1061e 0x142144c2930b42 0xe340fb806f021e 0x1561be805480a3)) (q (w 0xd0c048828104d9 0x2eda140c5af03ea 0x1e2415541a38346 0xa9c26b40e981d2) (w 0xc3e19f854e854f 0xb2c0ec857d1405 0xd0e2438b34865b 0x3e408b868f03a5))))) (q (q (q (q (w 0x2dcc13040f98036 0xa6c629411799a6 0xe3617e8b3a84c3 0xf3e03780730e15) (w 0x1cc0b0813506c1 0xa54437807d00de 0x141c03e858e86c3 0x29020bcc1791c06)) (q (w 0xfc5204427834e 0x1341c84045808a 0x1c70840bf817e 0x117e075877a8723) (w 0x68a26bc2af0249 0x1c21f41a381ca 0x2e1411481ec887f 0x2f9a0f6c58d0822))) (q (q (w 0x23c056454f8a62 0x380a047c19110de 0xa54437808f083a 0x314c68684be815b) (w 0x164c1398cb8852b 0x16ac7398e028b03 0x160e2ec85d30bd2 0x1c3c28bb902b9)) (q (w 0x39242098b9482bb 0x8c428345ab8f76 0x15ca118c43701b6 0x1f72078c39701e2) (w 0x1dba1cbc437142e 0x392a2b3c56702ae 0xa6c3f445738982 0x304a2e8c8a30b9b)))) (q (q (q (w 0x3c22efc7ab0ae6 0xc21b89490062 0x141c017819681e3 0x5942c78135079e) (w 0xcac109819119de 0xbe003807b0516 0x24ac4a9840719c1 0x108470141658b16)) (q (w 0x1e428341918836 0xf3c0d48d7b0026 0x2bc03e8e028027 0xf3c0d48d710026) (w 0x2be16884448027 0x3c42fb85371ad9 0x22b44b788a08353 0x1ed420988088427))) (q (q (w 0x370c404428b8fa6 0xc14587e90a8a 0x18c439a88968517 0x24542c682611982) (w 0xe6437e86f30cbe 0xc14d828b09a2 0x221a168c5fb0172 0x84c168888912de)) (q (w 0x840878a8306ea 0x2c42fb83730a5a 0xd8c06381bd0086 0x252401880f11c1a) (w 0x124c00184371826 0x23a401c41a98352 0x32c352865f0e82 0x338c39b872d01a6)))))) (q (q (q (q (q (w 0xe62098bdd1742 0x84e5f0856f0b05 0x1652061c1eb0185 0xad44ab805f0d9e) (w 0x31f40f5829b0b1a 0x1eaa02fc2610bf6 0x380a0d4c0070352 0x3c455e85430982)) (q (w 0xb4600387ab1826 0xcae6dd89670371 0xb862c5832f05c1 0xe66454822d1139) (w 0xa6c3f485571141 0x22b4614889689a3 0xc2b9839909a2 0x31c60983630f56))) (q (q (w 0x1c078894907ea 0x1d3c3b681ec8733 0x1e843cd879d0cbe 0x1f5c3ef87db10ca) (w 0xc1cc86830faa 0x1eac24981a905a2 0x7b60038949018e 0x223c45f834d110d)) (q (w 0xc0f688891126 0x6a43d5849305a2 0x255a0d4c21b000e 0x7b64c7858d0606) (w 0x1db429d887d04cd 0x7b435f86c5122a 0xa6c2c581f11cde 0x17ec63e84cd0996)))) (q (q (q (w 0x127424b84870756 0xb4618183fc84cf 0xfb413d809d0741 0x255c35b840706f2) (w 0x1e742c581650cd2 0x276432879b132e 0x158c52784fd0d09 0x5942c6809c82cb)) (q (w 0x162c43287a10cbe 0x19c5d4409d8bf6 0xd362e888ae82cb 0xe5414c81810515) (w 0x18e454485f5051e 0xd342e785d50b52 0xdcc71783d50042 0x2eac0f085f7178a))) (q (q (w 0x304c1b180030162 0x383401881bd0086 0x1eac4a480c701e2 0x177a021c007086e) (w 0x14e42fb40b1800e 0xc02180b1037b 0x2c662286408087 0x10e0d480430435)) (q (w 0x10c44a80b701e1 0x1c16a40438352 0x6a602181fc816f 0xd3a0f0c3890a0d) (w 0xc5c13f81930676 0x1242145c0070646 0x13b417a8497093a 0x16aa147c58b195a))))) (q (q (q (q (w 0x22ac0288b030926 0x10dc43588b5051e 0x1eec57c858e851f 0xfd40c9828f0312) (w 0x15640a084111b56 0x324c460889f0bf2 0x182462183230c26 0xa2e14580b7188e)) (q (w 0xa3e1fa877b0a0d 0xbc4908e1f02f1 0x28bc5798291079e 0xbe00381930646) (w 0xfd4283896b14c1 0xa2e145889085eb 0x2f8429886070425 0x84e0038d590526))) (q (q (w 0x243a18bc02506d5 0x162c31789b903e6 0x127457f881b0d32 0x7cc2c9881a83e7) (w 0x16445d441f3893a 0x21c411b87030666 0x1840338679023e 0x136c5d080950e6e)) (q (w 0x1dc43cf841103e6 0x21ac45a82850da6 0x13d406881850c26 0x120c24488911182) (w 0x84c448828b0ff2 0x94c654825a80c3 0x255c59385931656 0x7ce3cf87710da6)))) (q (q (q (w 0xbec0f9849d1599 0xad415981cd05f2 0xa143b8879f0d8e 0x61443588b50822) (w 0xa6c460889f01a2 0xa2c3fc84830912 0x22443ee81a900c2 0x10145d040618086)) (q (w 0x15e44ab8aff1c92 0x73417c82fb0c02 0xa1436382b50566 0x3440c2886b116a) (w 0x258c73641cd8536 0x21241ed86710dae 0x15d43dd8e490ede 0x189c31585790c0e))) (q (q (w 0x924068886b116a 0x1c19089211ab2 0x5fc2118af083e7 0x14c0ce8091050e) (w 0x19dc20481250f76 0xacc36086c701e6 0x61449081f305f2 0x1c6ac832101a2)) (q (w 0x224424184890536 0x1f740d4828b0ff2 0x10fa030c04300c2 0x10c03088c902ba) (w 0x28bc083817a80c3 0xa3c59c815d826a 0x10dc58181930032 0x11943c941a9800e))))))) (q (q (q (q (q (q (w 0x1b24173883310e2 0x6a444f855b038a 0x120414d82671156 0x133426588c10bf6) (w 0x2bfc34c8b01093a 0x1fe445a886b090e 0x23420e2c4930916 0x24545278bb50266)) (q (w 0x17ec396872b11d2 0x17ec63e809c8267 0x12ec1fa8598813b 0x6a60d480510982) (w 0x2743cd899709f1 0x136c0d488ab10ca 0x1eec24587f90822 0x121c240813302e2))) (q (q (w 0x27646088b510d6 0x13620d4c4111181 0x7d43c3826d122a 0x2a240838a650122) (w 0xa44028852105f2 0xb8c45541f3800e 0x1eec04e889f03e6 0x21ac45a813302e2)) (q (w 0x122c3fc8481090e 0x27646381c51182 0x1c0c9810d02b9 0x1f740fe809c82bb) (w 0x276021889100c2 0x10dc58180190a0d 0x1b1c33b8d98838b 0x7c463e8e6f03da)))) (q (q (q (w 0xeac2fd81c51156 0x7ce14d88b510d6 0x72c1a7807f1241 0x2c9a03fc0070326) (w 0x84e6ee88e70606 0x23a447181291cb9 0x48c338866f12c6 0x21c410980cb08ee)) (q (w 0x8de14d85fb0d92 0x2c040ae81f3113e 0x22d424984cd093a 0x1fe4240848710d6) (w 0x24d42ca41f38916 0x8841094249880a 0x39bc0f686c70cee 0x31f412483ab0e06))) (q (q (w 0x7b614d85fb03e2 0x248425d8b390afd 0x64c0aa85670032 0x4e40bc4155800e) (w 0x2a245dd8501083a 0x64c14981b3069e 0x18b40ae80070a62 0x108c699417982aa)) (q (w 0x5e457885730ae2 0x22ac0f681890f76 0x55643588b502aa 0x48a0bcc2370e05) (w 0x1aac23b821390e2 0x1d409480950002 0x19e432f88e9122a 0x136c39b872d0e56))))) (q (q (q (q (w 0x1b240f68179080a 0x14920f6c29b0bf6 0x64c70d807900e6 0x40c0b04221800e) (w 0x64c06f8135145e 0x2bc41ee4237800e 0x85c01080ad1242 0x8dc283808b00de)) (q (w 0x6243dd82211672 0x64c0aa889f03da 0x2244003886b116a 0x120424381f3118e) (w 0x2244463848b0ff2 0xb44658895680df 0x19bc4b188e30b1a 0xd473781250ce2))) (q (q (w 0xeac22f850700d6 0x2b60ae88b510d6 0x227c43588b502f1 0x124c266849d015a) (w 0x122c3fc8481090e 0x29c19881be815b 0x31f44d0826100be 0xa6c2fd81eb0186)) (q (w 0x159c25d8b0280bf 0x1f42a54155886e 0x6fe00381930846 0xd40aa805f1155) (w 0x298202fc86b116a 0x141c06f815d0ae6 0x267202fc45f00be 0x5e42028ce31736)))) (q (q (q (w 0x41c2a0415580d6 0x1eec0f18e1b1512 0x22ac0aa81890eb6 0x10dc43588b5045a) (w 0x17c44f81930b76 0x55600380eb0d4e 0x141c581822d1155 0x227c2dd843702aa)) (q (w 0x122c3fc80ad00be 0xf320aac4870902 0xe20f6c4bb0982 0x6fc3dd80650312) (w 0x55457881ed0a0e 0x17c44f886b116a 0x1fe404e806f015a 0x231c24384810916))) (q (q (w 0x10c44887dd00c2 0x2bc41ea831e8073 0x5740b085ed0be2 0x43409a813b018a) (w 0x1fe40c9803901be 0x18446384370916 0x151a01cc0431122 0x12941f483e30dee)) (q (w 0x21ac45a844d0442 0xd8c098405f9182 0x6244f98b8d0b12 0x88402f87bb1c92) (w 0x3ac46484c3067e 0x121c3ee88c10822 0x227c2ad80390902 0x122c3fc845f1182)))))) (q (q (q (q (q (w 0x10c4488061118e 0x141c0248b9280bf 0xcfc02581931672 0x232402f80498986) (w 0x231c24587f90072 0x17e021889100c2 0x8602980211c91 0x231c2458c730ff1)) (q (w 0x232402f889100c2 0x17e00380430072 0x1e5c17c85210f75 0x227c2ad81c90ef2) (w 0x1044024800508be 0x122c3fc88c71182 0x1f7402f8c73118e 0xe4464848b0ff2))) (q (q (w 0x10c4488061118e 0x12b457b4005800e 0x1be41fc4039894e 0x171400240438d42) (w 0x2fa02fc92d000b 0x15cc5cb88c905c2 0x22ac588819906b6 0x1fa444f836d1182)) (q (w 0xd8c28388ab0536 0x110c06380db0462 0x1421b84450062 0x11ea030c05f118e) (w 0xc422186e9020a 0x1965f085eb0c0e 0x8c41b185cd1155 0x11140188443018e)))) (q (q (q (w 0x19444f8005086e 0x144638061125a 0x1963a387f880c3 0x1444880610916) (w 0x227c01c84e280c3 0x39c11888ab0372 0x231c182805f035a 0x111403080050776)) (q (w 0xb640028065086e 0xdd44fc4005800a 0x118423183630926 0x61421b8443015e) (w 0x224446087dd0ff2 0x17e39689c68073 0x2fbc67c84ff12ad 0x17fc2b189690eda))) (q (q (w 0x1cac39885db0bfa 0x271c61089af1386 0x18643588b50822 0x3440c2865700bd) (w 0x282c42d405f860a 0x1eec72481891b42 0x28bc17a810f005e 0x230400281930822)) (q (w 0x35f2017c8910646 0x5fc59c807900e6 0x19614881930126 0xbe01c802f0fb9) (w 0x255c47b89170719 0x158c24b849d164e 0x6a41d88bdf0112 0x31f443588b5000a))))) (q (q (q (q (w 0x1be45585fb1182 0x1aac23b8a2b0425 0xc0c33c80750002 0x26bc39b872b05fa) (w 0x1ce2fd8411138e 0x88459c82370a0d 0x1eec028c05100f3 0x2240c480728113)) (q (w 0x230443588b5000a 0xe403785110fba 0x1be448802f118e 0x64c03082f90021) (w 0x1c46084c3067e 0x8840244011800a 0x44024c1890f76 0xbc46380391156))) (q (q (w 0x1bc46487dd1122 0x325433c84d68023 0x368444f873713da 0x12c04481c500ce) (w 0x23043ee80050986 0x232400880491192 0x231c01c87dd00de 0x227a008c891005e)) (q (w 0x7343c085190a9e 0x1cdc3dd8ae50af2 0xccc201840b0826 0x47c473820d0cf2) (w 0x1fe406881850526 0x33a40a8402f800e 0x28743dd8601033a 0x19e4343856b0812)))) (q (q (q (w 0x21ac45a87370e62 0xe614d81f101a2 0x1eec2bc819d1c29 0x1b4c01c84dd0826) (w 0x61445a82850f3e 0xe600380d110d6 0x2bc42ba85510c55 0x3cc07a80388093)) (q (w 0x3562017c7f9005e 0x12401780398676 0x22d400282850d8e 0x34414d818510d6) (w 0xe2017c0070ff2 0xec4924039800e 0xbe003802f1192 0x4b40bd819d1c91))) (q (q (w 0x4940a884c3067e 0x1b1c07986770cba 0x46c48e86c11192 0x1401788c7060a) (w 0xa6c3fc80d1030a 0x443ee88911156 0x9b40488428805f 0x16945fc8a670bae)) (q (w 0xe46ac853303ea 0x4401780070526 0xc1432c82f08077 0xa24464803b118e) (w 0x1f743fc80d1005e 0x42017c0111122 0xee003802f05aa 0x2822024c97f131d))))))))) (q (q (q (q (q (q (q (q (w 0x12e3dd8e490826 0x380c1ee808b00f1 0x1960c98af100ca 0x137a037c1bf00f1) (w 0xcbc49088e7014a 0x12c0378af100ca 0x1c0c98293000a 0x1ec2c7807880e7)) (q (w 0x1eec03780651242 0x64c14980730312 0x2244008802f000e 0x1bc03240738fba) (w 0x14028804a80cb 0x1cc448802f0fba 0x12c0c480888097 0x1cc3ee8891005e))) (q (q (w 0xbf418186aa8097 0x26bc2058b0080a3 0x7c44ec80511392 0x1ce2fd829b18fa) (w 0xd7403cc87100a1 0x1cdc395867900ea 0x17ec20989af09ba 0x1403988ab0112)) (q (w 0x31cc464886b116a 0x2e0c3b74073800e 0x41c4908a4700f6 0x6243dd806f00ca) (w 0x31c06980cb00e6 0xa4c44887dd0096 0x64c01d88c70022 0x460fe8007005e)))) (q (q (q (w 0x1c40280a30df5 0x186466283fe805f 0x1a8439b82d10b1a 0x19d433c896311d2) (w 0x49424b849d0ce2 0xee2fd806b119e 0x1a841c68b3d0411 0x31f436686d111d2)) (q (w 0xa6c16181eb143e 0x1c19c404b8bf6 0x1be003822280cb 0x2732039c0071241) (w 0x1c5444089800e 0x28e0038780813b 0x21a2052c00715c5 0x1c1af40ad800e))) (q (q (w 0x2fe0038be2815f 0x98a062c0070631 0x1c18d40eb800e 0x416003854c81eb) (w 0x33ba083c0071ab1 0x1c42f410d800e 0x3de00380f68237 0x1a9a08fc0070365)) (q (w 0x1c2924131800e 0x40e00381028277 0x8d20a8c0070395 0x1c0bb4155800e) (w 0x586003857e82bb 0x16720a2c0070289 0x1c1874177800e 0x13244938a12800f))))) (q (q (q (q (w 0x6a649680118022 0x162c0f58a5f1971 0x11ec21e8bca8367 0xc411841bf886e) (w 0x1602018c437088a 0xc420e2ccb11bf2 0xbc43c9865f060a 0x232448980108397)) (q (w 0x110c1b6889e839b 0x42459141ed8656 0x6a40f68011086e 0x231a084c4371156) (w 0x1fe421b81090396 0x42084c1cd1122 0x445f281090062 0x1a413c81b28063))) (q (q (w 0x265c3b682da8213 0x162402141a98d4a 0xe5a0e5cbf30e62 0x4600880310226) (w 0x297a018c53b0d5d 0x736220827303ce 0x79e0f3824b0411 0x6fa0f6c21b0021)) (q (w 0x1e20dfc553021e 0x263c63e804b014e 0x17ec035829b0186 0x3201dc03b0312) (w 0x6fc078400d8006 0x7b400181bd0022 0x644273404b8022 0x4416c804a80f3)))) (q (q (q (w 0x30e12883348097 0x22b4450839d07ed 0x34450d41bf8006 0x2faa0f8ce670fe2) (w 0x62417e80750d42 0x286c4c086bf0d8a 0x17ec16181c91986 0x35b44568a210536)) (q (w 0x1514457889703e2 0x14dc2dd8003114a 0x3c20f8c4370536 0x3c600888a11ada) (w 0x1d6c0df802d1435 0x7ac14d85bb045a 0xb419587de805b 0x7b4008804b01e2))) (q (q (w 0x288405c803a805b 0x16ec3e988991146 0x2d7c50d403b886e 0xa6c035875b13fe) (w 0x862078c1c903d6 0x6e42fd82fd09e6 0x36ec2a480f10fc2 0x140f8802d0076)) (q (w 0x12c00885370b76 0x1600885f703da 0x1f44443822d1129 0x16ec00185c51112) (w 0x4400285f70a6e 0x4400681ed0096 0xa742ed89a0800b 0x4416c8004801b)))))) (q (q (q (q (q (w 0xf3c21d82b6800b 0x11bc21387870d7e 0x24413685890b62 0xd3c17c809d03ea) (w 0x5c40c987bb0522 0x3f41848133065e 0x132445a886b0536 0x220402e88ab0936)) (q (w 0x122c3fc88c1000a 0x2d44638481090e 0x2324460805d1156 0x463ee80051102) (w 0x1bcc48e8d611509 0x29bc23484a10d7e 0x22ac2c5837b0a2a 0x3f414d88b510d6))) (q (q (w 0x2c9a016c0051102 0x251435f856307ce 0x1214246891d02e6 0xee14d85fb01a2) (w 0x16dc135804d071d 0x66c6a982650f92 0xee182803a8097 0x1bd43a082bd0f5d)) (q (w 0x1eec7248abf1402 0x156c002888101fa 0x4a402a88b2809b 0xcc43c386bf0de6) (w 0x11ac1848a99139e 0xda41738a85093e 0x1eec0268415078a 0xec07e829b0bf6)))) (q (q (q (w 0x21ac45a80051102 0x347c2ad802d0a22 0x13600288811c92 0x10ac6a783ef0a4d) (w 0x13c45468e730482 0x39643378e5e81e3 0x13842498d75061a 0x1c2c07e8e4901e2)) (q (w 0x1c8a078c8b71c1a 0xa4400984ab0096 0x14bc38581f701e2 0x22dc0168e0d09e2) (w 0x234463803b0ff2 0x220446088c91122 0xb643588b5000a 0x1dbc06f81351015))) (q (q (w 0xebc55d40138026 0xa44110819f0026 0x231c01d87f9009a 0x22044608891011a) (w 0x227c43588b5000a 0x443ee8927005a 0x60c08e40119192 0x2242009c7bb1c92)) (q (w 0x2d404688ab00ba 0x2a2016c0051102 0x1bcc32f88e9102e 0xf043b586fd0dea) (w 0x34a2026c3c9078a 0x71c18b89d90df2 0x4842cb829f0cea 0xc14068806b070e))))) (q (q (q (q (w 0x7f400840df8dca 0x1204243883e8023 0x2b6a078c5fb0936 0x5c6666811d8d9e) (w 0x2324460802d118d 0x66e3178ccc805b 0x6fe00288811192 0x30542e1852f1379)) (q (w 0x1e4c352841505b6 0x1e3c3b6878d132e 0x71c3fa41ed89e2 0x15c0c6816f01be) (w 0x11dc01e83be81bf 0xccc163830b003a 0x7b406f829b01fa 0x220443581bf15b6))) (q (q (w 0x1445588c11192 0x1e4c32f86790daa 0x1e344cb8787122a 0xf644f86e50d2e) (w 0x5be60580d3131d 0x23743c9865f007a 0x1ad434587030756 0x1e1c1f388b510d6)) (q (w 0x1444088c11192 0x39bc2298120807b 0x26c03380550a8e 0x19e4002888110d6) (w 0x1563c689970f26 0x1540bc81730319 0x23743c9865f02de 0xeac3c887331a12)))) (q (q (q (w 0x22d443586b50d16 0x4430e878707ce 0x22043ee88c90bf6 0xb4460855b000a) (w 0x1ccc68487dd007a 0xb42fd861d0f22 0x220446080111192 0x66c2e1403d800a)) (q (w 0x2324460840d0ac2 0xc3202ac0051102 0x2324440852f01fa 0x194404a86ae80cf) (w 0x2e143b5837d06ce 0x1545cf806716c6 0x1b5445a886b1abe 0x1e1c48a88dd0f26))) (q (q (w 0x1e3c3b6878d132e 0x220446485fb0c3a 0x23042068561000a 0x1f9c0244055913e) (w 0x8ac02c827b0d72 0x2b0c39e8c150746 0x1541b28d671abe 0x21ac01e8561081a)) (q (w 0x1e1c48a87dd1156 0x1db43c68743132e 0x17ec30e87910f1e 0x230400888c9005a) (w 0xccc08e884e807b 0x1c2c01a829b01fa 0x22ac00288810032 0x15646088c90b26))))))) (q (q (q (q (q (q (w 0x3f419981e515d1 0x28bc02a805984e6 0x157c38189270d2e 0x22d443584a10936) (w 0x1446088c91102 0x59468f4055913e 0x2c9c199824f080e 0x1d9c07e83b30c32)) (q (w 0x22d443580670f0e 0x23242fd88c11102 0x104406f4067800a 0x254c33c865f082a) (w 0xf84139868b0f42 0x1c0c35a83ab0b26 0x19c0358d1f12ae 0x220445a886b00aa))) (q (q (w 0x1445588c11192 0x164c0b84055913e 0xbf4250855f164e 0xbe402a40678606) (w 0xc143fc830305fa 0xf401680110fba 0xf9c3b68a5a80ab 0x292c3c3878f122a)) (q (w 0x22d443580550ab6 0x17ec46080111102 0xc0c17e80051192 0xfd202ac02d007a) (w 0xb1c29f88b3006a 0x269c14d80fd00ea 0x1444088b50a5e 0xbf446485fb0c26)))) (q (q (q (w 0xc143fc81ab0606 0x22d405488ab09e2 0x1b543c383bd05fa 0x342444887930cbe) (w 0x158430c87910e66 0x220446088c90bf6 0xb400887dd000a 0x305439e894a81bf)) (q (w 0x227c1b28ac31abe 0x265c3a1876d01be 0x1e1c3c6878f122a 0x1542b0840d0c32) (w 0x17ec4608011116a 0xc0c17e87dd1192 0x37a201ec02d007a 0x22043c388dd01fa))) (q (q (w 0x2ec40284055800a 0xecc6f483330e26 0x127c2fd829b01fa 0x1544c8861d0866) (w 0x230400887dd116a 0xf4464802d0bf6 0x29ba01ec0051102 0x17ec30e878701fa)) (q (w 0x14440837b0b16 0x33842068bde80a3 0x127c2fd8c7d00ce 0x145402882fd0942) (w 0x1444088b510d6 0xb4008803d0fba 0x2202008c8c11192 0x1460287f9013e))))) (q (q (q (q (w 0x44463808d1122 0x11dc0b3402d8fba 0x37f41d580cb1cde 0x104426688d31992) (w 0x16bc04e403d81fa 0x1460d581770c82 0x230445a886b0079 0x1fe202ac0051102)) (q (w 0x156c3bc817300a2 0x2b7c2f58bcb113e 0x22443708aab0c7e 0x2304666832f00aa) (w 0x1444080fd1156 0xcfc02840558926 0x1fe4249889100a3 0x13340238cc880cf))) (q (q (w 0xf8c1ef8b62808f 0x32c0238a8500ce 0x1be433b898f123a 0x1b3436886d312c6) (w 0x22ac45a886b00aa 0x1444080fd0536 0x224402887f880ab 0x154243848d009a)) (q (w 0x220445588b50926 0x20c2d3404d800a 0x23745bb876d0cee 0x1afc36286c711c6) (w 0x15607e898f128a 0xdf40b588df13d5 0x234c08c85f28107 0xd8c0418e6f0756)))) (q (q (q (w 0x3f402a80c70896 0x230445a886b0822 0x20e00288810fba 0x34402a8403043d) (w 0x27e002888110d6 0x116c02a8d8d1cdd 0x123c1bb84070e4a 0x22d4435809f150a)) (q (w 0x2244002888101fa 0x44460808300ab 0x19dc5df40838fba 0x1c2c01a8e6f18ca) (w 0x17cc1d58e0d116e 0x2b5a04fc06b01fa 0x27c5428377080e 0x1de41c3889f0ff2))) (q (q (w 0x22d4435808300d6 0xb4008862d1182 0x22043ee80fd0536 0x1c645f44083800a) (w 0x33343c386d30c36 0x2244176832f187a 0x20c1de83c9090e 0x22ac0168011009a)) (q (w 0x1444087dd01fa 0x3f414d8d9e809b 0x11c02b80008107 0xeac04186d30cee) (w 0x3f424384cd0932 0x19a000c30305fa 0x22d4435800103fa 0x1f74008862d1102)))))) (q (q (q (q (q (w 0x13418280051156 0x7445e4001805a 0x1b4c4b186770e32 0x15e04180478d9a) (w 0xc0c07e829b090e 0x3f414d805680cf 0x27e19f82ec80af 0x19c4488057077a)) (q (w 0x21ac02683030002 0x443168881116a 0x22ac01687dd000a 0x13649b88908003) (w 0x2a8c0638e59113d 0x12c46034057931e 0xbe417e8617069e 0xcbc12882ed00ae))) (q (q (w 0x23a43b68ccd149e 0x1c4c38b86d50cbe 0x3f44e784570e36 0x230400288810536) (w 0x15e0d588ab0c5a 0x1a9409082af19e9 0x1fe206fc06b0cf2 0x11a4235889100ae)) (q (w 0xe9c24084850bfa 0x4401687dd0002 0x139455581908003 0x25147248181065e) (w 0xa6c06883871bba 0x15e002888101fa 0x15e02b8b410ff1 0x190c65485891751)))) (q (q (q (w 0x1da42fc85ff058e 0x195c02481890d9a 0x104407e829b1bba 0x5a41ea876e823b) (w 0x3294321809d0b5a 0x26d419f844b1216 0x59e06381658326 0x124c460805f0ff2)) (q (w 0x195c282811c80bf 0x22d4249833f00be 0x17e00288c11102 0x30f45bb838d0185) (w 0x1cb439588e91882 0x2244208805f09a6 0x4431688c1116a 0xa6c00088ab005a))) (q (q (w 0x17e00288810fba 0x195c024871317d1 0x1d0c1aa40c381fa 0x18843c3878d11ba) (w 0x34c72c889f0ab6 0x124c6c780c3018e 0x230445a805f00ae 0x3f4000802d0022)) (q (w 0x15e00288810fba 0xd042d680450a41 0x65c044806f0c86 0x704148828100a6) (w 0xa6c15a8c650242 0x59c0c9833f01fa 0x258c33b835d0f76 0x224404186cd0da6))))) (q (q (q (q (w 0x4431688c1116a 0x1444087dd01fa 0xc143fc830305f2 0x2a202fc493005a) (w 0x3194338866f12c6 0x1444088b500a2 0x5a41e8809e80a3 0x14662f8051018e)) (q (w 0x44249805f0356 0x1fe417e82f90fba 0x20a02fc02d060a 0x22618187370daa) (w 0x6ac02884b70021 0x17c0448cd91122 0x4431688c1116a 0x22043ee80011156))) (q (q (w 0x1fe417e82f9000a 0x60168057060a 0x12542438cd10079 0x1c64531403d8932) (w 0x14607e8049177e 0xe842b087cd0de9 0x14473781190756 0xdec45a886b00c2)) (q (w 0x104400288810706 0x23a438c8dd280a3 0x20c67086cd0da6 0xf402882fd0606) (w 0x22d443584950932 0xdec4a181ef01fa 0xb3a01ec0051102 0xd3c2a3858f02b2)))) (q (q (q (w 0x9fc37980bd0222 0x16d4537895b02fa 0x31246348589188a 0x184c493833f043e) (w 0x23041bd8511005a 0x43ee8e5701fa 0x4444880051102 0xb4000803d0926)) (q (w 0x1f7446080110c5a 0xe8408c8bbe807b 0x3f41bd84111bda 0x3584236805480a3) (w 0x32c0e886210c36 0x1441a782f9131e 0xcbc3fc8291034e 0x1be4666891d0a8e))) (q (q (w 0x1c6436a865f11d2 0x147c38d87130e2e 0x18b445a886b007a 0xa6c1bd802d0022) (w 0x22041c18e5701fa 0x230400087dd000a 0x4604e85208003 0xb633785e50d65)) (q (w 0xf600288d51101 0x23246dc8bb90edd 0x3440c2803d0936 0x2dc44887f90e72) (w 0x1f740028881011a 0xee45e3403d8002 0x254094801d0a26 0x23a42fd829b058e)))))))) (q (q (q (q (q (w 0x197c3cf83d7176a 0x1c4c38c86d50cf2 0x21ac24d851f0e36 0xf446387dd116a) (w 0x1444088ab06f6 0x10940cf85b8803b 0x25142ac8e49065e 0x3441828173070e)) (q (w 0x231c46485fb0ff2 0x1f7472b82930536 0x400288811156 0x289c4e2898e80a3) (w 0x484338866f12c6 0xeb420c819480ab 0x1b5427d8bc680af 0x227c38d833109da))) (q (q (w 0x124c287851f0766 0x22d44358c5f032a 0x17ec63e829b0002 0x34c00288811cae) (w 0x26da02fc7dd0196 0x1dbc0ba8da71c4e 0x31c02f841f1aea 0xa4c1bd8e4900aa)) (q (w 0x1444087dd1cae 0x152030c00100ae 0x10940ca805f0042 0x395c149805100c2) (w 0x2204455837b0fba 0x446488c7000a 0x4c016838680a3 0x34400288811c92)))) (q (q (q (w 0x224449380508027 0x22ac1bd803d003a 0x7646480051102 0x39240108d750485) (w 0x6146878890805b 0x34418280131bfa 0x1f7400280011102 0x235c1b08d788027)) (q (w 0x312424980c71122 0x842d48d4700aa 0x26d4590876f013a 0xa4c00987f90326) (w 0x22041bd87dd1cae 0xcfc0008db9000a 0xdec01e88c7003a 0x4e00288811156))) (q (q (w 0x761ae867317b9 0xb1c4e78433008d 0xf0c5c381291166 0x1e1c33786bf0e56) (w 0x144454e8533061a 0xccc24d85fb0536 0x262010c4d50662 0x166c5da81e30a66)) (q (w 0x1b543cf89d1165a 0x1c6c38c803506fa 0x1ac43c189d90eca 0x1e1c35f81290d56) (w 0x8406980cb06ae 0x126c26a83330662 0xa6c28885bb0bf6 0x4140fe85328043))))) (q (q (q (q (w 0x232427b80bf1642 0x21ac54987f90042 0x231c3ee8001116a 0x4c0028881016a) (w 0x156421285d88043 0x41c381731c92 0x22ca01ac7dd0536 0x23a403a858d0252)) (q (w 0xdf4338866f12c6 0xb402a822f0242 0x220445a80350ff2 0x17ec3ee829b000a) (w 0x144429980010526 0x444080b5118e 0x6403f402d800a 0x1dba00cc5330526))) (q (q (w 0x15c257824302ea 0x17641228168806b 0x12ac0ab841f02a2 0x1fe400c80351aea) (w 0x2d43ee80c701a2 0x14cc14980051102 0xb446440198002 0x40fe80190b82)) (q (w 0x4c0108891124e 0x1444087dd01fa 0x17646378dac8003 0x37a2009c7390ba6) (w 0x24b4000401991ba 0xac421a82048043 0x2454484845712ea 0x1cac36a865f11ba)))) (q (q (q (w 0x259426d837d0e6e 0x22d443588c90936 0xb620880051102 0x22aa01ac493161d) (w 0xd46f6803d8722 0x22044638021005a 0x36fa016c8c1000a 0x1b7a028c98b07f6)) (q (w 0x24545c8884b012a 0x70c0e38c5111ba 0x2c9a02ac49b0536 0x82c42b8277078a) (w 0x34242b2878300c6 0x1ccc1628de9012a 0x245435086f90eda 0x1b1436388e311ba))) (w 0xddc02a82b90d7e 0xae202bc49b0536 0x116c38d865f00aa 0x2ac49b00ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644243509),(1,2040039),(2,1761333),(3,140203236507820),(4,14161658060),(5,21104030014093391959346481738845511724),(6,2576121063724194516544352386621478),(7,136903559659545),(8,783712656557129841),(9,9335169526511611740336),(10,1148549861476065332),(12,1860056471199997974),(13,1333088032240345093),(14,436900842579345425),(15,12102523333613684621382),(16,16643432488),(19,515044718053547161499015979150),(20,68916446482411162749247630),(22,614090799609954906533177589782),(23,97317316378769),(24,122115601665567493672255532),(25,137451504115764),(26,17114832991),(27,37728668508700704392643821735495566170989969915948),(28,16980517055),(29,21104030014092484785352907453691568153),(30,140204713115750),(33,1052320973002253923653435858952),(34,594278926303732231059180494983),(35,423328878627360956931023154373296054804502),(36,4612235508163488948244),(37,5152326320672602221560675291504800),(38,17114792032),(39,139104395993141),(40,76775054650753708889211030),(42,172882219891452806027369312642835440386068),(44,4685981949312029237273),(45,9335079406134445023319),(46,572019281996030039),(50,17114325164),(51,1405117106305128297791009698250443623697391641),(55,12483674284),(57,1564844),(58,1860056473280094255),(59,684622468900487209),(60,1013431976580087953),(67,515044717463179285298995593348),(68,874023753510959782718524006425),(70,2072801),(71,72845824349043035194138760),(74,210015244501051),(75,72543814110942078954512519),(78,12685000861),(80,614066620687752279067548000273),(81,16980091054),(82,140202632134828),(83,11363433067675876794373),(84,8377397775155182643885397751701529),(86,12483698833),(87,116008275722372),(88,9408920467961177161871),(89,1270064574820999191),(91,16980517021),(92,67),(93,12684861492),(95,140203907670193),(96,12013756469),(98,109411407282228),(102,262463237855265752723526688774),(107,309517048606306346713332621330),(108,122056328028307),(110,118208037281844),(111,130868470714777772008611862),(112,10000425012),(113,846763051877277829),(116,6936777500419930759220),(117,140203907596445),(118,10537312308),(119,10000310324),(120,11602063196714526653570982657240880483337656172585),(122,1148513574035103796),(123,139104396026033),(124,6003840850637946191236890502553621),(129,851266651303321741),(131,16980517038),(132,4685981958111477702673),(133,614085361879020636341609308292),(134,1139506373773656209),(138,309519165886913837020068782105),(139,9408924972111030116393),(141,1139515171947151505),(143,9372031484513434247359),(151,9408771827179080302737),(152,132503030702228),(153,58654761489548242540906641309271867445),(157,851266650967736456),(159,6288118967999384559053204766490646),(162,1148557009308393687),(167,1085495068914720932),(169,842263300809064500),(170,140203907539116),(171,1085494519159013581),(173,1794196),(174,936860885363859508),(175,56825601668094157741260933),(176,67102393526067036201074820),(178,9408956497307951669396),(182,1004406081533935756),(199,77076548127784934516637841),(200,123709689569425),(209,923341288241307793),(212,1072184537922748901085149470737),(216,6287809446716622969688733140688914),(217,38387564200849225810255880),(218,3468379737510031597588),(219,218259904036963),(220,463926290983329833),(221,4612194980714175078429),(222,1121528264047493161),(226,4685981954809990078505),(229,480517088134847774050116741755409566793736),(230,4169428075403597389832),(231,138555177050236),(233,732948758531360015135107252228),(234,1657386790648520749),(235,95668719894569),(236,125905692565556),(237,125905155432500),(238,584376917884737610024944574505),(239,1026915284114505769),(240,8191322758109539221636),(243,945894399795930544750801002504),(244,14429691956),(253,1117024664621449257),(256,8412152194057900466201),(258,51510160965148391766219091156899348486),(263,262473514794756239832709087236),(264,37480611392548597035008028),(266,14056981996249889415216),(269,2039848),(270,108207347042390839868596248),(276,500916415587222887709215670744273933254700),(283,86321730314385),(285,69219341984059482428383380),(287,70126147164355527891656745),(289,1085491220153868433),(291,15033171992),(294,12013690932),(295,314474553079813667132507963450),(298,3800213946562246811668),(299,123324527485173324740878398),(300,16644563070),(302,42207532655818064186526375102639046791),(303,38387305766268417840873500),(304,1387177408263987241),(308,16980090932),(322,8701468188776658283856337500839956),(327,8855468597903289892998),(330,419248647505930095806747381927993737068585),(336,1878070867628875802),(337,93695662009124756369096708),(338,12550823988),(339,8449410521610939695156),(340,12684992564),(341,846774597487591476),(342,855779047694802996),(349,1927609367239819324),(351,15369183365),(353,37783433282871452972195881),(357,139100905775156),(358,1253428),(361,4169428084752600719427),(363,140204713058535),(365,911223011752837792163388792849),(366,118210654609460),(370,1204276),(372,17114832948),(373,2039860),(374,9408920468511134417086),(375,1013396238157119540),(376,14020097521897922011165),(377,8560329707623598899333),(379,38388006967746292735328297),(384,31133566489221897969254408),(388,4686035996358532907030),(390,124830151204862002740256790),(393,16979828788),(394,202326246514785),(398,314474553079800149735885086768),(400,16980517037),(402,626469297182805269615467495477),(403,1085494519158644788),(404,9334737104521325355032),(406,76473007492139706985095220),(411,846844687403915383000097546265),(414,139104865804414),(417,12987070839973862809632),(420,1062975421308510260),(424,93394131715169874986106921),(425,1585389670891126816),(427,8376949636931804880066890956980228),(428,3689794720588882346055),(437,1459221259950268420),(448,15237519568273341603919),(450,34155733486812333420478472),(451,37780887443024900887068680),(454,1711436584052023349),(466,72544109497576520995094580),(468,8449626711987856973876),(469,15053020595190753755202),(473,4686022485557973000214),(474,16711860310),(475,1040455772629491847),(481,114860939934234693262360653),(483,103365100068916),(485,129661279064764051601522700),(491,14093884498192760496175),(492,314319406581570298937352156050339908892400385068802054),(496,1720444885033271343),(499,1860056472676393039),(501,8744788131264694026292),(504,1148544912599933094),(505,9335115476716328812708),(519,132503903019069),(523,12987016787981905403921),(534,131956429430928),(535,1753174),(540,9150657044827888492583),(556,15385147560757058314260),(568,572019280922140720),(569,327704),(570,15495837029652341907482),(574,426024),(575,999919527893885082),(593,2150173131189928839054456693186604),(596,3925312291963820732886496538083335138504343577),(601,15237582622516415488022),(607,33853944789819433645621292),(615,13023793158345730531353),(618,4686035998007800348697),(629,37480722248663321169739820),(631,222108194734179),(635,1148550411634647254),(643,9798992004),(651,1477234009259425860),(653,279807698139001511263187812377),(654,277332120254960645426268094510),(655,12618689956779578343446),(656,846763051340316785),(657,436896997912608776),(666,1117024664621465641),(669,210015244632123),(670,140202162569366),(674,16710942744),(682,1387177408666705956),(686,1121528813736009892),(690,65804250032558405567460275649184743465),(691,9150670555079096615127),(694,574473998380409086857487581209),(697,125909048418501),(699,38388006967746291124650022),(700,132503903371409),(706,1135039063399170220),(707,140203907670238),(716,1031444175865364628),(717,945896811412547764048678862926),(719,9298194909239468957721),(731,1144046262788145326),(734,38388006895683748143300637),(735,1589840493758890006),(738,1843415),(739,986406527840714899),(740,3813846674439143418487930540430831094952435737),(741,123710025072800),(761,436896997912526856),(768,14905446626656480772125),(769,1540401502701821959),(802,1751936540138848260),(804,1769950938648330244),(805,7674638256168252833927),(808,1823994134176776196),(809,1842008532686258180),(813,463922444504473622),(815,3547445),(816,4685936921012739637289),(827,3514649),(828,3547417),(832,3350811),(833,548888),(838,3318049),(847,3579078225696647258134),(848,3481897),(850,3547433),(853,1783483730447679532),(855,1819512527466643500),(856,1842030525603495980),(862,1333122117302255641),(871,3137847),(874,3547447),(875,14942340130748496445506),(878,123314344715807602564980802),(879,262463237744544753136515039236),(882,3252549),(884,125908712800453),(886,252565762797351157964002607108),(892,3481929),(896,224307217989731),(897,14610298737421724516418),(898,1878068121400131634),(899,1945622115810689074),(901,131951194325124),(906,3449175),(908,3514711),(921,3514721),(933,1117020816129425449),(936,3481959),(949,1477224662806372377),(950,3481969),(951,136354073264332),(956,4612194980714644938793),(957,125908510998661),(961,14648255077280829849604),(978,10804756496),(997,138554573168781),(1004,1711436585126060123),(1025,140203907317905),(1037,61147003104704680988997221355635703874),(1043,139104865452158),(1061,188022797295635),(1064,33854018585804027250196524),(1065,9408920463559774961814),(1067,1477242806694608904),(1069,3579082725450399875080),(1078,136349240836228),(1080,1787965337627713540),(1081,1657454962584191024),(1094,12987070831177568067609),(1097,138555176222816),(1107,14647106646730057334788),(1117,13429734148748914237484),(1119,38388006967746293205286953),(1128,1720444885033271358),(1129,436896997912608790),(1131,28412966809682178847457288),(1132,108313439240333),(1134,3383639),(1137,3383607),(1139,2287634973514098982932),(1140,3416445),(1141,3121505),(1144,37783433323428041827393568),(1146,51510160965148391581751650419803832326),(1148,3468379719917845553172),(1149,13208440776058035019817),(1150,983018086153642805922355101700),(1153,38387564200849228427501593),(1154,1544804497485185046),(1155,567659611894114294978831787170373013356594),(1157,2056340),(1160,17114833132),(1162,3383679),(1164,3121521),(1165,37783433377478385121067088),(1170,17114833084),(1171,16644317280),(1174,1253416),(1177,3137889),(1179,2089185),(1182,4612122919274396909628),(1183,17114808542),(1184,17114808535),(1190,3121511),(1191,7010469897823791005838),(1193,38388006967750141026107440),(1194,139104396026044),(1195,262470492037476332793191841836),(1197,140202833264782),(1201,3416373),(1204,3383655),(1208,1139532766213980314),(1209,11474446833129337110566),(1210,115465033918152339079282710),(1212,2576175537922622588514282166984740),(1215,1391681012522254396),(1220,42207532655818064223487422742362464392),(1222,75864707303714712369528861),(1223,169328817643540),(1224,14020097521898996146268),(1226,17114710241),(1227,3449161),(1228,3579091739247529984008),(1229,38388006895683750760792096),(1231,130870131137938629264220189),(1232,4686022485557972975654),(1235,76171182117838041390874820),(1236,37783433354953239219109968),(1237,1589839394113216572),(1238,1589839396126556220),(1239,37783433305410893599178784),(1240,169328817643556),(1242,17114554525),(1249,37782916796576829731733536),(1250,96767761178685),(1251,1585329197751697440),(1253,29319919527919614054105110),(1255,3468379744108309430294),(1257,3514697),(1259,12987016787982039621649),(1260,1787965337157812228),(1262,132506252320928),(1266,1477242806694625288),(1267,12101573072442370629657),(1269,1477242806694625348),(1270,37783101282034714921107488),(1274,20771479608898340437385978775421034521),(1275,4169401060404446363656),(1284,29319845686869884097691656),(1290,3800421130838011592726),(1292,1261030437799796743),(1295,1396172512890789910),(1298,1044961022799282309),(1299,1860034479557951510),(1300,1261030437799796758),(1303,103364831715475),(1306,2951794321361308139528),(1308,999903581619470359),(1310,226504093499400),(1314,1212563),(1315,986391683225854100),(1316,180333933830214),(1318,124258908332187),(1319,14020088513050473570349),(1320,1585320401457348685),(1321,34155954870293305429254226),(1323,13577312604388260651025),(1326,1212485),(1328,14430011540),(1329,1540298698364862486),(1330,14020097521898996146236),(1331,1085498367650930864),(1337,1148531716178313370),(1338,74961001721437225607209108),(1342,6936754982421794029713),(1347,508966136084504593),(1352,1860043277261791273),(1353,4612122915423555657753),(1355,21104030014092485154287791127778426921),(1357,38388006967746293204910118),(1358,314468810091766570104551317524),(1360,1085491220154278048),(1362,1071983720074371111),(1371,1080981565830127687),(1379,4686022496006085001257),(1381,1612345298226176041),(1383,8855121781692070961176),(1384,1148555359436652719),(1385,17114554558),(1386,8855473062466562695209),(1389,1720444885033402430),(1390,1819512526996881452),(1394,12987079838376621506589),(1395,10330361346456203501573),(1396,2287612460464636895254),(1397,72541157559089942221217816),(1400,136354408882380),(1401,139102919516317),(1402,3023129),(1404,136351925542928),(1407,122408425186410819356295234),(1408,119688342092277903713206338),(1409,1040453574143393927),(1411,1787976885251268612),(1413,16980402364),(1415,17114833118),(1419,1612345298024710185),(1421,314474553079809162983594713168),(1423,34714098371530974360876913147404806476809793323014),(1424,140200350449821),(1426,14942159953224739758086),(1427,314468809833471633322033012780),(1428,10367579136663048814640),(1430,1396163716596441095),(1431,140200350449824),(1436,136353871487108),(1438,33853833920188962826453008),(1439,76170812710020874381303895),(1440,15101313181),(1450,76473413554704755757129876),(1451,1603336998251470853),(1453,1477234009930588168),(1457,1477224662940590105),(1458,14020088513049668231213),(1462,7305658334849832984711),(1464,14508622630532926236950536),(1468,1585320401457242144),(1469,1540312442730110998),(1472,2951785314162053398536),(1474,13577366650331427348521),(1476,15237582624166085640233),(1479,1148548762098712766),(1480,1860038328989302806),(1486,34155733495824480477560849),(1491,15385147558008749203492),(1495,115154353777909426801123369),(1497,38387896273767753061204000),(1499,7564011834922329342097),(1500,140204713058509),(1509,125908712833230),(1511,1117012568382750917),(1513,1040449725517127830),(1514,38388006895683748143276049),(1517,1585320401456832529),(1524,1540298698834763798),(1528,38387564200847577482436649),(1529,34156213124709237045723168),(1530,309514329740872988338164072470),(1531,14698446996),(1534,1540284404982276118),(1535,1540287703248216083),(1538,17114833053),(1547,226504764604424),(1549,13209409119247152169047),(1553,99136086663489996751970329),(1554,15101313177),(1555,10330568523584135995417),(1560,136905304703000),(1565,309517048606306346713332465668),(1566,1860038328989499417),(1570,131957436235919),(1571,16980590749),(1573,140204712960173),(1581,36875853429412795251048468),(1583,123709957996701),(1586,1261055727171215380),(1589,1540353673946349590),(1596,140195182403647),(1597,1135039063399170237),(1598,572024229797994543),(1601,12987070839973862440989),(1607,14508622630536774728990728),(1611,16845930644),(1614,15101190304),(1616,170430141087763),(1617,140204377366732),(1624,1396185707030372393),(1630,262470492037476332790507159556),(1634,1585335794821341216),(1635,13577312605488510918735),(1636,119687567288493311217205314),(1638,1396163717401845785),(1639,3726512548007251353608),(1643,1071984270166999175),(1644,1585329197751713884),(1648,309519165997544756919495245870),(1649,29319919473851127208026134),(1650,1062977070778040357),(1657,2251609936497299083896645445173292),(1658,1333091880732491801),(1663,13154623641),(1664,1466516),(1667,12987079838376689066064),(1668,12987079847173117673559),(1669,10367565622014466637846),(1679,572019280922140680),(1681,1711436585126035507),(1683,1148555360108077246),(1685,1612349146650951721),(1692,10805313560),(1694,9371981886633818791961),(1695,1148544363783618662),(1697,10805313564),(1699,140203907596463),(1716,12101573072439082024965),(1719,136349710737540),(1720,1117016417277452433),(1722,136354543165644),(1728,1387164214594281513),(1735,1148554259522642124),(1742,93696400077055434808459286),(1746,17114603677),(1754,9187564042126802657476),(1756,17114734799),(1757,486445391383273513),(1762,1121528814003601508),(1765,12101573072442370629649),(1768,463918593730748438),(1776,76775645027646455489609894),(1777,3800484190579449045033),(1780,1540300897656692758),(1785,13208440776058034905129),(1786,136355616923801),(1789,15101288608),(1793,14631420108),(1795,139654687866904),(1797,127558718603397),(1801,34155733495824480947347476),(1803,1085471976418828448),(1804,1459221261091119108),(1806,8191286718314249896081),(1807,62568921720526574835605640),(1808,1139536614974398628),(1809,1657386792662171725),(1815,125358352932996),(1818,124830151204862002941583385),(1821,1148557009845264607),(1822,1261023840260243473),(1824,10330613578272711319569),(1834,463918595072925721),(1835,56630687637529),(1836,15369609364),(1842,15053020599039849799746),(1843,8486204919017993150497),(1844,1585320400316006429),(1850,140204511314015),(1851,61147023387114284271687726732105170990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4346b781f916d9 0x1fe419180e30a42 0xb6c68487bb0296 0x1a6c379872b0ece) (w 0x18c6b44057818e 0x1be43b685650f06 0x25410289b10d8a 0x24541628de91096)) (q (w 0xdf402b88e311ba 0x3744455837506ee 0x402a849b0536 0x22d40028881118e) (w 0x29744f5405790d6 0x15c22d87170df2 0x220402a80c70936 0x15643588b5000a))) (q (q (w 0x7ec6c0830d0d7d 0x230424d8055113e 0x220414d8dd11156 0x3744455833d000a) (w 0x1444088c70536 0x4a016c021005a 0x4e07b856f0a56 0x1d241ab8b5708ad)) (q (w 0x36044cf86bf0e36 0x2dc3fc8013113e 0x22d4435865b1156 0x126c00288810b76) (w 0x285202ac0051102 0x147a02bc29b03d6 0x287c3698719006a 0x15446482d71156)))) (q (q (q (w 0x14463802d0042 0xbc44758cd8805b 0x16cc02240558916 0x23745f4861c808b) (w 0x3364396872b11d2 0xf94528851c80bf 0x147c22d8de907c2 0x237448a84b30e66)) (q (w 0x122c17887870f22 0x2204464849b10d6 0x24645c24061800a 0x80c4bc407f949e) (w 0x16441bb8d1f08e2 0x24f4243807f164e 0x126c2fd830900be 0xb6c3dd40838822))) (q (q (w 0x1a7437a87690116 0x39c22c817f0e16 0x406380db024e 0x72c20b40999182) (w 0x10440348279030e 0x17d43748c96813f 0x387c21d80c1027a 0xafc6b7870b02f6)) (q (w 0x124c04c8001012e 0x1fe4245809f0f76 0x13243bc889f09e2 0xa3405240b59182) (w 0x27c3dd80b50506 0x1fe4245805f0926 0x22ac3bc889f09e2 0xcfc0cc829b1ba2))))) (q (q (q (q (w 0x230400080831192 0x21ac45a80051102 0x2f60728164814b 0x7040ff88730a19) (w 0x1c5c32f876d1362 0x10c44e784570e36 0x124c651836d0892 0x230420880e5017a)) (q (w 0xa6c6e888ab09e2 0x227c00288810002 0x230404188c90ef2 0x21ac45a80051102) (w 0x1c4522870a8183 0x27c3dd806d0187 0x1fe4052848b0256 0x1de444f84f10182))) (q (q (w 0xa6c6e888ab1182 0x27e00288810002 0x194052c34514f9 0x22ac1bd805680cb) (w 0x8202bc0051102 0x232204fc02d013e 0x306249849b0b0e 0x227c31e81c91319)) (q (w 0x18427b85a1067e 0xa6c6e888ab0b76 0xa52030c0051102 0x1afc395861b0786) (w 0x121c16140db8f0e 0x116c1f2851d10a2 0x36c46e84b317fa 0x17ec18483330662)))) (q (q (q (w 0x38bc2ea40e78536 0x1dbc64b836f07a6 0x3de31e80e5136a 0x13dc2d0833f017e) (w 0x1fe407388c91b72 0x3042dd886b00c2 0x414d8dd11156 0x8404f80051102)) (q (w 0x26ac529402d805a 0x227a030c41109a6 0x1cdc39787310352 0x220424d89d70142) (w 0x13c4294409f800a 0x75c2db852703f6 0x14404b89891c3e 0xd2c08d41058332))) (q (q (w 0x231c0cc84c9020a 0x2204464805d1156 0x7ec6f041059182 0x75c3158b0b0afa) (w 0x1cc1a28347012e 0x27c3dd81050676 0x8407984c90ff2 0x231c000802d0332)) (q (w 0x2204464805d1156 0x2a1a04bc8c1000a 0xfcc37385591c32 0x5c01583710c8a) (w 0x15ec2be80848057 0xf2415084ea820b 0x215c54382250dea 0x18a464b836311b2)))))) (q (q (q (q (q (w 0x28444f802b020a 0x3fc43587bb00d2 0x5a401081c50202 0x6640728163025a) (w 0xc8c0008881005a 0x43208cc8c7000a 0x23d4105411d9312 0x1cb436a86a50542)) (q (w 0x1a413c8d090e6e 0x22d443587bb0232 0x4b4010810101fe 0xb40cc80e502c6) (w 0x1419180011102 0xcec4c44119918e 0x39408c802f021a 0x66407984c9012e))) (q (q (w 0x144638001005a 0x2ba04bc8c91182 0x1fe2057c06d00e2 0x2bc3dd8119013e) (w 0x25c09584450876 0x230400081991192 0x38ec42940978042 0x2b2c01e409f9896)) (q (w 0x27c44f899f0eaa 0x22d404b8c050ff2 0xb40cc802101e6 0x1444088c70002) (w 0x22ac009889e807b 0x1cac32f8a911b02 0x1444088c70e6e 0x15e44c480a2812f)))) (q (q (q (w 0x7ac006409f852e 0x27a006c29b06f6 0xd8c51e40398072 0x22ac223837b1522) (w 0x16c28380130876 0x1b403880530256 0x25c5ed87bb0072 0x40cc88c90936)) (q (w 0x2dc3fc84c91102 0x41a009c005118e 0x4c5dc8ca31a8e 0xb401080f3007a) (w 0xa843cc4013918e 0x255c34088d10166 0xc7201cc3ab164e 0x9e468f80390ac2))) (q (q (w 0x104424d893d00d2 0x19240318d1e807b 0x62c24386890072 0x40407f84db1a0e) (w 0x187202dc49b0822 0x1cb409988e9090e 0x24f403f803d00b6 0x126c2fd81c500aa)) (q (w 0x17fc0d8403d8822 0x8241058b1f03ca 0x1b54352865f11d2 0x114c6e586fd0dea) (w 0x40407f829b0932 0x10a02dc27900d2 0x1cc4455858909e2 0x61c5ed806117e6))))) (q (q (q (q (w 0x9e403484110916 0x2a443798dca8087 0x2b4404e407186f6 0x77464b87cb02da) (w 0xcfc05e8ca306da 0x25e278800101ca 0x10c3fc80711156 0x21ac04d842d00b6)) (q (w 0x227c2648613116a 0x1444088c10ef2 0x1c2c09e86e88087 0x26c40e08a250a16) (w 0x14d46228351171e 0x23043bc889f1156 0x1c6146885280b7 0x26402d80c30169))) (q (q (w 0x227c00081410916 0x22c24988c10ef2 0x16c00887f880b7 0x5fc045809100e2) (w 0x2304249845302f6 0xcfc02187bb025e 0x14440819901e6 0x1b7422a40118002)) (q (w 0x3542ee85610ca6 0x116446e861d0c42 0x3364396872b11d2 0x16e208893d0916) (w 0x1fe40728e59031d 0x10c3dd801100b6 0x3fc07988b510d6 0x23043bc889f0202)))) (q (q (q (w 0x144408001067e 0x21ac460803d1192 0xb40108113116a 0x1444080130002) (w 0xdec5488c168023 0x166a01ec41300d2 0x1b5c38287630f32 0x10e1bb845106b2)) (q (w 0x98430d8095097d 0x197c474891500ea 0xe8437e86f50de6 0x16e2fd829b0086) (w 0x9c437c8b5b0071 0x360466786c504ea 0x24f45ea806900b6 0xe624d803d0826))) (q (q (w 0x71c199851d12f1 0x1c0c21c8b071342 0x22d443583db0b46 0x220424d85bb0536) (w 0x16e45585fb000a 0x22d443584870071 0x1444088c90b76 0xe44d68d068073)) (q (w 0x17ec00288810826 0x24542cd40399192 0x1b5c6c087630d7e 0x10e14d83770086) (w 0x1ba40458139129d 0x16c179823f0a0e 0x426480f300a2 0x16ec24d85fb0086))))))) (q (q (q (q (q (q (w 0x2204464886b116a 0x22ac29584f1000a 0x16e052807280a3 0x25430d8569006d) (w 0x245403a86f90f26 0x360435f86c50cbe 0x21ac0218051113e 0x220424d85bb116a)) (q (w 0xde46485fb000a 0x3463e833101b5 0x17ec24d829b1522 0x8dc02d8036801b) (w 0x121c24587f901ca 0x1eec0cc80f30902 0x16ec464800d0072 0xde00288810002))) (q (q (w 0x24544d8809511e9 0x1e4c3c386d50cbe 0x126c2fd80370c3a 0x3fc45a886b1192) (w 0xde00288810202 0xcfc6dc84f701ed 0x664597809d0b52 0xe472c874a8073)) (q (w 0x2cbc04e85a914ce 0x3944da81310ede 0x36e40cc848b0ff2 0xeac45d85168073) (w 0x191432986210eae 0x1d4c0e388e913a6 0x34ac13089b10e9a 0x22ac0dc858906a2)))) (q (q (q (w 0x126406084530c82 0x22d44358493092a 0xcfc2dd810101fe 0x3602021c0051102) (w 0x349c44f85f912fe 0x3992028c00509ee 0x6c26985fd0ca6 0x1a6c395898f0c3a)) (q (w 0x7ac54883510f0e 0x10c02888ab06f6 0x21ac01b833f0072 0x408080ff116a) (w 0x8400880051102 0x1bd2008c013005a 0x2c1c00f81c7174e 0x4e2298cc90dca))) (q (q (w 0x122424188d30dad 0x84200dc14d0c02 0x24143b6833103aa 0x1fe40728b7b0e2e) (w 0x4445a886b0036 0x24b40e284110936 0x1444080011182 0x354108401b9192)) (q (w 0x75436f81b1056a 0x2e443b683311096 0x16fc36a865f11ba 0x126c39b872b0e62) (w 0x6c684401f8536 0x4445a886b003e 0x71420880051102 0x449688c91182))))) (q (q (q (q (w 0x7e30b80f08037 0x26a43958019049d 0x11c44a9801f1a12 0xc24197834f04de) (w 0x6c2fd82fd0606 0x4417c88b510d6 0x220446481990936 0x24b44608411000a)) (q (w 0xf9c39540198002 0x122424184db0dae 0x104424d814d0c02 0x38c01587ba8037) (w 0x1eea015c89f10d6 0x5a4071802b0142 0x4417c800101ca 0x41448586288057))) (q (q (w 0x5a43dd80a1113e 0x404463802b01ca 0x6c3fc801901fe 0x21ac45a88c1038a) (w 0x4417c892d0332 0x232400288810002 0x16c036811c805b 0xac385802d005e)) (q (w 0x6c3fc80e5145e 0x4417c88b510d6 0x23040e284c90332 0x3fc079892d1192) (w 0x220400080190202 0x95a00dc8c7000a 0x81c4f283670582 0x6c432880631332)))) (q (q (q (w 0x2540ea86b10d5e 0x1a9448a89970eda 0x1cac39787310daa 0x104424d8d090e6e) (w 0xae08080ff038a 0x185c00f85911635 0xac00d82fd0606 0x21ac46084110032)) (q (w 0x22044648011116a 0x66000892d000a 0xc8408380731c2d 0x40cc801105f2) (w 0x35bc0b0401b8032 0x131c53a876f0102 0x21ac1978b2707b6 0xae0b488c9116a))) (q (q (w 0xddc20280230735 0x255c03181c7056a 0x79461d865f132e 0x268407f87a10f36) (w 0x121c015830911a2 0x126c45a886b0902 0xc0c17e85fb0536 0xc143fc80e5148e)) (q (w 0x232426482f90002 0x166a015c0051102 0x1cbc48a899716b6 0x1a42098d070e56) (w 0x2eca016c49b0cb6 0xb40c588d310a2 0x1ac435787650d1a 0x22d432d83090666)))))) (q (q (q (q (q (w 0xb646485fb0936 0xf468389330b35 0x1ba01bc49b0826 0x16c03d806d04ba) (w 0x5c28380370f76 0x1ac435787650ca2 0x66426488b510d6 0xde464888101ca)) (q (w 0xe61eb86cf1961 0x131c53a807302c1 0x58c09b803707b6 0x291c2648a2f02d2) (w 0x194400b819901ca 0xe443588b50d5e 0xb407980ff0202 0xbf418187f90056))) (q (q (w 0x6c46385fb060a 0x24b40cc80190b76 0x4417c80010226 0x5e00288811192) (w 0x231c00882f91249 0x38c0854019802e 0x2f402b401b81b2 0x4400c83050ff2)) (q (w 0x124c00b80010042 0x82406b820a8057 0x9e46e586fd0d4a 0x6c3dd402d80d2) (w 0xac07f8453005a 0x220417c88b50926 0xc143fc81a5000a 0x8446080110032)))) (q (q (q (w 0x6e00b833f0002 0x10b40508097113d 0x2f465181a30f76 0x184c00b82f90992) (w 0x6418287f9034a 0x401088c10022 0x220432d88ab0057 0xb600d80050042)) (q (w 0x22ac54887670451 0xc0c17e886b0056 0x1444080110032 0x6c46080210822) (w 0x8240f281b08057 0xde03482790416 0xdc3dd81a3031d 0x336439b86d50d4a))) (q (q (w 0xb407980ff0056 0xbe445a833f0036 0xc143fc82fd002e 0x1444080110032) (w 0x6e00088c10042 0x22aa015c49301d5 0x200c05f87bb007a 0x6c496802b165e)) (q (w 0x6418287f9034a 0x40028881002e 0x2cba008c01105f2 0x32745e740178262) (w 0x25200ccdfb09d2 0x6dc36b86ab0942 0x110c2188c5b09de 0x15842428df30032))))) (q (q (q (q (w 0x1e4c30d8a4f0c3a 0x197c4b4891500ea 0x21ac063898f0d7e 0x17ec0d6829b116a) (w 0x231c01081bb060a 0x1444088c1011a 0x6e00080111122 0x6c72c8d751849)) (q (w 0x231c00081bb113e 0x840088891011a 0x6467f401b9182 0x400d87f9035a) (w 0x24dc46480111122 0x224200cc0111122 0x6400080111bea 0x4604688c68003))) (q (q (w 0x66182848b135d 0x6e15880cd0569 0x1512010c0fd0a89 0x1743fe402b984e) (w 0x1eca016c7f70fe2 0x1ee43db87bf00ba 0x1543f540378f62 0x231201cc87f110a)) (q (w 0x122c2de88af00c2 0x1401c802d060a 0x62021c0010006 0x17ec43f87eb0822) (w 0x221444180390936 0x10c59f88c28033 0x6400080030936 0x2a4c4654039800a)))) (q (q (q (w 0x6401680390fc2 0xe60008003000a 0x104419484cf09b5 0x141da849b00ba) (w 0x3440da40438002 0x10c45487db156e 0x141da849b0006 0x2bac73340438002)) (q (w 0xed40168043030a 0x10e0008003000a 0x1f84028ce570435 0xed40018043115e) (w 0x342a021c001000a 0x222202acc2701fa 0x10c123805780a2 0x40018005076a))) (q (q (w 0x1f3c0c280188087 0x10c01c40198fd6 0x1f6c02e87e08073 0xb401c81851cce) (w 0x400180050032 0xec02440198086 0x224c2fd830501a2 0x216444588750fda)) (q (w 0x64123888f112a 0x6600080050086 0x6600c82d90001 0xcbc39b83530c7d) (w 0xac06888e70cf2 0xae30283290042 0x23744b48c1b0c79 0xd426d872b067e)))))))) (q (q (q (q (q (q (q (w 0xae20886050056 0x239c0da832f1ce9 0x1f6c55b80d101fa 0xed4001802b1152) (w 0x6400286050002 0x15646dd87d28057 0x131410d8911064a 0x614733893f097a)) (q (w 0x181400080030056 0x1443f8402b8032 0xc01587c1005b 0xb640028001076a) (w 0xc02b402b8002 0xed40158247006b 0x10ba015c001000a 0x2a4c4564039800a))) (q (q (w 0x31e4473403b8faa 0x34407e8055036a 0x1842b080128087 0x27b410d8dd11386) (w 0x1f5c3ef83050916 0xdec208829b0086 0x416c80030076 0x18744a6821c8027)) (q (w 0x19042fc85890436 0xcfc03084930c7e 0xc3ef83050916 0x4c0c282d90a8a) (w 0xac01c80b90032 0x2a4c61840138002 0xac01c80131186 0xc01640138002)))) (q (q (q (w 0x6600080050fd6 0x6600c82d90f81 0x21d2009c0010026 0x40028247006a) (w 0xb643eb40138026 0xb616c87de8057 0x2cb465081b10035 0x25cc35f83330662)) (q (w 0xa6c0f58b8917e2 0xd616c87d28037 0x1324000808d1125 0x3192024c0130087) (w 0x1564c786c70cee 0x86c182803901a2 0x1e2024c0010092 0x34e42498acf1bf6))) (q (q (w 0x1a0c264801b152e 0x12dc19f80b08037 0x18ea02bc0f312b6 0x178422e84931216) (w 0x87458b80c70b12 0x258c3a88719131e 0x287c36686d10da6 0x11cc00d8e0700ae)) (q (w 0xdec00183050056 0x1514002842f05b2 0x4c02480430002 0x4e00080491862) (w 0x4e00980190001 0xda00cc21b0001 0xecc5ce832f0236 0x22bc24d81930042))))) (q (q (q (q (w 0xc8c6238c050bf2 0xc44488ad0a8a 0x6400283b50026 0x395c1da401b8002) (w 0x6c0008019000a 0x1746028e06806f 0x6c01b8247005a 0x1400083b50026)) (q (w 0x22a40288c308037 0xed4001801b006f 0x73a00dc0050002 0x6e000801b011a) (w 0x19e448387370685 0x45422786710cde 0x8451a81230536 0x126c457893f0bf2))) (q (q (w 0x22944308493092a 0x1ac29180030822 0x12607e8ce28087 0x272021c4110086) (w 0x2c8409a8111008a 0x3114056817d02fe 0xcfc49f86410c1a 0x64c249849b115e)) (q (w 0x8404140458006 0x14600188a510c2 0x1cdc395865f0151 0x14417e801f1a12) (w 0x21842fd8d1f00fe 0x1ac2088003114a 0x11c47e8702803f 0x15424380d30196)))) (q (q (q (w 0x2294430893d00be 0x19a023c29b0822 0x11c0448cd90902 0x11400f80210be6) (w 0x1402181890f6e 0x229443081130026 0x4001801b00d6 0x29c07d89d8803f)) (q (w 0x338430c8d2314c6 0x12a4266838d0d56 0x1722021c0b9092a 0x10c1698cd9090e) (w 0x1cc45ff8315170a 0x23a446e83810ee2 0x274c37c86790cbe 0x73437e86f50de6))) (q (q (w 0xdec208806b13ce 0x6401c801b003e 0xc72b8888803f 0x4002801f10ea) (w 0x3954454401f8032 0xc4548ab70006 0x7c002887f0002 0x10e239801f8032)) (q (w 0xa6c6e88c451471 0x124c0c9833f0c82 0x4ea022c0030faa 0x279459080530206) (w 0x3cc37987a3005e 0xa6c6e88a91007a 0x11402e87e106f6 0xc3ea805d0fc2)))))) (q (q (q (q (q (w 0x7c123842f0026 0xb640008043000a 0x400f8c310002 0xbe0098b41003f) (w 0x3e0008005001d 0x31c38380df00a9 0x3964380843115aa 0x172c3588bcb0322)) (q (w 0xecc03f83310956 0x124c14d85fb00b2 0x45444b80fd005e 0x6400d800f114a) (w 0x6ac2748403193a 0x7c00080130006 0xbc6d288ae805f 0x400f80130006))) (q (q (w 0x3e00c800f1cae 0x128c67087671c45 0x12844b482770662 0x37cc54b8577093e) (w 0x17ec2c582f718fa 0x381a017c37b03d6 0x1a0c264802f1b4a 0x3c21785450056)) (q (w 0x400d80050032 0xda007c013003e 0x3c43f80010006 0xd5c337400f800a) (w 0x8454e8a2901a6 0x16ec0008003114a 0x126c05c8019001e 0xe400c8e570072)))) (q (q (q (w 0x395c05b8e668027 0xa5c4e2401b8226 0x843db84d501ce 0x60424d80b90b76) (w 0x4c00d859f0312 0x40018039001e 0xe400c8e570032 0xc02788888027)) (q (w 0xe472b800f0002 0x172c5a0401b8032 0xe1c6a187f113ba 0x3c44480210536) (w 0x6e00d859f00d6 0x400180390026 0x2a8470140138032 0x7e4ee8dfb0b96))) (q (q (w 0xe400c8e570025 0x2ee469f8b0e8027 0x53c701402f8006 0x2b4c0e08dc5112e) (w 0x15541978d811b72 0x9840548ccd1b3a 0x19c4337896311c6 0x22bc4528019001e)) (q (w 0xa6c00980390042 0x2aa01bc0010006 0x380c048807d0846 0x36e419f8ad3013a) (w 0x1edc0c082971642 0x1fc401b8e411452 0x84017859f0076 0x3c0008003115e))))) (q (q (q (q (w 0xe400980190226 0x380c3748db48027 0xe472b80128043 0xc01c801b0032) (w 0xe472b80190002 0xccc59e40138032 0x378c33082330662 0x16ec0dc803d1b76)) (q (w 0x42a2802b001e 0x14009842f0936 0x1764524809e8037 0x14dc001856f023e) (w 0x103a017c19d052e 0xbc016800d023e 0x2a4407987a30de6 0x14dc14d8dd1007a))) (q (q (w 0x16ec001801b006a 0x15141bd84c9001e 0x10bc0008e070936 0x416c80050026) (w 0xc0401a400d8032 0x2c1c2f480630042 0x1a0c2498cc9127e 0x7ac0158005085e)) (q (w 0x380c1de80130a8a 0x36e4000833f15a6 0x7042ae401b801e 0xbe40dc89b1006a) (w 0x2a443d186bf1006 0x2b4c701801b007a 0xa6c6e88db9067e 0x10bc0008545001e)))) (q (q (q (w 0x3416c8013000a 0x7a000c0190002 0x91c00780058342 0xa12000c0130002) (w 0x18c2006c0b9030a 0x2c0a007c591093a 0x229c1cf40138926 0x141a00cc20f0e06)) (q (w 0x55c701401b9606 0x2bfc5bc86d6803f 0x11fa010ce6915ca 0x130470e402b949a) (w 0x1dec2b981e0805b 0x380a017c4370dd2 0x18a201aca47176e 0xb3201bc0010596))) (q (q (w 0x19417640398002 0x15cc00d403b976e 0xb200dc43706e2 0x3741478035021e) (w 0x231a016c00101da 0x11f201ec00105d6 0x9a44aa40438002 0x418940458002)) (q (w 0x2c9448a8030808f 0xc635e82550d36 0x38840878af108cd 0x421b85f1074a) (w 0x12243b8881a809f 0x384c1c2800d092e 0xf1c02782ab018e 0xde41bf80310382))))))) (q (q (q (q (q (q (w 0x7ac13b851b06ea 0x22d413484f50366 0x7342c5853510d6 0x11c3fc806b0822) (w 0x224402288c11156 0x10c01c87dd011a 0xb2006c001007a 0x1eec3fc832d00e6)) (q (w 0x4240c0818504de 0x9a4455800d0366 0x2304046889100d6 0x10c01c87dd008a) (w 0x1122006c001007a 0x9a421b83c70036 0x4f400d402d8002 0x166453084bb12e2))) (q (q (w 0xb40ed8b3917a6 0x21b200dc001086e 0x3840778e130026 0x230421b801b018e) (w 0x40468891008a 0x374579802e8027 0x6143fc80ed05ba 0x234448800d0026)) (q (w 0xf402180390fba 0x514464400d8002 0xbac01e8045001a 0xfac225400d8002) (w 0x3b41658445006e 0x4076890b0002 0x104424d80488027 0x1fe40c288270037)))) (q (q (q (w 0x10c02288c10026 0x2204134808d1122 0x3401c87dd118e 0x3600082eb0002) (w 0x171a009c2cd0fb9 0x12ac00f402d849a 0x2ec01a401f896a 0x4009402f8002)) (q (w 0x3b405d803a8027 0x2b72018c001035e 0xde16482c503ca 0x1ba01dc4151701) (w 0xe2c03d84010b62 0x12d420d8093026e 0xbc177852102d2 0x40d780ed0176))) (q (q (w 0x40f487f8807b 0x3314580888c808b 0x3e443886a30e66 0x1ac05c812515ce) (w 0x11e00081eb030a 0x89c20986bb04f9 0x1af410484dd0042 0x2454350873703ce)) (q (w 0x19bc33a867912d2 0x7ac0c2806b0172 0x8402381228043 0x86245818500d6) (w 0x380c37485e90751 0x36e44a0815515a6 0x844648001067e 0x22d400684f51182))))) (q (q (q (q (w 0x860218013008a 0x2c94352869303a5 0x216c39b837f0046 0x10444e389f71412) (w 0x2e427a81eb0042 0x4c0c2804300d6 0x4022800d0916 0x182c25c86428043)) (q (w 0x8e2b385a1022e 0x119c062802d0a0d 0x382c25d8b391606 0x13c421b852b0ace) (w 0x3c376402d8002 0x33c33c89151432 0xe1439b872b0192 0xb446089c713ee))) (q (q (w 0x10c03580b90bf6 0x342458013030a 0x220401088ab008a 0x48c079853c801f) (w 0x27dc39b83750cf2 0x232401188c1138e 0x122c01088ab001e 0x10c035800d030a)) (q (w 0x3e44080450026 0x220400785c51121 0x1041c58526801f 0x1074047402180ee) (w 0x126c00e87bb052e 0x13dc464402381fa 0x382c0108023005b 0x22ac278852b0b46)))) (q (q (q (w 0x56c70180431cae 0x44c007844d1cb2 0x8600080ed0026 0x17ac1a7803315f1) (w 0x111419781810176 0x126c26a801b003a 0x8446080ed01fa 0x10c0078013001a)) (q (w 0x4d41d240238002 0x3d428183b714e6 0x17b464b82a70556 0x2ec0c9833f0c86) (w 0x8c46485ad1946 0x39640ad8e030042 0x3c72b88ab09e2 0x407680430026))) (q (q (w 0x11e42d18e028043 0xa5c21282430bae 0x6ac1778169010a 0xc9c2958e0b0176) (w 0x3c72b88ab09e2 0x224472c80430026 0x8e00080ed0042 0x23741628de9164d)) (q (w 0x1bf437985610daa 0xa641b1876b150e 0x105411282a70476 0x347c01e87bb010a) (w 0x3f403588b50172 0x5a43e583491182 0x3b472c81ab0176 0x184c01180211122)))))) (q (q (q (q (q (w 0x395c45584f1001a 0x40218013001e 0x9e40f18ae88067 0x1eec21583f1065e) (w 0x363c0188c5f05da 0x8c46080331192 0x3b401088911cb2 0x3c72b88ab01fa)) (q (w 0x8600080430026 0x8e0c2848b0ad9 0x1bc004802b0edd 0x237419b85a50b46) (w 0xc9c278866f11c6 0x14ac0118891003e 0x395c45580210ff2 0x34009800f0086))) (q (q (w 0x5742bc40098002 0x2471e87bb084a 0x1cc011889101fa 0x843fc852b064e) (w 0x10c0078e571156 0x2774000800d0026 0x14ac0118891124e 0x395c45580210ff2)) (q (w 0x34009800f0086 0x395c455844d005a 0x260218013001e 0xea00dc1850035) (w 0x128c01b401f8306 0x323a011c0b90dae 0x89413b858519ca 0x23741868de90046)))) (q (q (q (w 0x2e04337840d11c6 0x1ac68f80fd0246 0xae27889a706c6 0x158420683cb0575) (w 0x180c6f48cbc805b 0xc605c88e311ba 0x1bcc3108c2319e9 0xb401887870d36)) (q (w 0x33c0a3814b0292 0x1ac68f80fd0192 0x1dac2068022805b 0x237418686f91bd2) (w 0x19bc33a827711c6 0x3f40168c6516e2 0x192a016c06b1a3e 0xf1c11c886d0096))) (q (q (w 0x14243e58c7b0b0a 0x1eec015802d0382 0x382c4d38363003e 0x13c422688b50c26) (w 0x249c3168e571156 0x1ac72c8d7501fa 0x2304006801b1122 0x3c01087f90012)) (q (w 0x7e00080130086 0x22c5938225004d 0xa9443682c5015a 0x140c15583c70532) (w 0x347c45a80b906e2 0x37a4471801f124e 0x574206866f11ba 0x1eec07e806b0806))))) (q (q (q (q (w 0x1a8437c876d05b6 0x230400d8e590cea 0x3c01087f90012 0x7e00080130086) (w 0x323c013c26f004d 0x4fc15581c103b2 0x7c5fb8e030126 0xe7c201837502ba)) (q (w 0x249c72b88ab1702 0x843fc801b1cb2 0xb6c3dd866f11c6 0x1be400488c10eda) (w 0x1ac09186750d42 0x4c00780fd0086 0x2c2e1402b8002 0xdd420085890c66))) (q (q (w 0x17ec05c8a35170a 0x19d43b6866f122a 0x2dc2005c06b0246 0x33c012802304ee) (w 0x10341c9820f08b6 0x35c470180930016 0x1eec015836317ee 0x1be43b68de905b6)) (q (w 0x19d447188dd0d42 0x2e427a81230cde 0x35d468f80fd116a 0x6c448806b1cb2) (w 0x1fe400488c1001a 0x4c021800f0042 0x180c1ec81208017 0x1b5433c88dd0ee2)))) (q (q (q (w 0x1bd437989d3132e 0x1ac68f80fd0dfa 0x188448c85c2804b 0x1914373836b0ac2) (w 0x324067814b0292 0x37a429d8e768057 0x19d446e89150eda 0x16240158c650cde)) (q (w 0x35c470180930802 0xd8c1ba837d17ee 0x3f405c876b16c6 0x35d40358d1f00b2) (w 0x11d2015c1830f76 0x52c00c8de90e2a 0x6606480cf0286 0x7040ec80270415))) (q (q (w 0x8e405540278002 0x9c28687cb0b0a 0x1a845fb8e030126 0x646328675003e) (w 0x940158403081a 0x396400581830f76 0x22d405c861309ea 0x347c72b88ab09e2)) (q (w 0x1ac00d89271122 0x10c00680091182 0x3c07e80210ff2 0xd9c011400b8026) (w 0x666f489750546 0x2f2c270843118d5 0x7e1d683af0842 0xd9c2e1862f0f05))))))))) (q (q (q (q (q (q (w 0xcc45938ce10aca 0x2e43b58b850032 0x37a40358d1f00b2 0x89401b401981fa) (w 0xfc0bf832f00e6 0x100c20680870dae 0x22c00f8d750032 0x1db46f482db0f76)) (q (w 0x237448a86a10df2 0x21b4337867511c6 0x31c07080ef18ca 0x6c44889270016) (w 0x1ac45a80b91a3e 0x10c00680091182 0x3c07e80210ff2 0xbb2005c0010026))) (q (q (w 0x22440d78259003e 0x1cdc16d87bb1906 0x237435086f90eda 0x48c33786750cf2) (w 0x230472b88ab00d6 0x1fe4021800d0012 0x4c00780fd0042 0x132004c00b1192)) (q (w 0x2c4648009030a 0x2600980210ff2 0x24005c00105d5 0x3600082a88013) (w 0x3b2007c0010555 0x413440198002 0x7e00082e48037 0x802010c00105d1)))) (q (q (q (w 0x412f40238002 0x9e00082ac804b 0x54a015c0010175 0x400a402d8002) (w 0x600080e8802b 0x1aba018ce571101 0x1f72019c27704e6 0x162421c40378016)) (q (w 0x289c1648adb06ea 0x1ac201dc8e3122a 0x10a01ec30705fe 0xe43ee88910046) (w 0x9201fc00b0012 0x7ac5638a9b04ee 0x156c5d78a650bf6 0x2444f40258b16))) (q (q (w 0x15e41978c3c8083 0x7451487bb0cde 0x6c05b87f9030a 0x1f7407e849b118e) (w 0xfc02188c10072 0xb7c1838cf2808b 0x23c44cd8bb31396 0x614245869f17ea)) (q (w 0x112a023c5fb0936 0x2edc049841d0052 0x6400e87bb005e 0x11c3fc81930056) (w 0x3f445a889f1182 0xfc24d80b90026 0x760058009008a 0x31943fc80c716a9))))) (q (q (q (q (w 0x38d4671866f030a 0x1eec0ce81fb0822 0x2e74463801b1156 0x16ec24d890301fa) (w 0xe43ee8043003a 0x6e0058009007e 0xb409b815f03bd 0xac00c834f015a)) (q (w 0x11c3d280270ff2 0xcbc02088b50f76 0x2e402184d5173a 0x6c009849b01fa) (w 0x2c004803f003a 0x224200dc00b1122 0xe401b401d8016 0xb62e2801a8053))) (q (q (w 0x230201bc0050035 0xde01b803f8016 0x4007823d03bd 0x6004801902d2) (w 0x3e00d800b0021 0x1d9c2468cc70945 0x1f644b4899116ca 0x23ec0128baf1536)) (q (w 0x162c56381eb117e 0x156c2fd801b0992 0xb42174025806e 0x6ac6808000805b) (w 0x48a000c02b0032 0x19bc5328991029a 0x246a020c0370f0e 0x2992022c48d081a)))) (q (q (q (w 0x1b5c01e8033042a 0xcc431780450756 0x237401d830d1bd2 0x1640358d1f0082) (w 0x3f42fd85bb03f6 0x9445580370ab6 0x227c021802d116a 0x24009800f0172)) (q (w 0x6c02180010ff2 0xdc2dd81bc801f 0x2400780030086 0x640c98016801f) (w 0x2401140178056 0x27401a401b8086 0x34f400188c8804b 0x225401c87e10046))) (q (q (w 0xb6021800f0012 0x31c46b8aa511f1 0x17a42f58445030a 0x16840608d270ff2) (w 0x3f4455833f002e 0x10c00d844d0062 0x74021806b0016 0x8a00bc02d0052)) (q (w 0x6e00480431cae 0x762d685af0049 0x6c45480031181 0x1400b888f0052) (w 0x2c01888aa8007 0xc01f40058086 0x2401188908007 0x8446340178086)))))) (q (q (q (w 0x295a00dc00f1192 0x860218e4115ea 0x4bc5c78cd70221 0x2edc017801d1946) (w 0x1eec3d280190056 0x156c4fa80210ff2 0xc4455833f0036 0x232444888b5113e)) (q (w 0x2e400b844d003e 0x16ec0fd80130226 0x3c00480430006 0x10545948e3c802f) (w 0x9c1a787bb04de 0xcfc0038589001a 0x3f449384b7132a 0x227c2ad84c9000a))) (q (w 0x220400087f90022 0x16ec00b88c9002a 0x10c00780130006 0xb0012) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h27 h28 h36 h44 h52 h58 h59 h64 h79 h92 h96 h106 h108 h110 h122 h123 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,Z995,Z2009,(R u57 Z3117 57)⟩,⟨⟨Z291,(R Z4130 u60 60),Z291,Z291⟩,Z1214,Z2332,Z3449⟩,⟨(R u27 Z532 27),Z1517,Z2579,Z3663⟩,⟨Z777,Z1782,Z2799,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),Z2052,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z379,Z4146,Z379,Z379⟩,(R u57 (R u27 Z1248 27) 57),Z2399,Z3512⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1541 96),(R Z2641 u123 123),Z3745⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2837,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u106 Z2152 106),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4162 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1358 27),(R u79 Z2426 79),Z3564⟩,⟨Z671,(R u79 Z1595 79),(R Z2697 u100 100),Z3776⟩,⟨Z883,(R u37 Z1907 37),Z2875,Z3918⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4089,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1166 85),(R (R Z2219 u108 108) u123 123),Z3341⟩,⟨(R u106 Z495 106),(R u21 Z1452 21),(R (R Z2483 u108 108) u110 110),Z3610⟩,⟨(R Z719 u110 110),(R u101 (R u65 Z1704 65) 101),Z2767,Z3823⟩,⟨Z933,(R u37 Z1961 37),(R u57 Z2926 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1014 u28 28) u52 52),Z2019,(R u121 Z3138 121)⟩,⟨⟨Z300,Z4134,Z300,Z300⟩,(R u96 Z1219 96),Z2344,Z3470⟩,⟨(R u79 Z545 79),(R Z1521 u32 32),(R Z2589 u122 122),Z3670⟩,⟨Z795,Z1809,Z2806,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R Z2059 u100 100),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,(R u121 Z1280 121),Z2411,Z3519⟩,⟨(R u92 Z603 92),Z1545,(R Z2646 u123 123),Z3756⟩,⟨Z818,(R u37 Z1885 37),Z2841,Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3319⟩,⟨⟨Z460,(R Z4166 u60 60),Z460,Z460⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2435,Z3570⟩,⟨Z683,(R u96 (R u92 Z1638 92) 96),(R u37 (R u21 Z2710 21) 37),Z3783⟩,⟨Z898,(R u37 Z1913 37),(R (R Z2884 u52 52) u64 64),Z3923⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4096,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1170 85),(R u37 Z2278 37),Z3403⟩,⟨Z502,(R u85 Z1475 85),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3635⟩,⟨(R Z723 u110 110),(R u36 Z1728 36),Z2771,Z3827⟩,⟨(R u27 Z944 27),(R u37 Z1972 37),(R u121 Z2939 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2028 36),Z3155⟩,⟨⟨(R u79 Z334 79),(R Z4138 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u96 Z1225 96),(R Z2354 u42 42),Z3491⟩,⟨(R Z562 u91 91),(R u96 Z1530 96),Z2594,Z3716⟩,⟨(R u79 Z805 79),(R Z1814 u100 100),Z2814,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),Z2064,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4154,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1310 u28 28) u58 58),(R u79 Z2415 79),Z3525⟩,⟨(R (R Z642 u5 5) u15 15),(R u27 Z1566 27),Z2678,Z3761⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),Z2851,Z3908⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R u21 Z1140 21),Z2185,Z3325⟩,⟨Z471,(R u92 Z1435 92),Z2450,Z3577⟩,⟨Z694,Z1659,(R u101 (R u85 Z2736 85) 101),Z3789⟩,⟨Z906,(R u101 Z1935 101),(R Z2906 u128 128),Z3931⟩⟩,⟨⟨⟨Z178,Z4100,Z178,Z178⟩,Z1188,(R u37 Z2291 37),Z3433⟩,⟨Z506,(R u85 Z1487 85),(R u121 Z2516 121),Z3649⟩,⟨(R u79 Z763 79),(R u106 Z1758 106),Z2791,Z3831⟩,⟨(R u27 Z956 27),(R u101 Z1986 101),(R u121 Z2943 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1064 85),Z2045,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1235,Z2387,Z3505⟩,⟨Z576,(R u96 Z1537 96),(R (R Z2618 u52 52) u59 59),Z3722⟩,⟨(R u96 (R u79 Z809 79) 96),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2826,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u121 (R u106 Z2096 106) 121),Z3251⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1314 u28 28) u58 58),Z2420,Z3546⟩,⟨(R u79 Z648 79),(R u96 Z1583 96),Z2686,Z3769⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),Z2858,Z3914⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4085,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1144 21),(R (R Z2194 u44 44) u59 59),Z3333⟩,⟨Z486,(R u96 (R u92 Z1439 92) 96),(R Z2459 u64 64),Z3593⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),Z2753,Z3816⟩,⟨Z927,(R Z1957 u110 110),(R Z2911 u128 128),Z3935⟩⟩,⟨⟨⟨Z284,Z4126,Z284,Z284⟩,Z1201,(R u101 Z2317 101),Z3439⟩,⟨(R u27 Z520 27),Z1500,(R (R Z2562 u52 52) u58 58),Z3656⟩,⟨(R u79 Z772 79),(R u36 Z1771 36),Z2795,Z3839⟩,⟨Z981,(R u101 Z1996 101),Z3105,(R Z3958 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,Z2011,(R u57 Z3118 57)⟩,⟨⟨Z293,Z4131,Z293,Z293⟩,(R u96 Z1216 96),Z2333,Z3454⟩,⟨(R u79 Z539 79),Z1518,Z2583,Z3665⟩,⟨Z788,Z1785,Z2802,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2053,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z382,Z4147,Z382,Z382⟩,(R u57 (R u27 Z1251 27) 57),(R Z2406 u15 15),Z3514⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 Z1542 96),(R Z2642 u123 123),Z3746⟩,⟨Z814,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2838,Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R Z3263 u123 123)⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u79 Z2427 79),Z3566⟩,⟨Z672,(R u79 Z1599 79),(R Z2698 u100 100),Z3778⟩,⟨Z894,(R u37 Z1908 37),(R (R Z2880 u52 52) u64 64),Z3920⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4090,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1167 85),(R (R Z2220 u108 108) u123 123),Z3397⟩,⟨Z496,(R u21 Z1456 21),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3613⟩,⟨(R Z720 u110 110),Z1712,Z2768,Z3824⟩,⟨Z936,(R u37 Z1969 37),(R u57 Z2927 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1015 u28 28) u52 52),(R u36 Z2022 36),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z331 79),Z4135,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1220,Z2345,Z3472⟩,⟨Z547,(R Z1524 u32 32),(R Z2591 u122 122),Z3677⟩,⟨(R (R Z798 u15 15) u32 32),Z1810,Z2811,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1079 21),(R Z2060 u100 100),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z403,(R Z4151 u60 60),Z403,Z403⟩,(R Z1282 u91 91),(R u79 Z2412 79),Z3521⟩,⟨(R u92 Z605 92),Z1546,Z2674,Z3758⟩,⟨(R u96 Z819 96),(R u37 (R Z1888 u5 5) 37),Z2842,Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3321⟩,⟨⟨Z462,Z4167,Z462,Z462⟩,(R u96 (R u92 Z1431 92) 96),Z2437,Z3572⟩,⟨Z684,(R u96 (R u92 Z1643 92) 96),(R u37 (R u21 Z2716 21) 37),Z3784⟩,⟨Z899,Z1931,(R (R Z2885 u52 52) u64 64),Z3926⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4097 u60 60),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1171 85),(R u37 Z2281 37),Z3408⟩,⟨(R u106 Z503 106),(R u85 Z1478 85),Z2488,Z3641⟩,⟨(R u79 Z753 79),(R Z1737 u42 42),Z2776,Z3828⟩,⟨(R u27 Z945 27),(R u37 Z1974 37),(R u121 Z2940 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u36 Z2029 36),Z3158⟩,⟨⟨(R u79 Z335 79),Z4139,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u96 Z1226 96),Z2382,Z3495⟩,⟨Z565,Z1532,Z2607,Z3718⟩,⟨(R u96 (R u79 Z806 79) 96),(R u36 Z1819 36),Z2815,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4155,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1311 u28 28) u58 58),Z2416,Z3540⟩,⟨(R (R Z644 u5 5) u15 15),(R u27 Z1571 27),Z2680,Z3762⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z2852,Z3909⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,(R u21 Z1141 21),Z2188,Z3327⟩,⟨Z473,(R u92 Z1436 92),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3791⟩,⟨Z908,(R u101 Z1937 101),(R Z2907 u128 128),Z3932⟩⟩,⟨⟨⟨Z179,Z4101,Z179,Z179⟩,Z1189,(R u37 Z2296 37),Z3434⟩,⟨Z512,(R u85 Z1490 85),Z2537,Z3652⟩,⟨(R u79 Z768 79),(R Z1761 u100 100),Z2792,Z3832⟩,⟨Z959,(R u101 Z1987 101),(R u121 Z2944 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4011 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),Z2046,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R u57 (R u27 Z1239 27) 57),Z2388,Z3508⟩,⟨(R Z586 u28 28),(R u96 Z1538 96),(R (R Z2619 u52 52) u59 59),Z3724⟩,⟨(R u79 Z810 79),(R (R u36 Z1840 36) u44 44),Z2829,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1325 92),(R u79 Z2421 79),Z3550⟩,⟨(R u79 Z656 79),(R u96 (R u79 Z1587 79) 96),Z2688,Z3773⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2859,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4086,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1154,(R (R Z2195 u44 44) u59 59),Z3335⟩,⟨(R u106 Z489 106),(R u92 (R Z1444 u91 91) 92),(R (R Z2460 u44 44) u64 64),Z3598⟩,⟨Z709,(R u101 (R u65 Z1692 65) 101),Z2764,Z3817⟩,⟨Z929,Z1958,(R u57 Z2923 57),Z3936⟩⟩,⟨⟨⟨Z287,Z4127,Z287,Z287⟩,(R Z1203 u32 32),(R u101 Z2320 101),Z3445⟩,⟨Z521,Z1506,(R (R Z2563 u52 52) u58 58),Z3658⟩,⟨(R u79 Z773 79),(R u36 Z1773 36),Z2796,Z3840⟩,⟨(R Z983 u91 91),(R u101 Z1997 101),(R u57 Z3106 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),(R u36 Z2016 36),(R u121 Z3132 121)⟩,⟨⟨(R Z296 u69 69),Z4132,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1217 96),Z2339,Z3456⟩,⟨Z542,Z1519,Z2586,Z3666⟩,⟨Z790,Z1791,Z2803,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,Z2057,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,(R u121 Z1268 121),(R Z2408 u15 15),Z3515⟩,⟨(R (R Z591 u28 28) u44 44),Z1543,(R Z2644 u123 123),Z3749⟩,⟨(R u96 Z815 96),(R u37 Z1876 37),Z2839,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3317⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u79 Z2428 79),Z3568⟩,⟨Z674,(R u96 (R u92 Z1633 92) 96),(R Z2699 u100 100),Z3780⟩,⟨Z896,(R u37 Z1910 37),(R (R Z2881 u52 52) u64 64),Z3921⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,(R u85 Z1168 85),(R (R Z2221 u108 108) u123 123),Z3399⟩,⟨(R u106 Z498 106),(R u21 Z1467 21),(R (R Z2485 u110 110) u128 128),Z3620⟩,⟨(R Z721 u110 110),(R u36 Z1724 36),Z2769,Z3825⟩,⟨(R u27 Z941 27),(R u37 Z1970 37),(R u57 Z2928 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1020 92),(R u36 Z2023 36),(R u121 Z3144 121)⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,(R u96 Z1222 96),Z2349,Z3473⟩,⟨(R u79 Z551 79),(R u96 Z1527 96),(R Z2592 u122 122),Z3680⟩,⟨(R (R Z801 u15 15) u32 32),Z1811,Z2812,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R Z2062 u100 100),Z3211⟩,⟨⟨Z404,Z4152,Z404,Z404⟩,Z1288,Z2413,Z3522⟩,⟨Z618,Z1551,Z2675,Z3759⟩,⟨(R u96 Z822 96),(R u101 Z1889 101),Z2849,Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),Z2170,Z3322⟩,⟨Z465,(R u96 (R u92 Z1432 92) 96),Z2439,Z3574⟩,⟨Z687,(R u96 (R u92 Z1644 92) 96),(R u37 (R u21 Z2719 21) 37),Z3786⟩,⟨Z901,(R u101 Z1932 101),Z2889,Z3927⟩⟩,⟨⟨⟨Z172,(R Z4098 u60 60),Z172,Z172⟩,Z1180,(R u37 Z2284 37),Z3412⟩,⟨(R u106 Z504 106),(R u85 Z1481 85),(R u57 Z2490 57),Z3644⟩,⟨(R u79 Z754 79),(R u106 Z1755 106),Z2778,Z3829⟩,⟨Z946,Z1983,(R u121 Z2941 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u36 Z2030 36),Z3168⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1227,Z2383,Z3500⟩,⟨Z566,Z1533,(R (R Z2615 u52 52) u59 59),Z3719⟩,⟨(R u79 Z807 79),(R u36 Z1822 36),Z2823,Z3880⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z429,(R Z4156 u60 60),Z429,Z429⟩,(R (R Z1312 u28 28) u58 58),(R u79 Z2417 79),Z3542⟩,⟨(R u79 Z645 79),(R (R Z1577 u15 15) u32 32),Z2682,Z3763⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),Z2855,Z3910⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4083,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨Z476,(R u96 (R u92 Z1437 92) 96),(R Z2457 u44 44),Z3579⟩,⟨Z702,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3792⟩,⟨Z922,(R u101 Z1938 101),(R Z2909 u128 128),Z3933⟩⟩,⟨⟨⟨Z184,Z4124,Z184,Z184⟩,Z1194,Z2299,Z3436⟩,⟨(R u27 Z515 27),(R u85 Z1493 85),Z2541,Z3653⟩,⟨(R u79 Z769 79),Z1765,Z2793,Z3833⟩,⟨Z969,(R u101 Z1988 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4012 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),Z2047,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z359,Z4144,Z359,Z359⟩,(R u57 Z1242 57),Z2390,Z3509⟩,⟨(R Z587 u44 44),(R u96 Z1539 96),Z2626,Z3737⟩,⟨(R u96 (R u79 Z811 79) 96),(R (R u36 Z1841 36) u52 52),Z2830,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u121 Z2102 121),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1326 92),(R u79 Z2424 79),Z3551⟩,⟨(R u79 Z657 79),(R u96 Z1588 96),Z2691,Z3774⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,Z2863,Z3916⟩⟩,⟨⟨⟨Z153,Z4087,Z153,Z153⟩,(R u85 Z1156 85),(R Z2196 u59 59),Z3337⟩,⟨Z491,Z1447,(R (R Z2461 u44 44) u64 64),Z3602⟩,⟨Z714,(R u101 (R u65 Z1698 65) 101),Z2765,Z3820⟩,⟨Z930,(R u37 Z1959 37),(R u57 Z2924 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z288,Z4128,Z288,Z288⟩,(R Z1206 u32 32),(R u101 Z2322 101),Z3446⟩,⟨(R u27 Z522 27),Z1507,(R (R Z2565 u52 52) u58 58),Z3660⟩,⟨(R u79 Z774 79),(R u36 Z1774 36),Z2797,Z3841⟩,⟨Z989,(R u101 Z1998 101),(R u57 Z3111 57),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1013 u28 28) u52 52),(R u36 Z2017 36),(R u121 Z3137 121)⟩,⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1218,Z2343,Z3458⟩,⟨(R u79 Z543 79),Z1520,(R Z2588 u122 122),Z3668⟩,⟨Z792,Z1808,Z2804,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4021,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R Z2058 u100 100),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,(R u121 Z1271 121),Z2409,Z3517⟩,⟨(R u92 Z594 92),Z1544,(R Z2645 u123 123),Z3752⟩,⟨(R u96 Z817 96),(R u37 Z1879 37),Z2840,Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3318⟩,⟨⟨Z459,(R Z4165 u60 60),Z459,Z459⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2429,Z3569⟩,⟨Z682,(R u96 (R u92 Z1637 92) 96),Z2700,Z3782⟩,⟨Z897,(R u37 Z1911 37),(R Z2882 u52 52),Z3922⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4095,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1169 85),(R Z2222 u123 123),Z3401⟩,⟨(R u106 Z500 106),Z1470,(R (R Z2486 u108 108) u128 128),Z3632⟩,⟨(R Z722 u110 110),(R u36 Z1725 36),Z2770,Z3826⟩,⟨Z943,(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1050 21),Z2025,(R u121 Z3150 121)⟩,⟨⟨Z333,Z4137,Z333,Z333⟩,(R u96 Z1223 96),(R Z2351 u42 42),Z3488⟩,⟨(R u79 Z556 79),(R u96 Z1529 96),(R Z2593 u122 122),Z3684⟩,⟨(R u79 Z804 79),(R Z1813 u100 100),Z2813,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R Z2063 u100 100),Z3231⟩,⟨⟨Z405,Z4153,Z405,Z405⟩,Z1305,Z2414,Z3524⟩,⟨(R (R Z640 u5 5) u15 15),Z1553,Z2677,Z3760⟩,⟨(R u96 Z823 96),(R u101 Z1891 101),Z2850,Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4047 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),Z2181,Z3323⟩,⟨Z470,(R u96 (R u92 Z1433 92) 96),Z2444,Z3575⟩,⟨Z688,(R (R u96 Z1656 96) u128 128),(R u37 (R u21 Z2720 21) 37),Z3787⟩,⟨Z903,(R u101 Z1934 101),Z2892,Z3930⟩⟩,⟨⟨⟨Z173,Z4099,Z173,Z173⟩,Z1182,(R u37 Z2287 37),Z3432⟩,⟨(R u106 Z505 106),(R u85 Z1482 85),Z2511,Z3645⟩,⟨(R u79 Z759 79),(R u106 Z1756 106),Z2790,Z3830⟩,⟨(R u27 Z954 27),(R u101 Z1985 101),(R u121 Z2942 121),Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z4008,Z35,Z35⟩,(R u85 Z1062 85),Z2031,Z3178⟩,⟨⟨(R u79 Z344 79),Z4141,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 Z1228 96),Z2385,Z3501⟩,⟨Z567,Z1536,(R (R Z2616 u52 52) u59 59),Z3721⟩,⟨(R u79 Z808 79),(R u36 Z1831 36),Z2824,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4031 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1105 85),(R u121 (R u106 Z2093 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4157 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1313 u58 58),(R u79 Z2418 79),Z3545⟩,⟨(R u79 Z647 79),(R u96 (R u79 Z1582 79) 96),Z2684,Z3764⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),Z2856,Z3911⟩⟩,⟨⟨⟨Z149,Z4084,Z149,Z149⟩,(R u21 Z1143 21),(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨(R Z481 u42 42),(R u96 (R u92 Z1438 92) 96),(R (R Z2458 u44 44) u64 64),Z3591⟩,⟨Z703,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3810⟩,⟨Z925,(R u101 Z1941 101),(R Z2910 u128 128),Z3934⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4125,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1195,(R u101 Z2316 101),Z3437⟩,⟨Z516,Z1496,Z2560,Z3654⟩,⟨(R u79 Z771 79),(R u36 Z1770 36),Z2794,Z3835⟩,⟨Z972,(R u101 Z1995 101),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),Z2051,(R Z3183 u58 58)⟩,⟨⟨Z378,(R Z4145 u60 60),Z378,Z378⟩,(R u57 Z1245 57),Z2394,Z3510⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 Z1540 96),Z2630,Z3742⟩,⟨(R u79 Z812 79),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2832,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4161,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1339 u122 122),Z2425,Z3563⟩,⟨(R Z669 u69 69),(R u96 (R u79 Z1589 79) 96),(R Z2696 u100 100),Z3775⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),Z2869,Z3917⟩⟩,⟨⟨⟨Z155,Z4088,Z155,Z155⟩,(R u85 Z1159 85),(R (R Z2217 u108 108) u123 123),Z3339⟩,⟨(R u106 Z492 106),(R u21 Z1449 21),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3608⟩,⟨Z718,(R u101 (R u65 Z1703 65) 101),Z2766,Z3821⟩,⟨Z932,(R u37 Z1960 37),(R u57 Z2925 57),Z3938⟩⟩,⟨⟨⟨Z290,Z4129,Z290,Z290⟩,(R u96 Z1213 96),(R Z2325 u110 110),Z3447⟩,⟨(R u27 Z528 27),Z1510,(R (R Z2567 u52 52) u58 58),Z3661⟩,⟨(R u79 Z775 79),(R u36 Z1775 36),Z2798,Z3854⟩,⟨Z990,(R u101 Z2000 101),(R u57 Z3112 57),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
