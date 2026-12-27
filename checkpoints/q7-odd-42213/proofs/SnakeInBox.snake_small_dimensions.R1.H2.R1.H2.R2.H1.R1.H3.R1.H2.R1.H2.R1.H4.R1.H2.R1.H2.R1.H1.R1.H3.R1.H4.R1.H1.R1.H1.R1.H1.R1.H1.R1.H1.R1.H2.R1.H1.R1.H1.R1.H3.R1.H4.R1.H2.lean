import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2755935 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228358203) (lf 69825498701915) (lf 3539303)) (node (lf 696339) (lf 869299194036617376) (lf 68726792233005) (lf 10469818396)) (node (lf 125906229469349) (lf 1925325) (lf 3293443) (lf 1597494)) (node (lf 4228243495) (lf 1744981) (lf 3375425) (lf 125359358771296))) (node (node (lf 13221568645) (lf 68723839311917) (lf 123710025179297) (lf 3449251)) (node (lf 47832446984199) (lf 55531042021381) (lf 131407344681134) (lf 13423108168)) (node (lf 26940786663461) (lf 15906513101) (lf 3424537) (lf 123158187999296)) (node (lf 35737416572945) (lf 15101272277) (lf 3457353) (lf 16913358972))) (node (node (lf 2751602697) (lf 106115557073053) (lf 13134550210374361710628) (lf 85771570872336)) (node (lf 855771900466610318) (lf 56630151028807) (lf 8523849851) (lf 1335422)) (node (lf 828759099802173576) (lf 14966989007) (lf 3424553) (lf 15302418532)) (node (lf 12953460881) (lf 68725718605909) (lf 3490133) (lf 12953460881))) (node (node (lf 9731956871) (lf 11732417495893935570990) (lf 13208337187768711561254) (lf 15771762704)) (node (lf 1368227) (lf 12101532526851584983048) (lf 16980476092) (lf 12080037940)) (node (lf 4094042157) (lf 14027448465) (lf 3473717) (lf 13422805064)) (node (lf 103366442524836) (lf 139103053766869) (lf 3473761) (lf 103366442524836)))) (node (node (node (lf 1597573) (lf 12819341499) (lf 69825364451415) (lf 3342701)) (node (lf 434181) (lf 581699) (lf 15906676941) (lf 10470015004)) (node (lf 1368103) (lf 1794243) (lf 3449251) (lf 15033172022)) (node (lf 11879702695) (lf 120960776315076) (lf 3506497) (lf 138553498501216))) (node (node (lf 2617319431) (lf 68723570745373) (lf 1013431976714764448) (lf 3391869)) (node (lf 1270064574820999186) (lf 117111747322053) (lf 130857723101360) (lf 1335382)) (node (lf 57727112241161) (lf 15906611405) (lf 3162395) (lf 15772155968)) (node (lf 11879702697) (lf 6376104027) (lf 3195211) (lf 11879702697))) (node (node (lf 79791760605864921497911300) (lf 139100905971885) (lf 15839568068) (lf 98965710602256)) (node (lf 15100813469) (lf 56630687948871) (lf 8523833403) (lf 11274838056)) (node (lf 483375) (lf 13893165199) (lf 3162411) (lf 16912449603)) (node (lf 3557187603) (lf 53332555767837) (lf 3424599) (lf 3557187603))) (node (node (lf 10035389090457605750796) (lf 35738356260913) (lf 57731273498665) (lf 10940022812)) (node (lf 55528357437477) (lf 119311039013001) (lf 69826438225983) (lf 109963242962996)) (node (lf 11879686309) (lf 14027432081) (lf 3408183) (lf 14227914836)) (node (lf 34638307581975) (lf 139103322218709) (lf 3342691) (lf 34638307581975)))) (node (node (node (lf 1597587) (lf 35738222026805) (lf 15101321423) (lf 3309935)) (node (lf 10182981059645553131524) (lf 1630403) (lf 139104127590605) (lf 12080930868)) (node (lf 56628540153895) (lf 6241787981) (lf 3383707) (lf 1925174)) (node (lf 16040452263) (lf 120960776315076) (lf 3227973) (lf 15772450916))) (node (node (lf 4765048839) (lf 106115557187741) (lf 6913040483) (lf 3539325)) (node (lf 1286173) (lf 125908377247941) (lf 1007699) (lf 15302156388)) (node (lf 10920940888539839889416) (lf 5436465223) (lf 3178789) (lf 13423370312)) (node (lf 106114751766697) (lf 14967087323) (lf 3342667) (lf 106114751766697))) (node (node (lf 110512261177481) (lf 1564735) (lf 61029942616135) (lf 13087408144)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 68726792364093) (lf 11274993704)) (node (lf 1417379) (lf 53331750412361) (lf 3326251) (lf 116561655005256)) (node (lf 1482805) (lf 68725718556749) (lf 3359067) (lf 1482805))) (node (node (lf 7674566190327676371080) (lf 175926223028272) (lf 909419) (lf 105563585773596)) (node (lf 55528894341157) (lf 972891882211819656) (lf 1720444884026638398) (lf 125356405981236)) (node (lf 11611185293) (lf 8265082710607389065360) (lf 3522871) (lf 14228111444)) (node (lf 1396149973036613654) (lf 139103322218653) (lf 3457381) (lf 1396149973036613654)))) (node (node (node (lf 303109) (lf 35738221977645) (lf 1585320401457348688) (lf 3391859)) (node (lf 3691175943) (lf 55531042054213) (lf 69826438291503) (lf 12886237248)) (node (lf 88858040197222780681601030) (lf 5167947789) (lf 3522833) (lf 13087801408)) (node (lf 35737416622121) (lf 1540278906820018198) (lf 3342663) (lf 1925222))) (node (node (lf 2751537159) (lf 139100906021021) (lf 59930430971973) (lf 3441023)) (node (lf 121508719730829) (lf 8412670170696942895236) (lf 679987) (lf 1925283)) (node (lf 101716705222793) (lf 7449731143) (lf 3227943) (lf 1597526)) (node (lf 11879686289) (lf 1810525) (lf 3375445) (lf 11879686289))) (node (node (lf 112710479126669) (lf 69823350956087) (lf 61029808365607) (lf 123154966773776)) (node (lf 319523) (lf 40136939708425) (lf 14020088513050138345532) (lf 11275165736)) (node (lf 1532067) (lf 12396644407632502292496) (lf 3227955) (lf 13422608456)) (node (lf 103366442524836) (lf 105181121517887267174711324) (lf 3318163) (lf 103366442524836))) (node (node (lf 188435) (lf 7121298999747529801888) (lf 1958123) (lf 116558702215196)) (node (lf 88255274414894044026257412) (lf 12175328519692063703106) (lf 3195139) (lf 138550545711156)) (node (lf 1433647) (lf 6107619411) (lf 3178813) (lf 876630)) (node (lf 12416622761) (lf 139103053652125) (lf 3408231) (lf 12416622761))))) (node (node (node (node (lf 1106053) (lf 4094124083) (lf 53332690001999) (lf 3178861)) (node (lf 237573) (lf 869298094524989600) (lf 13429720636300764741676) (lf 10469859356)) (node (lf 6641602578041397330052) (lf 1695939) (lf 3326211) (lf 13422362678)) (node (lf 7449468967) (lf 6241820741) (lf 3408193) (lf 15033221216))) (node (node (lf 11074117765) (lf 68723839311901) (lf 123710025113761) (lf 3187075)) (node (lf 188425) (lf 97926090784102505085681668) (lf 15973843152) (lf 14227767331)) (node (lf 22542605918217) (lf 14832738501) (lf 3473689) (lf 125357211287616)) (node (lf 11215841098488869093392) (lf 14564368585) (lf 3490121) (lf 1032299))) (node (node (lf 4899086345) (lf 139101174472877) (lf 13134568224772871192612) (lf 9663963152)) (node (lf 999903581619568790) (lf 56630687899719) (lf 8389615707) (lf 98967321215016)) (node (lf 828759099802157192) (lf 16040730831) (lf 3457321) (lf 835651)) (node (lf 7084346957107568115856) (lf 68725718605853) (lf 3539285) (lf 7084346957107568115856))) (node (node (lf 11745239183) (lf 12953575611) (lf 13208364209916567142438) (lf 138548129792016)) (node (lf 1351717) (lf 12101532530700077023240) (lf 16980345020) (lf 105565196386356)) (node (lf 7315267629) (lf 123709085556937) (lf 3506485) (lf 14227783764)) (node (lf 34638307680295) (lf 121510733455517) (lf 3490145) (lf 34638307680295)))) (node (node (node (lf 1335431) (lf 12819325083) (lf 69825364418639) (lf 3211631)) (node (lf 696325) (lf 680003) (lf 15906676909) (lf 11274616867)) (node (lf 30239724216359) (lf 1925339) (lf 3482023) (lf 15301640246)) (node (lf 12819243183) (lf 14765719765) (lf 3522881) (lf 15033417824))) (node (node (lf 4764803079) (lf 95507501207548606221221916) (lf 1013431976714698912) (lf 3416479)) (node (lf 10537361555) (lf 125907840344261) (lf 15973613744) (lf 15033172003)) (node (lf 26940786647049) (lf 14832738445) (lf 3244315) (lf 138551351017536)) (node (lf 106114751783057) (lf 6241869907) (lf 3244363) (lf 106114751783057))) (node (node (lf 92918464454791) (lf 139100905971869) (lf 15839568036) (lf 9664118800)) (node (lf 12953329809) (lf 56630687883271) (lf 8255135803) (lf 13087604776)) (node (lf 876603) (lf 16040845519) (lf 3195179) (lf 16913031292)) (node (lf 3959873587) (lf 68725987057741) (lf 3473751) (lf 3959873587))) (node (node (lf 10035389090457605750792) (lf 1441187619047702576) (lf 57731273269289) (lf 92369446043676)) (node (lf 29139809902597) (lf 972891882211819716) (lf 1720444884832075870) (lf 116560312827956)) (node (lf 12685025453) (lf 15101206729) (lf 3424567) (lf 14227955796)) (node (lf 1396149973036711974) (lf 123709890928797) (lf 3375461) (lf 1396149973036711974)))) (node (node (node (lf 873787397950718084) (lf 35738222026781) (lf 1843297) (lf 3342703)) (node (lf 1237015) (lf 1613893) (lf 9298226494919463764140) (lf 442403)) (node (lf 56627600613383) (lf 7315529805) (lf 3178761) (lf 16912449590)) (node (lf 16040583343) (lf 52232641470535) (lf 3293509) (lf 138553766936676))) (node (node (lf 13355786375) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 6241624093) (lf 125908377182341) (lf 1007667) (lf 835619)) (node (lf 10920940892388331929608) (lf 6376005711) (lf 3309861) (lf 14227767363)) (node (lf 11879686313) (lf 14832853147) (lf 3211601) (lf 11879686313))) (node (node (lf 756683911430455428) (lf 35738356244535) (lf 61029942616103) (lf 109960827043856)) (node (lf 123705863938193) (lf 109964519030918) (lf 1711436586065690716) (lf 123156577386536)) (node (lf 1925293) (lf 53331750395977) (lf 3178801) (lf 13422477384)) (node (lf 3557187621) (lf 68725718556701) (lf 3178845) (lf 3557187621))) (node (node (lf 7674638256168252850316) (lf 175926223011888) (lf 876643) (lf 10469531676)) (node (lf 55528894275589) (lf 972891882211803272) (lf 14093884496544365527102) (lf 12080431156)) (node (lf 15906218149) (lf 5839167571) (lf 3391803) (lf 15033172054)) (node (lf 11437260579116744491030) (lf 139103053717709) (lf 3506533) (lf 11437260579116744491030)))) (node (node (node (lf 565253) (lf 35738221977629) (lf 193520556818512) (lf 3506547)) (node (lf 5838659591) (lf 46734143692805) (lf 13503516619794991923246) (lf 1335363)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 3277077) (lf 109964048269376)) (node (lf 35737416622097) (lf 1540282755446259734) (lf 3375433) (lf 16912449638))) (node (node (lf 4899020807) (lf 106115557138605) (lf 59930162274341) (lf 3473791)) (node (lf 846764701413228684) (lf 8412670172895966150788) (lf 1666398938913718322) (lf 16912449571)) (node (lf 828759099802173604) (lf 7449862223) (lf 3309863) (lf 15033172035)) (node (lf 106114751733905) (lf 53332555817045) (lf 3391829) (lf 106114751733905))) (node (node (lf 918828891648401540) (lf 69823350956079) (lf 61029808136231) (lf 125353990062096)) (node (lf 417827) (lf 57729796874249) (lf 1711436585126035516) (lf 15771959336)) (node (lf 1925307) (lf 123709085573321) (lf 3277107) (lf 13422649416)) (node (lf 12617973941) (lf 123709890978005) (lf 3375457) (lf 12617973941))) (node (node (lf 1812127763) (lf 869299194305118384) (lf 1941613) (lf 10469687324)) (node (lf 99517413531813) (lf 1695949) (lf 3227907) (lf 12080627764)) (node (lf 3288719399) (lf 5839151123) (lf 3244349) (lf 1925206)) (node (lf 12953526441) (lf 9298167940976811278492) (lf 3424615) (lf 12953526441))))) (node (node (node (node (lf 1204357) (lf 4228341811) (lf 69825498701911) (lf 3244397)) (node (lf 434205) (lf 1597507) (lf 13429788191944845393964) (lf 15771861020)) (node (lf 8412490009117514285188) (lf 1794255) (lf 3350935) (lf 14227767350)) (node (lf 4228243471) (lf 1531274456545771588) (lf 3440961) (lf 15033262176))) (node (node (lf 13221601413) (lf 68723570810925) (lf 123709890961569) (lf 3219847)) (node (lf 18790662152) (lf 97926681079912863791333380) (lf 15973843120) (lf 14228414548)) (node (lf 57727112241189) (lf 15906480325) (lf 3490073) (lf 12885737536)) (node (lf 11215908654132681342992) (lf 15101272265) (lf 3539273) (lf 1925246))) (node (node (lf 40134926016521) (lf 139101174472861) (lf 13134568226422339960868) (lf 10939924496)) (node (lf 10805813393) (lf 47833655336967) (lf 8389615675) (lf 11274731560)) (node (lf 385069) (lf 14966972615) (lf 3506473) (lf 1597542)) (node (lf 3691421747) (lf 53332555767885) (lf 3359063) (lf 3691421747))) (node (node (lf 13892722831) (lf 12953575599) (lf 13208364209366475784230) (lf 9664708624)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 139104060407996) (lf 12080144436)) (node (lf 7315234853) (lf 15101206733) (lf 3522869) (lf 123159530176596)) (node (lf 34638307680279) (lf 139103053766813) (lf 3514795) (lf 34638307680279)))) (node (node (node (lf 1597575) (lf 104466222637210) (lf 12913153249393756520526) (lf 3244399)) (node (lf 696373) (lf 811075) (lf 16980484301) (lf 11275624488)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 3514795) (lf 835638)) (node (lf 16040468655) (lf 14497259716) (lf 3547567) (lf 15301656676))) (node (node (lf 2617434119) (lf 95509714816837451367415836) (lf 1013431976446263456) (lf 3441021)) (node (lf 12550643867) (lf 125908377215173) (lf 15839396016) (lf 15033720928)) (node (lf 57727649128457) (lf 15906480269) (lf 3293467) (lf 12885934144)) (node (lf 12953460911) (lf 6376087635) (lf 3260747) (lf 12953460911))) (node (node (lf 110512261111943) (lf 139100905906333) (lf 15369535652) (lf 105562780467216)) (node (lf 15100813457) (lf 98530627489893313900199942) (lf 2072701) (lf 109962437656616)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 3244331) (lf 1032259)) (node (lf 3691405331) (lf 53332555702301) (lf 3490135) (lf 3691405331))) (node (node (lf 10035389090457605734408) (lf 1441187619047702576) (lf 57731139051561) (lf 98966515908636)) (node (lf 55528894308389) (lf 936859236700815496) (lf 1720444884832075838) (lf 12080300084)) (node (lf 15906250925) (lf 14027399313) (lf 3473719) (lf 15772319828)) (node (lf 1396149973036711958) (lf 139103322218701) (lf 3391845) (lf 1396149973036711958)))) (node (node (node (lf 73733) (lf 68723839311931) (lf 1585320401457348688) (lf 3482023)) (node (lf 3691175955) (lf 46734412161093) (lf 1957999) (lf 1335350)) (node (lf 56628540203047) (lf 6241755205) (lf 3293455) (lf 1032246)) (node (lf 8781505959783715618958) (lf 1540282755446358086) (lf 3342661) (lf 15301853284))) (node (node (lf 1122313) (lf 103916399665309) (lf 1876069) (lf 3383707)) (node (lf 121506840682651) (lf 7822338331541218279556) (lf 811091) (lf 1335398)) (node (lf 10920940892388331913224) (lf 7449747535) (lf 3326245) (lf 14228676692)) (node (lf 106114751766673) (lf 14967070875) (lf 3342673) (lf 106114751766673))) (node (node (lf 86321394720901) (lf 69823350956091) (lf 57731273252903) (lf 116557896908816)) (node (lf 123708011454621) (lf 113263053914246) (lf 1711436586065690684) (lf 125355600674856)) (node (lf 1433763) (lf 53331750395921) (lf 3211569) (lf 123158724870216)) (node (lf 1387141674136125476) (lf 68725718491165) (lf 3277149) (lf 1387141674136125476))) (node (node (lf 7674638256168252850312) (lf 106115691389105) (lf 1007723) (lf 13087506460)) (node (lf 88253503491431971867082756) (lf 745549) (lf 3162371) (lf 12080472116)) (node (lf 15906349229) (lf 6107603027) (lf 3440955) (lf 15301640278)) (node (lf 106115288703145) (lf 121510330736797) (lf 3539301) (lf 106115288703145)))) (node (node (node (lf 4630814725) (lf 68723839311925) (lf 193520556802128) (lf 3539315)) (node (lf 5838921751) (lf 55530236715013) (lf 13503584176538449985582) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 3375385) (lf 116561118134336)) (node (lf 35737416605737) (lf 12617996332616565440534) (lf 3408201) (lf 1032294))) (node (node (lf 2751537157) (lf 106115557138589) (lf 13134568226422340206660) (lf 3506559)) (node (lf 990895282853224602) (lf 1630279) (lf 1777849) (lf 16912769148)) (node (lf 792726454291169416) (lf 7449731087) (lf 3375401) (lf 15033983072)) (node (lf 12953460905) (lf 68725987057755) (lf 3424597) (lf 12953460905))) (node (node (lf 1171471) (lf 69823216705591) (lf 13208364209916567371846) (lf 9664512016)) (node (lf 811043) (lf 12101532530700077023300) (lf 139104127525053) (lf 138549740404776)) (node (lf 1053944579064430754) (lf 14027448521) (lf 3375413) (lf 15772221512)) (node (lf 12349513892) (lf 139103322218715) (lf 3408225) (lf 12349513892))) (node (node (lf 237587) (lf 869299194305118368) (lf 68726792429645) (lf 123155772080156)) (node (lf 125905692598437) (lf 1679555) (lf 3252619) (lf 12885426230)) (node (lf 4228259887) (lf 6107586579) (lf 3309887) (lf 16912449622)) (node (lf 105565532881064) (lf 1826911) (lf 3457383) (lf 105565532881064))))) (node (node (node (node (lf 1335429) (lf 94905178124558541550665754) (lf 69825498701903) (lf 3309933)) (node (lf 696349) (lf 565315) (lf 16980484325) (lf 138548935098396)) (node (lf 8412526040113556504708) (lf 1925327) (lf 3416479) (lf 704566)) (node (lf 7449600047) (lf 121510599237829) (lf 3473729) (lf 15772418144))) (node (node (lf 13221798021) (lf 68723570810909) (lf 1013431976714764496) (lf 3375485)) (node (lf 1270046982634954770) (lf 97926681115943859833552900) (lf 130857723101360) (lf 704547)) (node (lf 57727649128487) (lf 13758931085) (lf 3522841) (lf 12885778496)) (node (lf 106114751783081) (lf 123159866671304) (lf 3162443) (lf 16912466044))) (node (node (lf 4899282953) (lf 103915996946589) (lf 130307497435301) (lf 92368640737296)) (node (lf 12953329821) (lf 56629748359175) (lf 8523833435) (lf 105564391079976)) (node (lf 483373) (lf 16040714439) (lf 3522857) (lf 1925187)) (node (lf 3959857203) (lf 68725987057749) (lf 3408215) (lf 3959857203))) (node (node (lf 44533509398537) (lf 1581121) (lf 57731273498697) (lf 10469269532)) (node (lf 24741763391493) (lf 119311039013061) (lf 139104060407996) (lf 13087703092)) (node (lf 7315365933) (lf 123709085556881) (lf 3359031) (lf 125358553464916)) (node (lf 30239992635415) (lf 123709890928845) (lf 3539297) (lf 30239992635415)))) (node (node (node (lf 1335443) (lf 1548349) (lf 15101321435) (lf 3285391)) (node (lf 5704687645) (lf 1614019) (lf 16980484269) (lf 12080021539)) (node (lf 30239321546759) (lf 5436448837) (lf 3547567) (lf 876598)) (node (lf 12819226791) (lf 14765695172) (lf 3178821) (lf 15301697636))) (node (node (lf 4764917767) (lf 106115557187765) (lf 1013430876934635680) (lf 3506557)) (node (lf 14698127515) (lf 117111478853765) (lf 1007715) (lf 15301640227)) (node (lf 10920940892388331929636) (lf 1695823) (lf 3326235) (lf 13422362691)) (node (lf 11879702673) (lf 104576584825608357357961242) (lf 3293515) (lf 11879702673))) (node (node (lf 110510650499205) (lf 9298023808194401632412) (lf 129757741613220) (lf 9664225296)) (node (lf 15101075617) (lf 98531217785703672605851654) (lf 68727732019293) (lf 116559507521576)) (node (lf 1433773) (lf 1712209) (lf 3309867) (lf 1597566)) (node (lf 92484965266054652776169490) (lf 68725987057693) (lf 3539287) (lf 92484965266054652776169490))) (node (node (lf 97317584773257) (lf 175926223028284) (lf 893035) (lf 10469425180)) (node (lf 55528088969221) (lf 972888033719779464) (lf 1720444884831944766) (lf 123157382692916)) (node (lf 12684992677) (lf 15101206673) (lf 3506487) (lf 138552693194836)) (node (lf 1396146124410372118) (lf 123709890863261) (lf 3424613) (lf 1396146124410372118)))) (node (node (node (lf 4630585349) (lf 68723570860085) (lf 193520556818524) (lf 3359091)) (node (lf 5838659603) (lf 55530505183301) (lf 69826438291535) (lf 12885426211)) (node (lf 56628540137479) (lf 7315497029) (lf 3457297) (lf 12885450816)) (node (lf 1450033) (lf 1540282755446358038) (lf 3227975) (lf 876646))) (node (node (lf 1140924423) (lf 139100906021045) (lf 55531981545509) (lf 3408255)) (node (lf 121506572230797) (lf 8412634141899923931268) (lf 811059) (lf 1335403)) (node (lf 101716168319113) (lf 6375989319) (lf 3211559) (lf 704579)) (node (lf 12953460909) (lf 122060556427418) (lf 3342675) (lf 12953460909))) (node (node (lf 95118293082253) (lf 35738356211759) (lf 61029808365639) (lf 9664380944)) (node (lf 303139) (lf 1646665) (lf 1711436586065559612) (lf 11275124776)) (node (lf 1925295) (lf 53331750363153) (lf 3309873) (lf 125357748158536)) (node (lf 103916265447589) (lf 105181121531399715726917660) (lf 3211615) (lf 103916265447589))) (node (node (lf 7674638256168252833928) (lf 106115557171361) (lf 1941739) (lf 109961632350236)) (node (lf 88255274378863047984037892) (lf 745551) (lf 3187075) (lf 15772057652)) (node (lf 15906218125) (lf 5704933395) (lf 3522875) (lf 835670)) (node (lf 12953526453) (lf 139103053717661) (lf 3359079) (lf 12953526453)))) (node (node (node (lf 11074084997) (lf 35738221912093) (lf 123710025212065) (lf 3252619)) (node (lf 47832446984211) (lf 55531042086981) (lf 16040714415) (lf 13422362659)) (node (lf 1384489) (lf 14832771277) (lf 3408153) (lf 12885606464)) (node (lf 35737416605713) (lf 123709622493385) (lf 3424585) (lf 16912449643))) (node (node (lf 4899020805) (lf 139101174472885) (lf 13134568226422340206628) (lf 3539327)) (node (lf 990895282853224588) (lf 47834058006599) (lf 1769656) (lf 1032227)) (node (lf 828755251310133384) (lf 14027448519) (lf 3408169) (lf 15301640259)) (node (lf 11879653521) (lf 53332555816989) (lf 3473749) (lf 11879653521))) (node (node (lf 1216014783430647814) (lf 69823216672815) (lf 13208364209916567371814) (lf 9664552976)) (node (lf 1351843) (lf 12101424440460528091144) (lf 16980476124) (lf 11275321384)) (node (lf 3288703013) (lf 15101206735) (lf 3391797) (lf 138551887888456)) (node (lf 12617949348) (lf 123709890977949) (lf 3440993) (lf 12617949348))) (node (node (lf 434195) (lf 869299194305052832) (lf 68726792429613) (lf 125354795368476)) (node (lf 99517145063557) (lf 1794253) (lf 3260675) (lf 548918)) (node (lf 7449485359) (lf 102157552558725185994768402) (lf 3350935) (lf 1032278)) (node (lf 1531963) (lf 53332690034775) (lf 3506535) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe523d4c2c30729 0x177a3d5c2c90806 0x7823d6c5210c42 0x130427747af81fe) (w 0x1ece1b983968f63 0x1ed626984b10709 0x17b23dbc4b109dd 0x17141cd47b98c56)) (q (w 0x1eee052851d0a22 0x166c3dec6350b89 0x118425b81ee8f7f 0x142c28685fd0ade) (w 0x4441cd85cb0b9a 0x159a285c2c308d6 0x1f0e28e87c18c6a 0x17743e2c62b0c51))) (q (q (w 0x105c3e4c4d30f8f 0x1f3623e83cb0f97 0x1f3e01c803d0001 0x53412f810b03d5) (w 0x13f4298854d01ee 0x427a84fb09ee 0xe5c3de851c8fa3 0x7b23e9c043014a)) (q (w 0x18e42b784ef0966 0x17242e685090a1a 0x1044207830c8fab 0x1f6625c83968faf) (w 0xe323edc6350c65 0x137c37c47dd855e 0x1be424386f08fbf 0x1dbc24387668fc3)))) (q (q (q (w 0x1e24067872a8fc7 0x98c132815c8fcb 0x1ba41d186ea84c7 0x1c6c1d1871c8fcf) (w 0x1fae31a85b88fd3 0x18ac2c147ed8b8a 0x1fc631285a88fdf 0x176a3f9c36b084d)) (q (w 0x1fde31987f58c6a 0x185c25d47f98836 0x7e425f46178a22 0x1ff630a85ca8ff7) (w 0x1f042ae47ff8bfa 0x200e31585ba9003 0x178a3fac7f50b89 0x20162c485e38bca))) (q (q (w 0x9ac403c7ef0abd 0x202e31085bc9013 0x135a406c4b109d5 0xaa41c4480f8c5e) (w 0x4043c8815c8553 0x13ba408c0df01f6 0x18d42c0481384b2 0x205e1b582f0902b)) (q (w 0x57240cc7c10b01 0x6f4141481b8362 0x207e2b381ea903b 0x139a410c36b085d) (w 0x20641384823890e 0x209e0808142904b 0xbe42a785d90b5d 0x3ec0f04829829a))))) (q (q (q (q (w 0x20b611f84e29057 0x1542417c20f09c5 0xe522a8c14d0a0a 0x12dc22048318f6e) (w 0x20d612584e29067 0x57241bc3f70715 0x18ac2af483982d2 0xfe424684e69077)) (q (w 0x17c430a85be907b 0x210612581da907f 0x170240ac8150c65 0x6f40a145c18bca) (w 0x211631a85f69087 0x131c27748478bd6 0x211e42384609093 0x10a22a7c54f0299))) (q (q (w 0xfc441a484b8766 0x213e1a384a0909b 0xc32428c3250945 0x10bc1a283b10646) (w 0x1edc1cb4853885a 0x215e0de814090ab 0x7ba42cc81904dd 0x18b242dc5110ace)) (q (w 0xf3c26b485d8c42 0x21861fa82a890bf 0x9ba431c25903d5 0x21640f548658b02) (w 0x1fbc314486784b2 0x1612434c26f0fdf 0x1132435c5410c42 0x1fc4305486d855a)))) (q (q (q (w 0x20c2437c49b05f2 0x142428686390b9a 0x10140f5856b0ade 0x18842e4450d84b2) (w 0xe54418c6390b93 0x12cc25c881310e3 0x167a286c4050a1a 0x21ce2ef859f8c42)) (q (w 0x21de20d887585c6 0x15ae31c86210ad5 0x13ea43cc4ef03d6 0x42a6887b8c3e) (w 0x926124815c90fb 0x9222a0c6210a81 0x21ec2d54249846e 0x105243dc2f90002))) (q (q (w 0x1f1c26b47c98f92 0x752440c41d10ff 0x187c2d54883838a 0x221e2028394910b) (w 0x22262dd862b0b39 0x572445c1c503d5 0x1102126c239049a 0x1fdc277488d81da)) (q (w 0x140e2828502911f 0x17b41c284b50879 0x1122282c5070b76 0x17942e645ed8526) (w 0x4ba449c56f1123 0x176c20b489581da 0xe5444bc5c50a22 0x226e1e383731133)))))) (q (q (q (q (q (w 0x135a44ec34f0955 0x1f1c20e489f8982 0x228631384d68f8f 0x228e20b880504dd) (w 0x9fa452c4b90709 0xdcc1ca48a7841e 0x21a643484d69153 0x105a403c80704dd)) (q (w 0x5b4251487f90fe 0x5b625184930956 0x7ba455c7ef09a9 0x7141cd88ad9126) (w 0x21433848af813a 0x168e2f285a29163 0x19e2293c50f0a4d 0x90413148b3810a))) (q (q (w 0x22d606382830502 0x19b245bc2990709 0x202c31648b9810e 0x13f427d80009017) (w 0x207e288881e9177 0x128a1b8c3710945 0x22fe16e88bd869e 0x129425583210925)) (q (w 0x230e23682e09183 0x29244dc4051135 0x22940f548c58082 0x144428485670b7a) (w 0x230a284c6270c5a 0xa6437845bd808e 0xc5c26948a58dd2 0x151e28785469187)))) (q (q (q (w 0xb7a2b8c50f0ae1 0x1592463c41d10e6 0x21f40a6450f8a1e 0x21f6439841c8acb) (w 0x1b0a463c357118d 0x15340a648c9811a 0x232e25b81ea8a9b 0xbe2466c04705c1)) (q (w 0x8bc0ae45ab8b56 0x91c11a815c919f 0xe1425884d6848f 0x141e28385bb0c52) (w 0x16ee20e887305b9 0xeda314c08d0df1 0x121c22548d1815e 0x157c315851e91a7))) (q (q (w 0x235604386708abf 0x19da46bc5470261 0x1ee429f48d9810e 0x23760b781da91b7) (w 0x237e12c882510c5 0x148c2d0c6150b41 0x22e604688b891c3 0x218c471c4b31025)) (q (w 0x144628885670c66 0x9c22b3c41b0bb6 0x10c32348e58b0a 0x13ec3e748e7808e) (w 0x21c33748e989fa 0x23b625984ee91d7 0x2477c7c30149 0x29227ac4f709ea))))) (q (q (q (q (w 0x18542a144f78a3a 0xe62478c5230a87 0x2740e288f3915a 0x23de111826e91eb) (w 0x447cc0990149 0x13ee27e84fb0f9e 0x161427ec6210a41 0x101444b88868a43)) (q (w 0x23ee1dc838a8f9f 0x23f61cc84b903dd 0x148613985210149 0x21a247fc0470149) (w 0x4c2434c4c104b2 0x135a480c0ed08da 0x160c13749038966 0x14a63118528920b))) (q (q (w 0x241e1cd87f50835 0x2402470c8e10149 0x101436f4909808e 0x18d429e490b8da2) (w 0x201e40381d4921b 0x175e17c87f10bad 0xe623f8c1a104e5 0x7ce0f988939126)) (q (w 0x7c2467c23b119d 0x1dc240cc2711032 0xc94225490f811a 0xfac3444911889a) (w 0x245611182729227 0x4ca48bc6350bd5 0x12d422e4919808e 0x6ac467491b8732)))) (q (q (q (w 0x18e248ec28104fa 0x2224172491f8c42 0x217642e85ee9113 0x572490c90d0b89) (w 0xa0a491c2310482 0x1ffc1cc4925836e 0x125c24c8828924f 0x24ae25a84609253)) (q (w 0x12fa496c36b05e5 0x1efc170492f874a 0x17942ff84609263 0xe640f985cd096e) (w 0x249611d89248b9b 0xd8e1f68363085d 0x10f22f7c6210bdd 0x11ec270483f907e))) (q (q (w 0x247e48f85fa9267 0x1f5a319c7eb0c65 0x98a3ebc6e70dee 0x1fae13e8283036e) (w 0x10b249ac6150bf9 0xfbc217493786be 0x17de48685f69273 0x2436222885d09b1)) (q (w 0xa022f8c6150be1 0x8ec46782630312 0xa0c0da82629277 0x18c0ca41b584fa) (w 0x233c49d82630356 0xe620d5c1b50476 0xaf4230493b9256 0x836056820c927b))))))) (q (q (q (q (q (q (w 0x1dda49fc48709c1 0x17124a0c76906e6 0xe6422085c5922e 0x245e21882c30532) (w 0x12aa41cc18b1071 0x140c000494386d6 0x251616185cc8a07 0x7724a3c43108bd)) (q (w 0x121c22748dd91ba 0x162e2c6858a889f 0x2526161843108c1 0x17f62fe87fd0f65) (w 0x1ff606782630501 0xe2a2fdc6210bf5 0xaac224462187d2 0x8cc0ae44898912))) (q (q (w 0x1efc171494b8486 0x253e26084ec929b 0x254638982230cdd 0x254e3cd82230d01) (w 0x25563af82230ced 0xa9417c88850b21 0x255e11f81da910b 0x37c01181710209)) (q (w 0x5c623c84a08047 0xaea16ac29105a9 0xa3c15a42bb851e 0xade14782b6856b) (w 0xb4a15cc28f0571 0x11dc24942918522 0x41606f810485a7 0x41a081c0df0205)))) (q (q (q (w 0x11e4427410781be 0x128606f88388927 0x120a242c46f0909 0x36408c448388de) (w 0x47606c811c8233 0x73a08dc0d90235 0xa2c1bf41cf81b6 0xa9e14382a686ff)) (q (w 0xb32152c2870549 0xa2416842cd8512 0xb3e14482ce85a3 0x127207ac0d701e9) (w 0xa1c151449d88e2 0x126e238849a8547 0x3da219c4730865 0x35c07c40f781ae))) (q (q (w 0x20e6233894881f3 0x6d2427c28f10a5 0x11c449441b58196 0x6ae06581aa90a7) (w 0x23e8c0d70fa1 0x13e400045018a02 0x627f800089f3 0x53227fc5490299)) (q (w 0x15640e7414d8a96 0x73e2ad81ce8a93 0x81a2a5c573040d 0x15dc10345598aea) (w 0x156e2d382f8840f 0xbe22b9c5a905f1 0x16bc17c45758b5a 0xbe62d882f88aef))))) (q (q (q (q (w 0xeba1bfc5b706fd 0x17a421943af8ba2 0x169e30c84ba8867 0x12ea2d4c61d0975) (w 0x18d41d744bb8c36 0x152e315854a875f 0x145a2d3c62b0b4d 0x179429245178c2a)) (q (w 0x14662c685188a4b 0x13fa103c58d040d 0x188c2ad44ff8c46 0x13e631284f88ab7) (w 0x15ca0a6c6250299 0x187c29c45738c4a 0x163630f85908a73 0x15222c8c61f0b2d))) (q (q (w 0x183c00045498c3e 0x15d630785748003 0x14b228ac5d90a29 0x17642c9452d8bb2) (w 0x14062ec85008b27 0x14d22bbc5d90aed 0x15fc29745358afe 0xc0e18180128a5f)) (q (w 0x4a147c28f0025 0xbf40094285850a 0xc26184801285fb 0x4a2bfc6cb0025) (w 0x1cc400945978e82 0x16be39a80128b5b 0x4a2d8c7190025 0x1d3c00945b78e96)))) (q (q (q (w 0x176639c80128ba3 0x4a2f2c7010025 0x1cf400945e98e8a 0x185637380128c1f) (w 0x4a30cc6510025 0x4418640138cea 0x186e34e830c8023 0xc32004c0090619)) (q (w 0x1ae430d400d801a 0xa1634d8284861b 0x15fa219c0dd0865 0x1ac42cb457f8d1a) (w 0x16b635085ac8b2f 0x16c22d7c6a50b5d 0x1af42db45b18d32 0x174636085d08b6f))) (q (q (w 0x17922ecc6a90bb1 0x1ad42f445e58d2a 0x183e356860e8bd3 0x186230ac6910c29) (w 0x19a400946198c8a 0x186e23389168027 0x1876076883303a9 0x187e1b582ad05e5)) (q (w 0x187641d87b90c39 0x18fc311c57103d9 0x18ae08081dc8c4b 0x11bc0b183171051) (w 0x1bca31ac43f0882 0x22ea322c6e90586 0xe5c1cd837b058a 0x1e5414c87608ca3)))))) (q (q (q (q (q (w 0x874111866c8ceb 0x1ac63ea87b28d3b 0xe3a35cc3f709cd 0x163c15146cb8526) (w 0xddc1ba887a8dcf 0x1c6643e82e48e03 0x12d40f080e30881 0x1cc640187b9070a)) (q (w 0x1cd608681130ac9 0x212239cc0951175 0x1ec054473d8802 0x2a6088894680f7) (w 0x1d0605281e90265 0x3bc3a2c1cb0ac9 0x4ba3a5c13103d6 0x1d023a7c0d901ae))) (q (q (w 0x140a3a0c5470a4e 0x29404580810132 0xf401c85029067 0x20ce04088331093) (w 0x1cf443ec7f7082d 0x7b248bc3bb0802 0x154428181cb012a 0x3bc074810f0216)) (q (w 0x7b2494c1350266 0x256604a8949839a 0x21264ac88491251 0xeec494c401082d) (w 0x79c21b85a68777 0x79e05281350266 0x146a21bc4b903d9 0x24404c851b8002)))) (q (q (q (w 0x29409a89590032 0x151c29385710e82 0x24a61df892892b7 0x95c3a088e90a99) (w 0x9cc10f827104a6 0x1f42a3874f0b16 0x23a608884608e83 0x21224aec84905f1)) (q (w 0xaa24afc5710a8e 0x1f4280496187e6 0x259631d84ea92c7 0x16c24b3c3e10715) (w 0x25a6004800d0022 0x25ae023829905c9 0x17424b6c10f03dd 0x25be3d28009001a))) (q (q (w 0x13e02a804f00ed 0x107202ac0990e71 0x13543cf4739878e 0x8aa4b8c46f08ea) (w 0x9415b422b8af2 0x9605f838f064e 0x135a193c47509a5 0x5fc2764579898a)) (q (w 0xa1c1c2497382fa 0x180c24249758516 0x154a4bbc46f0ab6 0x11124bcc1a509fe) (w 0x58c242497b8036 0xa8c281859492fb 0x15324bfc2870036 0x7c2102c2050a92))))) (q (q (q (q (w 0x4c22a4c17d02f6 0x11bc193498181de 0x36406b8130864f 0x26160b084da9307) (w 0x2422bcc2150af1 0xbc23040918a36 0x5fc0bd89468a37 0x262619d845c930f)) (q (w 0x1e4281498b866e 0x4ae09580ef014a 0x263611f823d0d0d 0x25f2016c02d0a35) (w 0x10c421e451b8626 0x25ee077897a931f 0x13aa4c8c3510b55 0x13ba4c9c47508e2))) (q (q (w 0x10f24cac2550992 0xc6c21e4997896e 0x266e23d84de9333 0x101c20d833509d5) (w 0x267e12a826e933b 0xa3a4d0c35105c5 0xe447c49a3804e 0x269600c813091f3)) (q (w 0x24008800d0b2d 0x26160b18984934f 0x26724d4c5430265 0x37c4d149ab895e) (w 0x25a639489689347 0x14124d6c0e30889 0x192a282c30f0626 0x183424d49af8382)))) (q (q (q (w 0x26c620384ee8c1b 0x26ce23784730879 0xfea4dac4c909d9 0xaea4dbc38d0646) (w 0xd8403949b9809e 0x181c24149bb80ca 0x184c24d49bd8aee 0x27061108564937f)) (q (w 0x134c20e83131051 0x13041e38221133a 0x1eb405249c38776 0x267e10a899e938b) (w 0x271e0cc819d0a9d 0x17624e4c8350cf5 0x1dec0088009001a 0x106c43982e49397))) (q (q (w 0x16043ed84ee90e7 0x15e43f7899e939b 0x9c44358132939f 0x15344c088ba93a3) (w 0x294129809503d2 0x149c2a3826f11f2 0x260626b86310b16 0x274e085825713a1)) (q (w 0x256447c897b1175 0x18b42b885270bde 0x20a423e84d30c62 0x17be0cc819d0a9a) (w 0x134c424847d05f1 0x16143e087c50a82 0x17bc13885810b06 0x96426084070802)))))))) (q (q (q (q (q (q (q (w 0x21f440945ef939e 0x162c13748498bde 0x21d643a841c92f7 0x84c4e6c9cd04dd) (w 0x174c12a84c907b2 0x20a21ecc55b1052 0xdd41c245d3932a 0x16ac4ac84fa932b)) (q (w 0xa7414b85710a4e 0x11b420e87190bce 0x149c41944fb808e 0x174c17c83d90c7e) (w 0x25721ecc19d0332 0x13c22e9c7c10a82 0x2054278495d8fb6 0x238c0f649d584e2))) (q (q (w 0xb92471c7c10fb6 0x924ebc5230b42 0xb82012c23d018e 0x236c09849d9853a) (w 0x276e21881110882 0xb424eec2e105a2 0x2114054859111f2 0x176c27485ab0a4e)) (q (w 0x107427d82970bce 0x11c23688750e32 0x4c227dc401080e 0x44409849df8bee) (w 0x278e47781f093c3 0xc3c269885d0879 0x277c23049e588fa 0x26428182cd01de)))) (q (q (q (w 0x277e0888431012a 0x21140f884e90151 0x444052851d0f82 0xbe42c889de93cf) (w 0x32c13f49df8b56 0xce423049e98382 0x44421884690152 0x12ac24a84ea93d7)) (q (w 0xaec01381de93db 0x11842cc82cc93df 0x149c422883313d6 0x44421885e70bb6) (w 0xb3429388f8859b 0x125427949f18bce 0x24f6422893c93e7 0xe2c1c68323056d))) (q (q (w 0xfec062807093eb 0x1c6182806506c2 0x1f141c2843909a5 0x237c2c184b91006) (w 0x964096812904e2 0x21f43d841298982 0x96409485ef025b 0x1f0c4ac4129878e)) (q (w 0xbe445d8833060b 0x11fc48643fb8b56 0x21fa2f7c0e90442 0x2415b47c38982) (w 0x21f62b886009067 0x22ac137490d83d6 0x101c20085769157 0x23e4095813093ef))))) (q (q (q (q (w 0x4ae293854712be 0x16aa4e9c19913a5 0x79a4fcc4070802 0x72c2938547138e) (w 0x21e431f86370972 0xd442d584c70e7a 0x15428089f90ace 0x254236829d052e)) (q (w 0x79e12c89e30132 0x15c42a3819d0e95 0xb941e685a512b6 0x11b44e9835309f6) (w 0x9644f18099012a 0x16944ee42e583ce 0x164402a812b01de 0x100417289f905f2))) (q (q (w 0x278c04c846d080e 0x1d2a095c1e704b2 0x151c3dc844101d2 0x18fc31b84b70ae2) (w 0x20a2172c4ef10f2 0x131c43388df02c2 0xd4c17284b30992 0x79c095856706a2)) (q (w 0x9644f180950132 0x292095c46d13a6 0x79e02a88bb060a 0x257c3ed89b5138d) (w 0xb442de85a50b36 0xbe430885910936 0x96423689f713f2 0xfea172c401080e)))) (q (q (q (w 0xfea182c2a1053e 0x1424269808b08fa 0x26418283c70982 0x17ba24dc91713c6) (w 0x140c2a782f90986 0xd4c040808b0a02 0x11b41e3871906a2 0x13144c045098532)) (q (w 0x274c1e38509042a 0x146c4b5456788da 0x15b43dc85a1087a 0x15340e581eb0ad2) (w 0x276c07781e70c0a 0x26414c846d0862 0x207c29e451b93c6 0x153409981cb0bdf))) (q (q (w 0x3bc0f380e90a36 0x26414c846d13b6 0x21ac135451b93c6 0x5240cc822d0266) (w 0x3a40f3857b0a36 0xa6423689db01de 0x11020a4c9e30132 0x35c06e898311b6)) (q (w 0x14240a3856683cf 0x51e236829903ce 0xb94439835107b1 0x11b414c81e7078a) (w 0x22c1fd422d828e 0x245c38c835106a6 0x16141a885d284d7 0xb9413888730b02)))))) (q (q (q (q (q (w 0x245c13583c5045a 0x79e236829903ce 0x8b63d2801112dd 0x13c2135c95d0bb5) (w 0x201420b42e58c7e 0xfee125883c87b3 0x142609988f10149 0x51c0f381110291)) (q (w 0x278a0a3c259010e 0x51e0a38099021e 0x233a0a4c3b9082d 0x6d40d5891d0326) (w 0xf1c20b41ab8196 0x146e1aa841c83cf 0x2644ef82cd078a 0x105c203840113ce))) (q (q (w 0xf3c20b42cd93e2 0x6dc0d6815c8acf 0x15ee06f81d8836f 0x174e26084fb0f91) (w 0x194a308c3c70e25 0x1d2e350875d0356 0x1a943b681ab0ca9 0x201626088488f93)) (q (w 0x207e2c087c103d9 0x238a424c7ef04e5 0x13f4472487384b2 0x278c052812711b7) (w 0xf1c12c8129100a 0x238e1b682f0824f 0x2396178802105d5 0x9c2478c2bb05d5)))) (q (q (q (w 0x247612c88730b02 0x13924adc11113a1 0x24ca190c321063e 0x1fdc27544e5841e) (w 0x130427547f7882e 0x6bc03180729267 0x257612381da80e7 0x1a9c09581110eed)) (q (w 0x1dd402387790e6e 0x1c1c4e98259028e 0x1de439b86a703a2 0x1dd43a9846d008e) (w 0x1dda095c71f0efe 0x23ec402877508d2 0x1de439b86a70746 0x1c7c38387750256))) (q (q (w 0x271c0458500828f 0x270c085849a900b 0x1f142f189b1113e 0x16042c185890fb6) (w 0x25404c880504e2 0xf1c0938129139e 0x1d8a093c2590982 0x1a9c3bf8127028e)) (q (w 0x1c7c38387790e6e 0xe2a093c7750efa 0xf244e441298746 0x51e1dc81290ec6) (w 0xf2626e810503bd 0x1f7409484ad091e 0xbc224dc35d0746 0x180401a8461057a))))) (q (q (q (q (w 0x126c0cb874113a2 0xd7423484310222 0x272c33d82590eee 0xfcc1f083f70efe) (w 0x1cdc08f83a30252 0x77a24dc7750ef2 0x31402781050496 0x19ea027c48f06da)) (q (w 0x12b40278741810e 0x65c0d0865706da 0x49c24d8763023e 0x13e38f87070256) (w 0x12d446f81250885 0x141418983850972 0x22ec20389f9060a 0x22c47c8417083a))) (q (q (w 0x1ee427e85e312b2 0x16142c487c11006 0x13c13885810b06 0x1d8c3bf8259122e) (w 0x1cdc35381470936 0x4ac38f87750ef2 0x179a027c1270e0e 0x105c2e9843b11ae)) (q (w 0x19ea092c4fb0e32 0x4941dc83cf004a 0x104c3a983a706ae 0x1dd43bc87370d4e) (w 0xb32012c041009e 0xb5c1d18763078e 0x6ac32b8041004a 0x1dfc3bb84690222)))) (q (q (q (w 0x1aa43bd84bf0e0e 0x1dd43bc87370d4e 0x1df2012c04f03ee 0x13c0fb802512ae) (w 0x13e2cc82d0804b 0x10f2092c98704e1 0x1cca093c29708fa 0x262c20d412b92ea)) (q (w 0x17cc2e08384828f 0x279421e84b1059b 0x1ed2168c30f08fa 0x1f14401847d053e) (w 0x95c08a81ea860b 0x126e08b81ee8877 0x153c2a6850100aa 0xcd4198845c89f7))) (q (q (w 0x12720a3c1470a0b 0x67c13945d38c16 0x13fc3018482833f 0x201615681048e33) (w 0x106a46bc3a3097d 0xd5420c48df86ae 0x10441ad842c8833 0x257e2d38636922f)) (q (w 0xe424b7c34505a9 0x121c26f439187d2 0x262e01381049303 0x26c6448863d09d9) (w 0x21da4e1c47d09b1 0x12c41cb49c98586 0x105c3fa8396939f 0x21fc4e9c4b10feb))))))) (q (q (q (q (q (q (w 0x2016157880493b7 0xa9627a858f0549 0x1ea23e3c7c709b5 0xb0c1cd492b9256) (w 0x277e1fb84e293bb 0x223c20b49e5848a 0x25c04d8502911f 0x279e2d582f90ca2)) (q (w 0x27c61cd87ff08b9 0x246a4fdc7ff08c1 0x12b248dc7bd108a 0x247c27649fd86d6) (w 0x28061bc87f493ff 0x9ca501c3bd07fe 0x1d124c2c221130a 0x7c40f68959022a))) (q (q (w 0x28161b5842c8e8b 0x193a503c09d0731 0x282e0528a098086 0x7d440e4a0d81a6) (w 0x9f410584a0903b 0x214339420b8506 0x23439944a1815e 0x21c0578672941f)) (q (w 0x21a2509c7331423 0x21c3394a1587a6 0x5040dd864e942f 0x25d250cc0350086) (w 0x2343724a1b878e 0x1431582b6943b 0x29402386c8800b 0xd3c16f4a1f83f2)))) (q (q (q (w 0xa1c14480470856 0x288e1d287f29443 0x4a2512c7d50739 0x9643ea4a278766) (w 0xa245034a29880a 0x144d14a2b8516 0x1b240fc838f03ba 0x7c40e281110dca)) (q (w 0x281c2e7857103da 0x28443998a27013a 0xbfc145828904b2 0x6ac37240058766) (w 0x10143e980850c9e 0xe2c1d084bd0e76 0x1cbc04e80af0ce6 0xa2c3a3869b144e))) (q (q (w 0x1d0c00287170766 0xf4c4ba40058e9a 0x1cdc0028a1285ff 0x281c39b40058dfe) (w 0x25d61b7842a8fa7 0x71410e86171141 0xa12450c28d0516 0xd7c508c0110012)) (q (w 0x289e12284e69427 0x23a6146828911d1 0x782509c3651425 0x69c3fe420b8416) (w 0x1a6c105823b119e 0xab41c6420b8e8e 0x233e47288f08477 0x27444384050fa9))))) (q (q (q (q (w 0x1882478c28b0512 0xc840044a2d8742 0xbbe17982ef067e 0x138a190c24b1439) (w 0x10c463433f87e2 0x76a463c2870512 0x2143724a1d83ee 0x28c612c874c945f)) (q (w 0xa2c14487cf0e99 0x21c3994a338772 0xfc41f48a358ce6 0x1cdc2718a330e76) (w 0x28de2d385689467 0x9ba190c321142d 0x173c107858b1462 0x1cdc1458289140e))) (q (q (w 0x8fc51786729463 0x28cc5188717048a 0xc8c1c64a2f8dfe 0x6fc0a04a318716) (w 0x10c364864f1467 0x29401a8a1f008e 0xe8c4db838a9473 0x149c0848a390e5e)) (q (w 0xa2c50385cf013a 0x21437287370512 0x240c47949b78ce6 0x171c3e2809d136e) (w 0x1cdc144828b140e 0x1d24339873b079e 0x88c50e87169207 0x2143728903041e)))) (q (q (q (w 0x1c2481c6730e92 0x28c40048021016e 0xee4463864f0e8e 0xe34157872f0716) (w 0x1bfc0028a2f1206 0x4f2010c73b050a 0x9cc08480e3032e 0x71410e88f503aa)) (q (w 0x169c260874c80e3 0x281c2e3828d038a 0x2de39b82890516 0x231e05b8a1d0dc9) (w 0x231c11e80b70dc9 0x143c2c58070816f 0x173c29380a5006a 0x274144828b140e))) (q (q (w 0x50c0c4824680e3 0x287c07f87af027e 0x1b9234dc7470d36 0x1b2434d807180e2) (w 0x1c5c0528035008e 0x281c2e78527016e 0xe8c39b872f013a 0xa2c14482850042)) (q (w 0x1451789030e92 0x1bfc48180ab0dfe 0x23a2010ca2f000a 0x71437240b788d6) (w 0x207c137469b8b4e 0x16e43de8a2a918f 0x1d2439d8a1b1207 0x1cdc0108733145e)))))) (q (q (q (q (q (w 0x1d1c50940218dfe 0x284e2608812936f 0xff43a684c112be 0x28e60e2828d0516) (w 0x1a6a51dc1c50b4d 0x18ec509871703ee 0xa3414585f9126a 0x28e438b469b8982)) (q (w 0x1b240fc81fb0dca 0x1a6e1fe869b11d2 0x1b94364820b0e2d 0x18f40e288e91426) (w 0x172c44885a7126a 0x108439b83950b8e 0xa2c144869b097e 0x1d0c1fe84c1051a))) (q (q (w 0xee4506842a8d37 0x200c043812b0ce6 0x281c2e785c70a4e 0xe8439b8733013a) (w 0x12fc506c28b0512 0x21a251cc92f0e5e 0x1b940fb87170446 0x2d41dc8673010a)) (q (w 0x1cba05ac42d084e 0x28e405a83a5141a 0xe7234dc9b70d36 0x1434d4a0d813a) (w 0x28bc3a486ff0042 0xa2c14487d28d37 0xa2c1448a0c8fa7 0x224451cc737141b)))) (q (q (q (w 0xa3414581c50976 0x1b2251ec3fd0982 0x1d0c210846b0416 0x7dc49784bf0e5e) (w 0x224431e8a130e2e 0xff451e86e51472 0xa2c0e284ba8417 0x287a210c4c1051a)) (q (w 0xe9439b872f013a 0x28e44db80b49473 0x1b942e785270416 0x1b2251cc8910842) (w 0x7741428a2101fe 0xee433980ab0192 0x1ccc095872f05fe 0x28e425f83a1074a))) (q (q (w 0x172c2d085c71006 0x82c44884210dca 0x28bc3a4869b0fa6 0x1d3437f8021000a) (w 0x861b2842e800b 0xff4055c0c90851 0xa161dc812a8417 0x38c080861b0e7d)) (q (w 0x7e404e828b03ba 0x172c49a80b70d92 0x1ccc515808d0dca 0x10861d2872f0742) (w 0x75c225469b8e76 0x213450b47d389c2 0xd041b2800c942f 0x2886214842f076a))))) (q (q (q (q (w 0x240e1c089030255 0x282a517c0430149 0x149c49b8a0b819a 0xa2c1448a070b9e) (w 0xf9c006809d0822 0xee41d989030e66 0xece39d869b0e8e 0x173c2938a0b1441)) (q (w 0x1d1c144809d140e 0x1a6c39d83b30516 0x28921d9c7370e86 0x24bc04e80b507fa) (w 0x964145828906d6 0x1fce1dc87f2816b 0x240e1b58a3d0859 0x240c37281f7125d))) (q (q (w 0x2d605a8717019e 0x240e300857110c5 0x282e50b86210e65 0x15bc50bc8911455) (w 0x1b940e2809d03da 0x1d2450582590dfe 0x1a6c1d9872f016a 0x1439b87430e76)) (q (w 0xed44254a218dfe 0x33c48b8363001a 0xed45108716876b 0x1cbc3a380b50e92) (w 0x1d0c39d869b0766 0x1d3437f80050e6e 0x1b2408888f4816b 0xa240fb81fb0dca)))) (q (q (q (w 0x44428643b38516 0x1c5c12c88f0876b 0x1a6e25f874d0766 0x2d43a186ff0e6e) (w 0x92c0fc81da9097 0x1cfc142882291e3 0x23c436488e908d2 0x1d2437286730496)) (q (w 0x24d450d808d010e 0x281c2e385cb1006 0xa2442583a30e66 0x1d0c37f87370516) (w 0x285c2ff4285816a 0x6fc255484b816e 0xd3c1ab84950c9e 0xa1c14482dd08ba))) (q (q (w 0x27405248e9851a 0x23a42e7852705b6 0x28ac2e585a1126a 0x7e4038871685b7) (w 0x1d2408481410766 0x12b424a848708ca 0x1c614682890956 0x209a1d9c1bf1411)) (q (w 0x3425086e5143e 0x10c327836906c2 0xd41d98071013a 0x119c39f82db05be) (w 0x149c2d0893511d2 0x1b2451585cf0b96 0xa24142872f1096 0x1cdc00282870e8e))))))))) (q (q (q (q (q (q (q (q (w 0x1605a87430dfe 0x26da038c3eb0715 0x32433940b5801a 0xb6e0068a10850b) (w 0x2d61af87470169 0x10b216dc74705b5 0x103c16d43b38822 0x2282250c41105b7)) (q (w 0xc741c4464f8982 0xee41f3812a8e8f 0x209e04382848257 0x10bc4138a310e65) (w 0x28342e388030256 0x28d2095c3fd0e6e 0x4ac21383e707de 0x9640f6412b8dfe))) (q (q (w 0x7ec38b809d104f 0x21a411182849097 0x1c5c3a68a0b0e92 0x33c0fe428583ee) (w 0x1d24327874c9143 0x1c5c50783b907d2 0x1bfc37288a103f6 0x109c21683b9050a)) (q (w 0x12fc37f812b0942 0x17e440182fe8257 0x19cc1b5872f016e 0x1d0c1ed83df0e66) (w 0x4ac00286ff076e 0x2d2142c12b016a 0xedc05a42ff87ba 0xa143a482ff000a)))) (q (q (q (w 0xd0416d42858256 0xa16095828505b7 0x1ccc339808f0dc9 0x12fc1ed83df03f2) (w 0x4ac00280b5076e 0x4ac16d82850d92 0x1d0a002c12b06ca 0x1437f87370842)) (q (w 0x2d610e81d4800b 0x28aa095c57105c9 0x101450986390b92 0x1cdc002873b0e9a) (w 0x1a6c3a142858dfe 0x1cdc002873b0dfe 0xb9625e81da85b7 0x1ccc190808d0dca))) (q (q (w 0xa143a482db0746 0xbfe11e8a1c850b 0x23404386e50ce6 0x1c5c16d83a30e66) (w 0x18ac39f4285850a 0x7e43a188e908ce 0x1c5c50c87ba85b7 0x4243a684051452)) (q (w 0x1b94144828b11ea 0x172c2d0893505b6 0x1cec142872f1456 0xc8637f809d000a) (w 0x1de1b4805900ed 0x714190884b0e99 0x173c2b882db0dca 0x28ac2e589350b42))))) (q (q (q (q (w 0x1439d82850e5e 0x2dc3a140058dfe 0x172c49a80050d92 0xa1439786ff1456) (w 0x2de1258822800b 0x24fa002c0050e6d 0xab417542858496 0xb6e24f84a4855b)) (q (w 0xc8621e83b91335 0x9ba0e9c1d30b4d 0xc9415d4421843a 0x7ba250c2eb11ca) (w 0x442d7464f8fb2 0x19ce3b6800d0012 0xb5234dc1a71035 0xbac17983470066))) (q (q (w 0xb0c09182e08dff 0x97c41441239072 0x9c081473384ba 0x112c224816f0e93) (w 0x1bf404e8a2e9037 0x212e12586709047 0x117423081830231 0xf1c26087f69143)) (q (w 0x141e1e3850691d3 0x1f0404e87d903d9 0x89c42f48f18f7a 0x15444df485f8982) (w 0xaa61f382a891eb 0x266e12c840510a9 0xd415e88e30c85 0x1d3c09884610342)))) (q (q (q (w 0x11a42b68543126a 0x36435f86b310c6 0x1a5c06e80d701b6 0x7e4345869303ee) (w 0xb0c2864643897a 0x143606c86bf0d66 0x1a8c4488373140d 0x218c16183a10ade)) (q (w 0x143435f86b30d56 0x2d23a7c0db01b2 0x1eca05ac0d701b6 0x176c20a48e39122) (w 0x101447184ba936f 0x238e06e80db06e6 0x186a504c3c70fe9 0x1ffc1cd461b86e6))) (q (q (w 0x21fa505c2c31072 0x1182506c3cf0446 0xb0c2304927924e 0x10fa507c0dd01b2) (w 0x20341cb4a1188f6 0x285e22086ae901b 0xdcc12882c303e5 0x274351827d0d3e)) (q (w 0x1acc1d08425074a 0x7dc25f882d0d4e 0x1a4c06d80d9047e 0xe943a7869e884b) (w 0x1aca3a7c4bf0d4e 0x7e4345869f08d6 0x1a4c21286970e9e 0x190c49f86ae905b)))))) (q (q (q (q (q (w 0x109434b874f105a 0x234c357482d8d26 0x20b40eb86431433 0x1a4c21286970e9e) (w 0x1a7c2368a189437 0x1a2c41681d71436 0x109434b874f03f2 0x218c35f482d8d26)) (q (w 0x364098853d0f82 0x1a2c41680d701b6 0x109434b874f03f2 0x21c333482d8d26) (w 0xe9431086a3109a 0x1a2c41680470d3e 0x109434b874f03f2 0x2740f744258d26))) (q (q (w 0x1acc2028a0a8e9f 0x1aba416c0d90d7e 0x20b604e882d0c56 0x109435581f90d26) (w 0x22b41cb4a198d4e 0x1afc1b984051437 0xe8c35386a3013a 0x36450c869f0ff6)) (q (w 0x1094355869301b6 0x287e04e839a9433 0xb0c50785ff1122 0x1eca510c40508d6) (w 0xe8c351809d115a 0x1acc2028a210d3e 0x36425f86bf0d4e 0xa1433348ad81b6)))) (q (q (q (w 0xe8c11d4a21810e 0x1abc51086a3144b 0x286434588ad0c86 0x190e34984250d56) (w 0x21144318a0f0efd 0x11c098853d0f82 0x1acc321869f08d6 0x1a5c06b80db01b2)) (q (w 0x286434588ad03ee 0x109634984250d56 0x281a321c56b09d9 0x13041b985a70b8e) (w 0x12fc1d086bf0d46 0x1aec34980dd01b6 0x24bc34f82c3084a 0x169a50cc6a70d66))) (q (q (w 0x288606e80db06e6 0x11a434f823b0d5d 0x205c34f4a2b88d6 0x260c50782bd006a) (w 0xe843598a2b08c2 0x3742608a210d46 0x7e434584250d76 0x15b449a85430ad2)) (q (w 0x2864353809d03de 0x1afc06d80d90d26 0x36c06c874e9307 0x288620284ea9433) (w 0x266c35f4a2b8982 0x15bc2b888910c7e 0x1a9c349809d1432 0x238a51ac9830d56))))) (q (q (q (q (w 0x1a8c35f84c1013a 0x28d434b81f711ae 0x1a9c21286bb0d26 0x1a7a212c9830d56) (w 0x1a2c3538425105a 0x260c35581f7115a 0x143434b46bf8d26 0x1aac212869f0d7e)) (q (w 0x109634986a71306 0x1a3a286c48309a9 0x285a05ac425016a 0xe8c1c6823b0526) (w 0x1aca06ec0dd01ae 0x24d406e869f141e 0x36404e81ef0ada 0x31c14140dd81b6))) (q (q (w 0x1a2a355c1fb037a 0x1aca355c6ab11fe 0xe8c11d86af08d2 0x1ace0fd84be8d5f) (w 0x1a7c357868b0746 0x199c29280dd0d56 0x7bc042820f0ade 0x1a5c349809d03aa)) (q (w 0x35c06d80d9016a 0x20ec35184250d1e 0x1d3c34940b58f72 0x2d42b480db01b2) (w 0x1094046868e816b 0x199a05ac0b501b3 0x83c04284e307ee 0x1a3c06b80db03aa)))) (q (q (q (w 0x1aec06c86a3084a 0x28642b4883b016a 0xb0c45740b58d26 0xe1c22440d7880a) (w 0x36e1a0842e81b3 0x267419884b1110d 0x2d605a86a681bb 0x1294256834302e1)) (q (w 0x109601382b48683 0x199e24683650959 0x10ca345c245127d 0xe7c30f428d851a) (w 0xc7e18f87468867 0x25aa182c3d10609 0xf44168461f88da 0x2a623480a885a3))) (q (q (w 0x25e2347c4311119 0x1a4e05a8217044a 0x1a5e05a808312c5 0x277a05bc3f1016d) (w 0xb42b2469f8496 0x7540be820100f2 0x143c44581ef025e 0x4440e285710a8e)) (q (w 0x5840ea4565816a 0x151c2878565025e 0x4ba2b2c111038a 0x11a44c381870bde) (w 0x14022f7c0a90222 0x7bc00d802d00f2 0x14f43dc87c10882 0x10c400281c50a7e))))))) (q (q (q (q (q (q (w 0x2d4088846901da 0x1400a85648d47 0x130c1bb85a88acb 0xc5c4be85010546) (w 0x10fc31a801705b2 0xac2b285f50882 0x180c3518131025e 0x142a784ff0b26)) (q (w 0x444234846113d6 0x3b40e285ef0862 0xdde05a80a908e2 0xdf6265837d0b51) (w 0x131415187010b51 0xc5c2d589770b1a 0xdd4373458d816a 0x132c1be85a909ea))) (q (q (w 0xc5c0b183770b1a 0x17d4220843f05b2 0x11c44f580050aca 0x4c4015812f0152) (w 0x10c4088846908c2 0x97c38c42d9816a 0x134c3d881670402 0x22443e2863d064e)) (q (w 0xa6404e87b30b8e 0x185a1bec0b5052a 0x27c0f28503051a 0xe5c3d882c50586) (w 0x143de87db072a 0xdf426b41e5816a 0xa6414d81e50c4e 0x59c47a41e586e6)))) (q (q (q (w 0xafc161820104be 0x13ac4c984d309ae 0x1f6c31783950f62 0xe142dc85c10f7a) (w 0x79605a837303ca 0xa92146c8890709 0x6e425642a5816a 0x1014396437d891e)) (q (w 0x159608881ee8997 0x8e01180c9017d 0xbba2c6c3e51069 0x123c082801f05ca) (w 0xe1438d829309c2 0x77c1428723116e 0x2743d985c71006 0x1ca438f84cb06e6))) (q (q (w 0x210437e81f90496 0x1c841fb871d0772 0xa162c6883507e2 0x16842f881230881) (w 0x22dc2dc85bf108a 0x1c92177c43106e6 0x28b439084cb0a16 0x164e37e871f013a)) (q (w 0x16a63e087bd0c9d 0xdf4251823b0791 0x104178864d068e 0x16a428e80a5006a) (w 0x1f74392835d0222 0x4a41f983e112d2 0x1b1c2c9871b0fd2 0x28b439084cb0702))))) (q (q (q (q (w 0xd1e37e871f013a 0x42408088390e45 0x22721e4c1410286 0x119c4f882e3092a) (w 0xd431587230862 0x208c32681bf0792 0x172c29385a1126a 0x1c94161839b0b9e)) (q (w 0xd1c0fc88d70e36 0x1c8438f84cb013a 0x1c721a3c6fd145a 0xa143388347010e) (w 0x112c1918424850b 0xd1e24389810892 0xb0c1bd80970731 0x80410181ea8793))) (q (q (w 0x132e465845e8407 0x10c42c9c2c308b9 0x17be3c889a68b83 0x18d61b5839f084d) (w 0x21ea351c097072d 0x1ecc1ca80970592 0xb0c1cc46a7816a 0x1abe3df8a068d57)) (q (w 0x1aee41c887d03dd 0xa9417c83c10709 0x7ba152c0b50a06 0xe1235fc09f039a) (w 0x1f1440183d11186 0x135c00d89c08dcf 0x2d43e28803070a 0x3e60af80f88e33)))) (q (q (q (w 0x3400480110c31 0x36c21446618cc2 0xd941f7842a81b7 0xeac1d684148e8f) (w 0xeb611084d68757 0x9640e2881f04d9 0x16662cc82ce8e9f 0x2d4204840b1051)) (q (w 0x106c1888416903f 0x20b605a88529047 0x13d239ac0b50e69 0x2d400044f5816a) (w 0x13e605a84f88003 0x140a380c0b50e01 0x2d445d4503816a 0x140605a8500906b))) (q (q (w 0x15422a7c0b50a9d 0x2d42a64551816a 0x13fe05a84fe8a9b 0x19420a6c0b50299) (w 0x2d44144651816a 0x81605a82049053 0x25e2429c0b5138d 0x2d4048487b816a)) (q (w 0x222605a897e8123 0x13ea02ac0b500a9 0x2d43a244fb816a 0x223605a89e68e8b) (w 0xbe205ac0b50e65 0x14ec08d47339046 0x14042a7489d8a02 0x1dd407686d0915b)))))) (q (q (q (q (q (w 0x1d7c1ab86629177 0x129e0b884a68cc7 0x1212465c97b0c7d 0x10c4347843f062e) (w 0x13d4289448581da 0x140429940498092 0x3430740f781ee 0x144e3c380110012)) (q (w 0x214a471c50305f1 0x23d6137827304a6 0x117a4b1c0d104fd 0x25ae42281ef096e) (w 0x190c44549778ae2 0x190e08a849904be 0x4ea4bcc4870959 0x22ca4bec141003e))) (q (q (w 0x6407b48b3811a 0xffc2d540f783aa 0xa54471497f8806 0x71404e81ec9307) (w 0x1124212844a930f 0xb3a212c4770602 0x792167c5ab0b22 0x222a0f2c4c1080a)) (q (w 0x7041b845918222 0x11dc183830108f2 0xdc41d0842486e3 0x1d240fb84bf05ce) (w 0x54c224844b0946 0xb9e3c8847708f2 0xdda1b8c4b70b25 0x16440ea825d02ce)))) (q (q (q (w 0x21143e0883b038a 0x14fc3dc843f0a7a 0x1096234843101da 0xc04183830b1395) (w 0x7c427489468e93 0x14f43e088450b52 0x11a404e80410266 0x1c440e086610222)) (q (w 0xc2c1838301032e 0x1d243d282e70db6 0xc06212812e85cf 0xb9e3cc81bd05cd) (w 0x1662183c09d0b51 0x15444df430b8a06 0x1e8435c868489d3 0x19861bd85a68b33))) (q (q (w 0x1a163c3836f0945 0x1e86202809d1239 0x24762028a290735 0x55c3c888110895) (w 0x281a0adc47702b6 0x8742cc4791886e 0x166623b820f0436 0x20a200cc01901e9)) (q (w 0xa6445f4811830e 0x261c37b815b08ce 0x173c2e585710b42 0xb0c3888259140e) (w 0x1db43bd875d06e6 0x11dc23c83a1074a 0x1e643d282e70e52 0x65c3d0877a82b7))))) (q (q (q (q (w 0x1dee17387290f0e 0x1c423c3c08d0ded 0x56e3d2815b0ef6 0x1ef43ed87b70f51) (w 0x12fc0fc87868ef7 0x1d3c04e87488f0f 0x1c440cb86f70b32 0x1db43fd82e70e52)) (q (w 0x56e3d2815b0f0e 0x11a408880ed0601 0x1d2420289c88603 0x1d74023879908d6) (w 0x1b6c23b8479117a 0xdb4251459982b6 0x70c23b84790b32 0x56c0ab82e702a6))) (q (q (w 0x70c23b84790d0a 0x55c173815302b6 0x55e24c854c82a7 0x24ea0adc2c31255) (w 0x1e92173c2cb0142 0xf04269415382a6 0xfa44c045998986 0x1ef4422815a8d0b)) (q (w 0x1b6e1cf881682b7 0x261a177c46b05dd 0x11e425246f790b2 0x13c20a9c15308ee) (w 0x96451487d90c4a 0x14ea23bc405013a 0x21e223cc8a10a02 0x28a448e87d908b6)))) (q (q (q (w 0x27412c8477080a 0x1c461de882c88ef 0x17ec3d484b50b25 0x101451586390b92) (w 0x1d261b983848e53 0x18921ecc3d904e5 0x284c312c7d50fb2 0x22da3a7c259013a)) (q (w 0x7523aec4d31016 0x9644ad476d81da 0x9cc43581348f0f 0x1e8603f84fa8f33) (w 0x238a3d2c405143d 0x71c0ea480b80fe 0x1a4e349887b038f 0x13aa0f5c1cb03d5))) (q (q (w 0x3d243cc407092e 0xf044ca48bd8a66 0x10241ca48bf8532 0x180a495c2c306f2) (w 0x67409a493b89fe 0xa84220495b81d2 0x266420e499581de 0x134a4d3c353052e)) (q (w 0x43c41a49bf87a2 0x26c281410f8a9a 0xf1420e49c1812e 0xac01488fc878b) (w 0x3d4222402b813a 0x96c12a854e888b 0x271e1b986e691fb 0x117a4e4c3f1144d)))))))) (q (q (q (q (q (q (q (w 0xf2c28d44af895e 0x277e05088348a37 0x48613681211115 0x117a173c11705cd) (w 0xe620c0c181030e 0x279e4e085030596 0x266614f89990709 0x11d40a581cf0c2d)) (q (w 0x1a9c16489888297 0x441a814b0b56 0x642287bd06e6 0x52e2ba85d507ad) (w 0x1d41a4806105a9 0x11fc26a406185da 0xd2614f8384839f 0x4721ebc23f1095))) (q (q (w 0x476098813502f6 0x143630184c50a19 0x13b22bac4c509a9 0x3e409945d584b2) (w 0x271c17c40f98262 0x1a9e204840b0982 0x23f21d6c3ad0905 0x8840e7484b92b6)) (q (w 0x15d610a8574839f 0x262614d82bf11c5 0x139c0ef847b1359 0x269600a89a489cf) (w 0x13bc19c84c705f1 0x3943e844c789e2 0x13ba278c0ed038a 0x16aa3e8c4c90402)))) (q (q (q (w 0x71a4d6c3d10782 0x61402f41c7842e 0x61625984d280bf 0x24fa10bc68b0cd9) (w 0xb144c4468b847e 0x27c4a44989852a 0x2ce059826e9293 0x213a0aec15302b9)) (q (w 0x54c131484f82a6 0x22d60a988b484c7 0x932460c1531181 0x54c123424d82a6) (w 0x248e0a98922848f 0x1faa0b6c15302d9 0x54c0da47eb82a6 0x1ff60a987fc836b))) (q (q (w 0x9224a5c1531295 0x54c004424982a6 0x360a9800c8013 0x20ca008c1530021) (w 0x54c4ae483382a6 0x6ae0a981aa92bb 0x1a6a0dbc153036d 0x59c241415382a6)) (q (w 0x185600486148d37 0x8aa4f5c2570a9d 0x245c4b4422b89fe 0x2400885e492d3) (w 0x4400685e8941f 0x12542554a178012 0x8f406a881c9433 0xcdc19982dc903b))))) (q (q (q (q (w 0x287e3f686aa866f 0x28d606380cf0cf9 0x1856008800d0c29 0x28e6131815304f1) (w 0x15fa51ec1f503b5 0x10fa2bfc0090022 0xb44504a3f8862 0x290610e84da805b)) (q (w 0x153a521c4b303a9 0x19aa522c2110432 0x2343774a478446 0x290e52184d69493) (w 0x772525c2c50731 0x10c42204a4d81be 0x294604686f0949f 0x572525c0a11495))) (q (q (w 0x572529c1a90366 0x2fc05e8057015a 0x10c44504057849a 0x86407881d4817f) (w 0x15fe006857e9143 0xbe2507c00d141d 0xeec41189c10662 0xa24202808b0836)) (q (w 0x28e60568a388777 0x6ec02d40bd817a 0x2f405d82790656 0x1c2202dca3904c6) (w 0x6c413140bb819e 0x8cc0a987fc8363 0xa6c4c141538486 0x20404585028377)))) (q (q (q (w 0xbe404589c08467 0x10c44cc42798782 0x75214dc7b91006 0xd7c215416582ca) (w 0x260e0de88b48657 0x5c251cc0c90ce1 0x1ffc41c4a5586ba 0x24bc3744a578d56)) (q (w 0x296e043867c94b3 0xe5252ec0870d11 0x22442f187b30776 0x8f40ed43bb86e6) (w 0x59e0b3822a94bf 0x8ca115c1a912f9 0x15bc35388911496 0x207a530c3730ad2))) (q (q (w 0x10145044a638396 0x20ac02d4a0986e6 0x281a02dc23d0f5e 0xdbc21747af93f6) (w 0xcae208832a9057 0x1eca254c49f0951 0x22da4fdc4051452 0x79250fc373143e)) (q (w 0xb9c28141e5878e 0x1e523d5c7ab05f2 0x1102532c78103ca 0x265c0f642cd859a) (w 0x1ffe3ff85c0932f 0x188a533c23305f1 0xb32311c5c3096e 0xbe44d68a69853e)))))) (q (q (q (q (q (w 0x2040458233106a 0xb1401d893094d7 0x91c0bc889d1496 0xdcc53081f103b6) (w 0xf040004247813a 0x1e404585eb07a2 0x186c22082cd0136 0x141b9870d0862)) (q (w 0x91c3a740018532 0x1a0411e872504b2 0x21c040808b03b6 0x404e861b0f3a) (w 0xa6407180df000a 0x1e604e861a8003 0x38c00087130f36 0x17242fd82e68003))) (q (q (w 0x102c204863914d6 0x96424a874f09da 0x8f4529871b1182 0x21c0ed8677046a) (w 0x10c43af84c106e6 0x438187610eb2 0x38c06f8005023e 0x8ca000c1dd01f6)) (q (w 0x204c0f886a7022e 0x19fc40e872304b2 0x22442b8863d010e 0x130435585cf0b8e) (w 0x1e4c3ca878d013a 0xdcc00087570e16 0x29943c940fb800a 0x3ec00087570e16)))) (q (q (q (w 0x3ee42688ea8003 0x3ec123c3a7097d 0x21c34040fb8702 0x772173c84d059b) (w 0x27430d881381c6 0xe0407d824705ce 0x210433b40fb8002 0x407d82e7810e)) (q (w 0x21c420867e81f7 0x18ac00080fb103b 0xb2c08b85cc8003 0x72c4af89b481f7) (w 0x24bc000495f8992 0x1c6412d87b08003 0x26c04b82150fb6 0x1fd443f85dd0bb6))) (q (q (w 0x13041e3837303ce 0x297c4754719880a 0x1c4c38487190dfa 0x204c5354719800a) (w 0x102c1b9843101f6 0x1e0c04e86b10812 0x9644fd87810f12 0x28d402d4813813a)) (q (w 0x1c84356808714b6 0x26340ed405b9026 0x16c504872b010e 0x1438c809d1026) (w 0x1ab638a805b8002 0x20a441a825301f5 0x100c23f847d12fe 0x1ef442287aa8e33))))) (q (q (q (q (w 0x136c3e3862705a2 0xb4621883c706e6 0x78441480e314d1 0xb4410782150442) (w 0x1fd42018a030e32 0x7862188373078e 0x3ec28088bd14d5 0x10c40f0814504ae)) (q (w 0x100c501808b0102 0x2741b983c70fea 0x1ab4002811f0f3a 0x1e54000805b0f16) (w 0x78602d87a700b6 0x1a24396823d1479 0x16e02d81e1010e 0x23aa0f0c84114b5))) (q (q (w 0x2744fd42d19082 0x7860f082d10d5b 0x78404388410d11 0x21c1eb81da83c3) (w 0x18ac000805b03c2 0x191449886aa8003 0x1a9a02dc6e90de6 0x3ec01f85c70a06)) (q (w 0xdcc379805b0d56 0x1ba45308949013a 0x14168c2590e9e 0xf5e00086fb0dc2) (w 0x173c0dd857112b1 0x2741b986ab01f6 0x10241eb86a78de6 0x1412c874f0816)))) (q (q (q (w 0x1bec37086e90df2 0x260c33643d78002 0xf5c3718719810e 0xe121ebc0010d22) (w 0x24bc1eb47ab907e 0x27450486fa87af 0xf5c37786f90dc2 0xd409f43d78002)) (q (w 0x295c02d80e30212 0xdcc37888a50c36 0x10aa09fc6f30dd2 0x137c06984910fae) (w 0xee445c834f0c92 0x16c1c282dd0086 0x171c401809d0dd2 0x191450385cb0b42))) (q (q (w 0x1f84224405b86e6 0x4fc02d84350526 0x1334370892f013a 0xe1202dc00107ae) (w 0xe0c3fa413f8642 0xdcc3798431027e 0x1ecc2e387b91006 0x1b8a09fc09d080a)) (q (w 0xc86370809d13f6 0xf5c378813f0df5 0x4370805b0dde 0x26041dc87f4827f) (w 0x27409f86fb080a 0xdcc1eb805b0dde 0x299a000c0010dc2 0xdcc04e80fb07a2))))))) (q (q (q (q (q (q (w 0x884268844480b7 0x22c23f8744827f 0x171c2b887b9087a 0x16c1648a070b9e) (w 0xf0404e837301f6 0x1fb4525405b8862 0x110207dc373116e 0xcda1ebc3850c46)) (q (w 0x29219bc2bf0d5e 0xc5c442444591b6 0x18c4248c38509a6 0x7e400044d18b86) (w 0x292c16289308c37 0xafc4988a068c47 0xdcc311823305f2 0x17ac09f826e8c47))) (q (q (w 0x14cc19b88f10b02 0xec119850105f2 0xf041e883730c46 0x4fe1c1808b0102) (w 0x4fc37483a50fe5 0x7ec37183fd0dde 0x47c00280010dc2 0xa444e413f8c36)) (q (w 0x9c405281f10a92 0x173c2c0851d0ae2 0x16c09f87b311e2 0x14040808b0706) (w 0x1b8c370811f013a 0x1bc430d800103f6 0x51407a405b8c36 0x14ec0f883d70236)))) (q (q (q (w 0x14042b885f10a66 0x22dc07d85c30b7e 0x3d61b98299143e 0xe941b580c90859) (w 0x22e41fe86ef01f7 0x20404580f50dd2 0x47c00286e1013a 0x1d3c37d411b8c36)) (q (w 0x7ec37186e10236 0x1bc402d861b0002 0x275c052405b8c36 0x192406989748237) (w 0xc4409fc11b0086 0xff41d483370296 0x1b8404e800506e6 0x21c45c83b90dde))) (q (q (w 0x265a0a5c3830c36 0x1f7c2f5857108f6 0x2743d988f10b9e 0x52c51186e88623) (w 0x1b841c1831107fa 0x186c377805b0de2 0x82c358414b8772 0x3d437483a50df6)) (q (w 0x22e4040808b07e2 0x1be40a5809d023e 0x1bbc370800500b6 0x1bea02dc61b0de2) (w 0x1b8402d80f584b2 0x186c00081fb0dc6 0x15240b081a280b7 0x16042b8827104de))))) (q (q (q (q (w 0xcdc50388f10b9e 0x140417c8557057e 0x188c021803b0466 0xdcc040808b0706) (w 0x52e1e083d1013a 0xf4c33683b90155 0x1bec3a783fd074a 0x3d4377814b0dd2)) (q (w 0x22e404e813e8297 0x1be41dc8980827f 0x7ec371805b0296 0x47c00280010dc2) (w 0xb5c168414b8c36 0x7ec37180050d4e 0x27435884090816 0x82e000861b0dc2))) (q (q (w 0x6ec503803b1299 0x10ac1a7813f1312 0x22e404083f10192 0x1024205800506e6) (w 0x1b8404e86b107fa 0x186c377820b0df2 0xc2a09fc61b0df6 0x281c276803108b6)) (q (w 0x1242105c7bd0fb6 0x7c410586270b72 0x20404584d10ae2 0x1ac4204840b06e6) (w 0x2aa105c4c1013a 0x1be445c82d187e2 0x1bec35883fd0416 0x1409f86e9074a)))) (q (q (q (w 0x10d437786e1013a 0x3d40a5861b00b6 0x40fd86e30dc2 0x27ec37d405b8c36) (w 0x7ec04e86e300b6 0x6000861b0dc2 0x98a02dc1f90c55 0x9ec270857b091e)) (q (w 0x7e414281bd047e 0x24d41b881ec827f 0x1aac2e785cb0ae2 0xf741f686148297) (w 0x284c41888a88417 0x27c2185c40b057e 0x251a188c40b0592 0x1ffc3d4433793fe))) (q (q (w 0xf441e0882886e3 0xf5e49d848287a7 0x2248c4951455 0xe9450244d1811a) (w 0x37c070813a8a67 0xb2c16488e281c3 0x16fe07988ac8a93 0x27aa30dc1c5104d)) (q (w 0x294c16d462384a6 0x229a16dc239049a 0x199c15d462b84a2 0xbac09b813911a6) (w 0x4de1b5881711ca 0x9f2322c24d09c5 0x6c413e466784c6 0x1a9e06388b50363)))))) (q (q (q (q (q (w 0x33c0a981b10505 0x6c642282d882a7 0xcfa075c0eb09e1 0x151c0d844f1848a) (w 0x3b421f85f50bd6 0x1f820d8c1c50862 0xa1437146af886a 0x1d161b684ac8d63)) (q (w 0x117c0e0836d1431 0x12dc37488c50c92 0x16a450d850b0a3a 0x6ea285c09d0222) (w 0x27452b41bb850e 0x1bcc37086e90222 0x22e43f089c88fbf 0x17f428547ed899a))) (q (q (w 0xdcc37986e1013a 0x7dc4ab450b880a 0x142e046850b0bfb 0x142c3f9c5fd0d85) (w 0x283a285c4d1011a 0x82c21447ff881e 0xe941b187d7122e 0x1bc43ef820b819e)) (q (w 0xd8e1b985fd0dde 0x1fb2409c5fd0ddd 0xd8c21a88130d16 0x2343f9808d0a16) (w 0x17f437d436389a2 0x1b821b1c363011a 0x234358450b83ee 0x13ca1b1c3630d17)))) (q (q (q (w 0x18dc1cb845f03d2 0x1bd2279c5c70bf2 0x10142798a3b0bfa 0x11cc238847506e6) (w 0x11d638787970f46 0x13840b980cf0ccd 0x1bd40fb823f03b2 0x1e142788683011e)) (q (w 0xd8c35b872708ea 0x1c241d28702811f 0x11d6121810686c7 0x1bca278c0f10b7d) (w 0x14ca279c08d0bfa 0x7ec46445bf819e 0x17f4464466783ee 0x22e434888b48d6f))) (q (q (w 0x1adc046813f037a 0x23c27984690cce 0x4fe52c86ee811f 0x17f43788087042d) (w 0x23e345808f011a 0x16b210bc36b12f1 0x13ce0088009001a 0x12b2333c09d0175)) (q (w 0x62425246b7891a 0x1fb604686fa8313 0x131a3f9c8010b21 0x14042a387db1096) (w 0x20404d89c10146 0xa8414f85e70bb6 0x1eac20b87f50f9e 0x1384271847b0772))))) (q (q (q (q (w 0xa7e047840506e6 0xa8604782670641 0x23415081fd027d 0xa8604782670fda) (w 0x128a190c469147d 0x6440c444c7893e 0x9bc40a88ec8313 0x24fa0c8c25910ce)) (q (w 0x20b23d5c4871036 0x1f3e27784eb04aa 0x1bea1dac2c30769 0x23c04686e10d5a) (w 0x1e740e282d88fdb 0x1bc2400c0ed0e2a 0xb5c1b9808d0fbe 0xa8646487ab0542))) (q (q (w 0x109a3efc0c9085d 0xd6e1ad88138822 0x75240dc0390149 0x11a434740e581ca) (w 0x1c0614587008d1f 0xb3a418c2871109 0xa242a442cf8512 0x121623484848a93)) (q (w 0x257a0d8c4690361 0x119c091483f84ba 0xb6607682d88247 0xa9205ec0c70179) (w 0xe8425f42a58e02 0x170623385c09097 0xbba442c1f9125d 0x1ffc21342ef8532)))) (q (q (q (w 0x121c3e9435b86b6 0x150c16c47d3925e 0x21f423047ff908a 0x216e42d851c88c3) (w 0x283a452c2cb0739 0xa7a453c22d0d5a 0x1c2c38684690862 0x27438a870f0d8a)) (q (w 0xe0c273429f800a 0x11a43fa85f30772 0x1c2c38684050776 0xdcc38a870f0d8a) (w 0x139e1c089ee8707 0x94c29188531351 0xbb401a89e3014a 0xaf4165850109ce))) (q (w 0x44423484310f5e 0x1b7c3d1879d0f2a 0xd7414f838313f6 0x92c1fd858d114e) (w 0x23c045800506e6 0x2ed8102 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6235476935654773530676),(2,67),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,702641815212294172),(12,1315079681447624741),(16,1013430876934611104),(17,68917073743762315646640285),(18,1026920227353051177),(21,12618969110134265028615),(22,7261830578286269596025549368918039),(36,178283314408939000453610389508),(39,15053002578593220976646),(42,1787965339640979460),(43,76472675441733133845897361),(45,15369412777),(47,1216014784571498502),(48,62871559093880643050938504),(56,123709555384477),(57,936844940499099788),(59,7563957791726800871560),(60,31133566489239492302921764),(61,1270064574820999191),(71,139094060081216),(72,25389877416327517323706372),(84,13208364209366676987945),(85,1013431976714764445),(89,1441203012411834397),(90,2576128490155799620174094440783916),(91,1139536614907093149),(93,106113677393974),(94,544751954893168255428864524445),(95,7261830578286269609536348251029510),(107,314467903397401870128726319142),(108,1062975420973654229),(109,1013430876934627488),(110,945892588104301574292467490895),(112,101166882300067),(114,11363464594523139973161),(117,421971238626495623837783361260723659489286),(122,810683671282901044),(123,51177306242105847302383458256748167174),(124,6004316231099598000573751083728900),(125,123709957939357),(129,810742502202318980),(130,1026915284316102788),(131,1026919682631049348),(135,17613609726801645310645872814238875652),(140,10846928735012546469894),(141,3837283095438514372616),(142,6004321182859828938078344638955526),(144,6491138615640223706682639711019045),(145,7261914757906635710466344683380773),(146,886461786031288140784655122479),(147,107599010100150317097787465),(148,14765695177),(149,1400689310483333182),(150,4686035998008270356542),(155,626465669925704055467770585257),(159,828761293925711924),(163,108211847831768195333365839),(164,193528878342238),(165,2231322579062905063612209149960214),(166,1769972931565568044),(169,9335065917328412975266),(171,119688342114800850189107244),(173,124825428261900238379884582),(174,102266259734690),(178,11363685274753373192237),(179,269902967459890680502558244892),(182,1135037963283595468),(184,16040706222),(192,13208337187768711503919),(194,1711436585126035507),(196,15839125671),(200,4685896368825353822246),(207,1441187618913361937),(213,869295895300292753),(216,32644797613767974375989252),(218,869298094524874897),(219,106115355779234),(221,262470492295739760873408970758),(227,1387177408666705956),(231,14020088513049668362285),(233,15385134050509878370341),(240,76472823060732160256942145),(242,38388006895679902000422967),(243,1585335794821480533),(245,1396149973305188390),(249,215426352397781691466688806934),(257,1396149423549374502),(258,262462330902642123870004674578),(259,130870721258093759498174490),(261,9335065921727063556148),(262,104466222637213),(267,1139536614907257008),(277,828758550046359685),(278,119860593524862),(281,224855832674310),(285,125908578640073),(291,123159531028664),(292,1139514621721690274),(294,1139514621251829917),(305,106115691282594),(309,1589840494832894014),(316,2535563671855522725969493179777047),(322,139101107298368),(326,257519336601526065335468851208),(327,887298196832829572),(328,13423403142),(333,126034354081518715711144013),(335,626466575586852882746257874967),(336,1139509673046237269),(337,11953868503918762827780),(338,3791296842547965798876687812898302277837701124),(339,11953940565911115702276),(340,1013428677710029001),(342,8449581680390435315910),(346,954875284611965060),(347,1026932878649892996),(348,1026937276696404100),(349,1026937276964839556),(358,10469818453),(359,262474119257666047147497807878),(360,1139534415682797725),(361,1135037413527748780),(362,13826056326),(364,7261835529744121302002566739337220),(365,76473265886177124265771165),(370,14564163765),(371,9334953322389724373064),(374,5132014191136987664344863033974869),(375,31133566511758590756855849),(380,15053020595190753755202),(382,923326993851793540),(383,12953493661),(384,38387195256937462955900969),(385,932334193106534532),(386,1878069770868924493),(387,1860038328989442086),(388,986377388634980484),(389,314474552120465865215484370999),(390,119860593524899),(392,314470019275912684101796749334),(399,118761551700173),(400,13134568225872583925796),(403,208915598762076),(405,123709823770784),(411,314473646274736963223181312038),(415,139103321948317),(416,15839133870),(419,139103590580424),(420,12544240884268099321933),(429,68010194893607205693104182),(433,119303454654518),(440,272378244514577835265767391305),(443,886396201694690895436865437737),(446,139102180974737),(447,15052948535398095282194),(449,42041460221607761924623009351610056726),(456,1139534415280120004),(469,1585320401255948368),(470,7708216907519667877398570030694465),(471,124826092304153396034289690),(473,1013428677374501024),(474,314467903397401870129397424169),(477,129661980104098594337513557),(482,1585320400853270605),(484,1540287703248609299),(489,2535563671855448907461402672087084),(491,32947139744644019507281964),(492,3579091739246523285552),(509,139101979713693),(524,12986944728738600427537),(528,1441220604597878837),(530,89767428043307229095829545),(537,1031448024021803144),(539,1396161518378606614),(541,11437445232199360462895),(546,292768063860949000),(551,139103590449316),(560,11474343244840013709350),(570,76472970675221550867980420),(571,38387896242242555199627319),(572,487301631484059930168359232224634370834436),(577,1639370194458083372),(578,901327947572958998693593579561),(580,15369609417),(584,14094388902452416749655),(585,16040648878),(589,11437445226701466550279),(590,1648386740299874350),(592,71637267500358471861739718),(595,1062963875094593710),(596,1062963875161702575),(599,13208422760010325221414),(605,1927607717301207090),(611,129756332417199),(613,886458763938104537795170590758),(616,761166618121920597),(626,16979435581),(628,33551602663459632861003820),(632,2150185501824428796423941451300870),(633,981897982156275784),(634,1751936540138848260),(635,27649032200),(636,1769950938648330244),(637,421967749342159459622661963987299036446724),(638,3449113),(639,1751958533056086060),(640,1823994134176776196),(641,1842008532686258180),(642,13208337187768711651407),(643,15385147560759206117436),(644,3837138962656239206408),(645,106115287662644),(646,960756323050454903268911308844),(647,3547445),(648,15237582613718174720038),(649,1008926177124515936),(650,3318031),(651,3481873),(652,3547409),(653,1585335794821341201),(656,292766964349321224),(658,3514649),(659,3547417),(660,3186971),(662,3318043),(663,3350811),(665,123709957939360),(666,3350821),(668,3252519),(672,3449129),(673,3481897),(675,3547433),(676,262474421489161483201370275844),(677,126035017979635242799349786),(678,1783483730447679532),(679,1819512527466643500),(680,1842030525603495980),(684,126941712344346214680379418),(685,14352044320389790793794),(687,2531609),(690,11437445226701466705942),(691,1585335794821480477),(693,3137847),(696,3547447),(697,14499618272979467206722),(698,1711436585125814331),(699,14942340130748496445506),(700,1711436584052072507),(701,103366442524835),(703,981897982156013608),(709,3547457),(710,139102919237789),(712,11437445230550093045801),(713,108202919607636519910301769),(715,1026900988382969956),(716,1711436585126027349),(719,3449161),(720,3481929),(721,3514697),(723,1878068121400131634),(724,15237433991081509568534),(725,14610298737421724516418),(726,900800198816596040),(727,954843394345042004),(728,864771401797632064),(731,1134987379439861884),(733,31435650392705809278091332),(734,12101519016052702871593),(735,123709957939393),(736,13208364209366677250121),(738,2924887),(740,3449175),(742,2109625640725028670359478737354774),(744,80273342496894),(745,1765480330611507246),(746,14093884496544365289527),(747,12950091770787864870978),(748,80273342496854),(753,3514721),(754,80273342496822),(756,80273342496870),(758,15839567941),(759,1026940575633997924),(760,3481957),(763,2941225),(765,3449191),(766,16980123829),(774,1783486482179801134),(775,1008886589873487968),(776,1134960438653132854),(778,981897982156111924),(779,1860053722890649650),(780,657604719426961424),(781,11437553318590417379350),(782,126034354072493372836585513),(783,12101519022650443767849),(784,139103322177749),(785,14905446628856175190060),(786,115759333124481663594061846),(788,138550545711189),(789,869291495843684413),(793,3137877),(794,1013431976714739913),(801,4686022490505305563183),(802,1139531663682060445),(807,103374594981762691779313686),(808,983027757818548728225922727940),(816,15385134050510213890067),(817,9298059812248247607377),(819,869283245211705367),(825,981901280825409620),(826,1026930674659663941),(834,139103590686933),(837,139101106511936),(839,13134545706772720951337),(841,51177813401382350662789591059287801872),(843,222655534047238),(845,1639370194458083389),(846,810733703222796349),(847,139102516584605),(849,1540282755446358035),(851,7121289990348245057693),(853,12618036865013211799574),(854,4685909891720541642807),(855,1067479017848799284),(856,139101106339892),(857,14497095849),(859,139102181236912),(860,1139540462392541341),(861,255046176679795867854066466838),(863,1396163716931960851),(869,14765695045),(877,1013427027637223560),(883,15385147574503101579341),(891,3210026236890128506933),(895,1076479072157638852),(896,32039670540121858879045636),(904,21104030009139818081447655068085469228),(908,58337460008965835326136372),(916,314474552969101674194794111049),(920,8458230325794783761826883509592132),(921,1010265461440143036158426333250),(922,2150190453584585897409895756611588),(924,1585335794821406800),(926,1720444883154198590),(928,10469687381),(930,129755862401169),(931,1013431975707672733),(932,1531274456680013892),(933,7379566925379120201744),(935,4686035996358532931639),(942,309521886043794948981476966473),(950,11363649245956354228265),(957,124826276812127629019258942),(963,314468205850118613582657953800),(968,103374594950228149008785430),(972,31434469656952309457125384),(976,421967749342159459622661977500297076244484),(978,12618144956902162350135),(980,12618036868861838114889),(981,139103590318248),(982,2892057),(983,257522661627167870579594682406),(984,1720444885033271358),(985,1540282755446382614),(986,114860497212369227316109380),(987,1720444882952806462),(988,3416421),(989,423386198426435592),(990,3383639),(991,2810185),(992,3383607),(993,4686035998008270356540),(994,3416445),(995,4612172460519632535612),(996,7822288783148149538832),(997,4612235516962065334364),(998,4612235513113774637133),(999,63473212966837899587181743815665393708),(1000,1720444882952626235),(1001,1139536614907257013),(1002,12655038443398636167190),(1003,1013432525396541492),(1004,1540282755446104086),(1005,3383679),(1006,118761551634565),(1007,1013430876934635677),(1008,1067452076055625780),(1009,1067469668241670228),(1010,1134995625105686592),(1011,977380080823631924),(1012,977386677893398592),(1013,869298094524874912),(1014,1139509668281507925),(1015,3121473),(1016,1441187618913329169),(1017,11400551742402673942569),(1018,3579091739247999860758),(1019,4686022494356415168604),(1020,210562987049040),(1021,14496997545),(1022,8301904129064263057570),(1023,8621046651157975999391358970568708),(1024,108209781895510029133750276),(1025,3416405),(1026,7859218307238809895077),(1027,2398355985748044693540),(1028,1391648023146627120),(1029,262470492037476332792855969796),(1030,115465033918161135642271766),(1031,1927609368179343420),(1032,2251609936497372893390938420232236),(1033,1013430876934635727),(1034,3137857),(1035,1013428676904665224),(1036,2398355982998929981462),(1037,153934379532295),(1038,9335079423179290869845),(1039,2576128491667288936085707345477676),(1040,1013430876934578336),(1041,193520556818509),(1042,170978420703280),(1043,11437553318590417354774),(1044,262470492037476332793191841836),(1045,1013430876934242449),(1046,314470321470415540720478142508),(1047,16980344893),(1048,262473514794756239832910438404),(1049,8412697195593711812805),(1050,1787965337157812228),(1051,139102718173341),(1052,13208332683068834390054),(1053,3416373),(1054,139101979771037),(1055,4685968444562810036279),(1056,139100570427549),(1057,869295894495002760),(1058,3383655),(1059,13171443699621292458022),(1060,209461327659056),(1061,15101239480),(1062,139103321890973),(1063,8302007725051375820960),(1064,130855844028613),(1065,14905446628855839596585),(1066,115465033918152339079282710),(1067,869295894495019144),(1068,170978420703292),(1069,1265541735216627734),(1070,3121509),(1071,14020097521897922011165),(1072,972894631259349149),(1073,11437553318590417354790),(1074,226503757905980),(1075,4685765761687045423142),(1076,4686035995257544867895),(1077,2629929),(1078,125908377215140),(1079,274854729019115366590001463342),(1080,1724930340168548422),(1081,15237582613718174720022),(1082,31435650392705809278091272),(1083,31435650401713008532832264),(1084,14093884496543895789647),(1085,32038895664264827462058000),(1086,2941239),(1087,4612235510914550038588),(1088,4612235510914415722556),(1089,1387141674270367780),(1090,123708548489385),(1091,12618144956902162448454),(1092,3099395317541934088198),(1093,1396149973036736550),(1094,56826646987983072070380302455825514500),(1095,4686022487209388245054),(1096,3514711),(1097,1400667318371532822),(1098,89464348029142593159110694),(1099,188572754493532),(1100,3579091739247999860806),(1101,4686035998007800537158),(1102,252559716987521837668862312452),(1103,1711437685778513980),(1104,11363649248705133297709),(1105,3579091739246523301948),(1106,103366958029716177836752903),(1107,65894058146343314493448257),(1109,4612235516959917588540),(1110,262463237744553761983627837444),(1111,3468379737511575330854),(1112,105563585773621),(1113,14228357173),(1114,869295894964748445),(1115,12544240884268099321929),(1116,12080873557),(1117,1026913079789002789),(1119,12544348975607361216585),(1120,1135037963283333292),(1121,14020088513049064480837),(1122,153934379532305),(1123,2398355985748178911254),(1124,98967321485352),(1125,210560839303228),(1126,12101532526851584983081),(1127,68916741666351189388239046),(1128,122060556427421),(1129,16980418724),(1130,105563585945664),(1131,14295834808),(1132,109961632456776),(1134,12349513901),(1135,1585320401457192977),(1136,22078996488),(1137,262470492037476332790507159556),(1138,972891882211819653),(1139,92368641007625),(1140,4686036005155297280085),(1141,10469679158),(1143,20871036936),(1144,1860038328989499447),(1145,26297162157928486757777430),(1146,122113314174702019414515753),(1147,1441220604597878813),(1148,153935319212039),(1149,14497259613),(1150,14905541226988472623148),(1151,153936527171606),(1152,89464237222577360865640456),(1153,13245334237813953413158),(1154,228702781161532),(1155,3579091736498750930966),(1156,10920927395334150496294),(1157,92365487071272),(1158,1616826354777866278),(1159,14228111413),(1160,15369609380),(1161,1013431426488451100),(1162,1441220604597764125),(1163,1013428677307343008),(1164,10920940906132697063462),(1165,124825649627337670324174870),(1166,38386973832966430800666646),(1167,3137895),(1168,2810153),(1169,869298643609600157),(1170,869295895300382880),(1171,257522661627167870579594543126),(1172,1585336894333083677),(1173,12618144960200965808201),(1174,1013428676904648840),(1175,15101141176),(1177,1720444885033402462),(1178,3481959),(1179,1013431976446255264),(1180,8302007725051778171037),(1182,15237906878391454023718),(1183,16980418748),(1184,14227914835),(1185,130856984846512),(1186,2109625640725028683870277619466262),(1189,1139516821281816738),(1191,1720444885033402430),(1192,1134992872366907446),(1193,1134992874849968189),(1194,9298059818841827450941),(1195,139101174431925),(1196,170428463505427),(1197,89464348029149190027550728),(1198,828761848916754589),(1200,1139529467276402889),(1201,7121298999746992775313),(1202,1909596069181636702),(1203,139102919524565),(1204,557138912105502405674942070848),(1205,1022632168259496368033604354070),(1206,11437229051169969717255),(1207,14966907014),(1208,208924121587772),(1209,1720444884831576111),(1211,1072180899670766655730818007062),(1213,238048629997628),(1214,828759099802173573),(1215,119687567288493311217205314),(1216,16980418780),(1218,14020966716625669070893),(1219,1396163717401862197),(1221,1026929028479910053),(1222,869298644079050780),(1223,13134568226422474448964),(1224,980480551227314684194674253890),(1225,210015244607582),(1226,107598235323386772274356229),(1228,881516070503235683983752314957),(1229,945889557857517472536567668758),(1230,14094897809210108289103),(1231,1441221708136063035),(1232,99135754568059523376398344),(1233,108312969494662),(1234,1333122667058085893),(1235,881519697280694527872081698889),(1237,14094897809208564785231),(1238,119688268305299409180672066),(1239,106114750791696),(1240,1544804499364626494),(1241,1603340298196131908),(1243,1855536379099578448),(1244,37887298265750795507885342006801834129),(1245,932341890627543180),(1246,269902968788186869195566759980),(1247,14020088513050138288205),(1248,1842020080779714564),(1249,114852565098902885036040252),(1250,23689609224),(1251,15385147574503235821645),(1253,119860593524822),(1254,4686022485558174400572),(1255,1540298698834763798),(1256,31434469665959508711882760),(1257,4538335942979625869334),(1258,4685968442362645954608),(1260,99135754586070623149162501),(1261,37782510954696409709248534),(1262,12618036868861838041110),(1263,119989097627488584571437060),(1264,89464348038150891455676424),(1265,279253416017051656),(1266,139102516682909),(1267,1012738319093439253098075930628),(1268,106115624304785),(1270,14094249317802137567326),(1272,272378244514564324466885181462),(1273,14094388902452215398462),(1274,1026939476592099460),(1275,122408425186410819356295234),(1276,119688342092277903713206338),(1277,38386973832974677137874966),(1278,129757473218736),(1279,1616862093402554430),(1280,3579091739248268337174),(1281,563003285842878486),(1283,1540278906820018231),(1285,31133566520765789206003734),(1286,4612235510914549817373),(1287,119860593524790),(1288,13135149190774271000612),(1289,14093884498192558989367),(1290,38388006841624610166202397),(1291,119860593524838),(1293,28412966863738020437475350),(1294,12953551029),(1295,31133566511758590756855830),(1296,14093884496544365551703),(1298,15369674953),(1299,1139540462862344349),(1300,103670074941846170930438166),(1301,14093884498193632993367),(1302,16980386005),(1303,153936527015953),(1304,14497259725),(1305,828755251309977736),(1306,106113677393948),(1307,1400686560898859058),(1308,1013415480079679516),(1312,14020088505352482988085),(1313,114859316620739711664037924),(1314,14905446628856040955950),(1315,6198808639032118452264),(1316,123157382692949),(1318,12349513891),(1319,13134550211474074664996),(1320,125356405981269),(1321,102266461036706),(1322,131405666918574),(1323,31133566489237843035340822),(1325,123155772080213),(1326,10470015061),(1329,21103644603738430964414112925221240876),(1331,32039855016569795229794310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755935,get4 s2755935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c33786ad0d11 0x92c49f82ec89cf 0xe5a176c08f09ce 0xa6c44885490812) (w 0x17340f885690ade 0x1e0c2e6c11108d2 0x9643c283730f02 0x274125893f011e)) (q (w 0x1e2c454c08b0102 0xbb41b18a5b0da6 0x12dc47942ed85ae 0xa8225bc09d0f5e) (w 0x9c17942ed85da 0x77c2478105003e 0x229c1ae893f09c2 0x139c12583fb0b1a))) (q (q (w 0x104222401f811e 0x1e2c4548708804f 0xa8400f8a5b0da6 0x44452b401f85da) (w 0x1d843ca879d05db 0xa7c1c189fb0dbe 0x139c1258373127e 0xbb43c1429f811e)) (q (w 0x1d541b9893f0f02 0x1b4c384824b013a 0x7c150829f14b6 0x92c01181de803f) (w 0xa84475802387e2 0x21c335429f803e 0x19fc2e6868085db 0x21c040809d0d06)))) (q (q (q (w 0x96417683730116 0x7c011829f14ba 0x23aa14fc2a1011e 0x3242154383816e) (w 0x11162b581f087f7 0x1a04088846b1289 0x21c04e87d311b2 0xbb4047825906e6)) (q (w 0x7c1c180b714ba 0x29200fc29f0542 0x1f043de84fd0056 0x10ea015c5810b0a) (w 0x2de12c84990256 0x1bca095c7ed1491 0x7c37a800108ce 0x1bfc00182ba853f))) (q (q (w 0x109c1a2894305aa 0xdac09b848d14a6 0x1abc45c83f10702 0x24bc19f84df0472) (w 0x22e41f884cd074a 0x4ac00f808d0d22 0x1ba414f8a508473 0x137a11cc08d0472)) (q (w 0x10d41f884cd0fc2 0x4ac04682391172 0x23c0fc81e08257 0xb9a047c01f0256) (w 0x23c09581f9125e 0x1e440e41e1803e 0x77447580e3059a 0x7e4047805b109a))))) (q (q (q (q (w 0x7e0f0801f0256 0x1e620289930775 0x15fa047c8fd04dd 0x289a095c3e107e6) (w 0xce440841e187ee 0xf741f686728473 0x25f40b98106853f 0x62c0ae41078276)) (q (w 0xfa41f886788317 0x5be0b7815c8543 0xb36109821f0a9d 0xe5c12f837b1139) (w 0x143de88f10b52 0xc41cd42e7813a 0x34008828e8707 0xac615982b1061a))) (q (q (w 0x1832159c833071d 0xe6c40686510672 0xec16287ba861b 0x139e28c85e68673) (w 0xce22c6c09b1035 0x61c3db43398136 0xc36186880d072e 0x266a2e6c3f711a1)) (q (w 0xe0c173460d813a 0xb9e3de809d0b52 0xa26144828b110d 0x476076846d0239) (w 0x186c514856b10a9 0xc32145c40504b2 0x13dc186c7bd0fb6 0x9bc12a88528707)))) (q (q (q (w 0xfcc30a456b84e6 0xde41cb465187c2 0x15e06280568d5f 0x208c20d89291321) (w 0x97c085888a8f5f 0x1f4e050896c8f6f 0x1db230ec6cb0c39 0x21141bb46cb9012)) (q (w 0x1f86042866e86ef 0x9ea3f6c1971129 0x23120fac1bd03ea 0x2143354809813a) (w 0x17d42a389a49023 0x11a407681b10642 0x12e444341b18222 0x17ac28787bd0eda))) (q (q (w 0xf416c481b8bea 0x3b423489350262 0x1a2433f856d084a 0x714088808503de) (w 0x214340481d813a 0x2136042867e9067 0x2794408881d1065 0x20763d589e50fc2)) (q (w 0x7140d884e50ed9 0x20e42fb890089cb 0x25f423a84e08bef 0x1aea083c1070276) (w 0x1c543b081c5013a 0x1d5c06b879488eb 0x3644c040d78e16 0x94c3d040d9890e)))))) (q (q (q (q (q (w 0x15c428789871142 0xe6c3dd85cf007e 0x2256161809d038a 0xb8a44ec4bd0715) (w 0x12d423048a791c2 0x12dc25c88f303de 0x12de0fb84be88c3 0x20e2142c5fd0509)) (q (w 0xfcc28948a98222 0x1234159451387c2 0xd32159c96709be 0x27423042918522) (w 0x118245ec11108c3 0x238a468c1110586 0x6c437448d986f2 0xd7c40948db8d9a))) (q (q (w 0xace1f482b31027 0x41a1d9c35f0765 0x2342083c1fb037a 0x1fcc27248e188d6) (w 0x1fce16688f489cb 0x23b61a983cd0839 0x95c479c19904e1 0x96c47947f38fe6)) (q (w 0x6be0d7815c91e7 0x106a2bdc57b0d21 0x3763ed87bd01ba 0x24c610f819d04e5) (w 0xe6a2c7c4f50b1d 0x1ea416184b5005a 0x24ee1a982f8805b 0xde429c88790b55)))) (q (q (q (w 0x1ef43d4802d0962 0xb63ed8993108a 0x20d204fc09f13bd 0x17043cb49458052) (w 0x60c2e9494788e2 0x251c2e088390ae6 0x22403f85028307 0x12d41c9845c928f)) (q (w 0x117604485008727 0xe6a0c4c18910ad 0x25263de85a908aa 0x23324a6c1e10ced) (w 0x33c36348cd8586 0x25b604e861a92bf 0xbaa4bac6970599 0x1aaa4bcc2f30066))) (q (q (w 0x27c24d4437886e 0x94c311854d0a02 0x126e01f89d8813f 0x25f604d82cb0735) (w 0x11e2351c37b0d45 0x118a23cc2c30792 0x7a6422891b03d2 0x285a231c91f0b25)) (q (w 0x75c0a04593881e 0x236c3ab413d827a 0x96427241418eb2 0x1d5c36686e90ec2) (w 0x279440841d78eb2 0x279441944e58d8e 0x247e47088db8e4a 0x50423d80851299))))) (q (q (q (q (w 0x506272891f0e36 0x1bcc37488e10d85 0x1bf20a0c14109cb 0x5043708141103a) (w 0x1b7c05b88948283 0x1b5c36c86d51216 0x35a05bc1c5000a 0x35e08883b508ea)) (q (w 0x1e74145c09d0515 0x1b4a05bc0b701ae 0x75c05b878311c2 0x11e205bc4e50282) (w 0x176c06bc7bd108a 0x21dc20d803b007e 0x13fc2a941d78586 0x3c412a825b0346))) (q (q (w 0x83c21f826f04e6 0xee426f84e308f6 0x16042ed85eb082e 0x75c1a98357005a) (w 0x242c36f843108ce 0x1b5c36c86d50d92 0x173c2a3895a805b 0xde440d8887090a)) (q (w 0xd4c30285ab148a 0x21dc41a850106a2 0x1fc0448113021a 0x1c3c38a85f7080a) (w 0x11ac16180050e16 0x14fa1dac4cd008e 0x14ec522811d0c3a 0x191404d81790a02)))) (q (q (q (w 0x224340838307ee 0x1014023808500fe 0x1ad43c6879d08da 0xb41da87430f2e) (w 0xb605b81410e12 0x26c01c82cb0f75 0xb405b8702823b 0xde41df8898805b)) (q (w 0x50604189c105f2 0x28b405b802d0dc1 0xd4c0a087ba805b 0x1b1404e891c816f) (w 0xa1416186d30dbe 0x11ac45e87148707 0x50433743b58586 0x1eec45e80050e1e))) (q (q (w 0x101443b835306a2 0xed402382c308d6 0x22f4384802d0d3e 0xb41c182c308d6) (w 0xe4c43e81ec8283 0x1f6c4cd43838972 0x2943ce851d1452 0x1e0c142870d013a)) (q (w 0x50401686d7008e 0x11dc51489ce8283 0x20a21c9c405013a 0xe4c381447584aa) (w 0x1d54142876108ef 0xb60a08759005a 0xb601683a10565 0x50636f82590d89))))))) (q (q (q (q (q (q (w 0xa16264825d09dd 0x10a2159c2991365 0x89c43f447981aa 0x42c0874485879e) (w 0x97c08a83368217 0x8be11781b6821f 0xcde49287eb0ffa 0x13963a089670ec5)) (q (w 0xb0c453809d0e09 0x10c3f1876908ce 0x13344b387510caa 0x139400f836b069e) (w 0x334064842709be 0x1bb2272c3dd0852 0x14fe375853b803e 0x1a922a9c299131d))) (q (q (w 0x18522fbc6a9003e 0x11c4e2460586ca 0x187600a80a48c2b 0x1d0e08b82cb08c1) (w 0x1e660ce82210f31 0x1f8e1108215103d 0x13f44ac861d0a05 0x1ff62c085850f82)) (q (w 0x176c05280670835 0x19e04e88f10a3a 0x7c430e89450149 0x179c2b8852712b2) (w 0x19c20182f90a36 0x8540cd854d0aa2 0x280c13782710442 0xa44714067813a)))) (q (q (q (w 0x100c30e80a50a36 0x13f42f1895903e2 0x16142c487c111e2 0x27450180670b02) (w 0x154c2e287a88053 0xf9c1c4406786e6 0x3920cdc4f30562 0xef417c40e5844a)) (q (w 0x1c1c00f87048563 0x206e0848a0a8b8b 0x168e2ff85a30935 0x129e17d831d094d) (w 0x3822fbc84b0bed 0x175c206481d837a 0x141416082dc881b 0x113e06f844e85bb))) (q (q (w 0x21b2282c4970819 0x8fc2bd45d781be 0x37c488457b8d22 0x22560ef869090fb) (w 0x7142ae87ff0ac1 0x209641281ec8fff 0x19a2488c1fb125d 0x19a613982230192)) (q (w 0x37c107821d1129 0x22561ed842881bf 0x231a48ec2210c45 0x140248fc1c5043a) (w 0xe624a2c0810116 0x1fc27c494d8962 0x10c40c0812489f3 0x1e744688714824b))))) (q (q (q (q (w 0x1f1452141818efe 0x21140c148d19076 0xd441a9851d07fe 0x119c45380a50f76) (w 0x28cc33241838586 0x4240c180350086 0x1d3404e84610307 0xe843c586fb03f2)) (q (w 0x1dfc161879508ce 0x260e3b883a30ec2 0x35e01f803b01ad 0x1fec3ce89830e29) (w 0x6024c1c6fb0202 0x1b7c1d1876108d6 0xd4c1e5841c8303 0x6060c0879c9313))) (q (q (w 0x53c0b481730681 0x2646470876082d3 0x1e741c68169100a 0x60438a877f0dbe) (w 0x1e720b4c9830ee2 0x1dfa402c77f11c2 0x71408881ef013a 0x260e36f87150f3a)) (q (w 0x224400823b0f29 0x260c2b68543126a 0x21434448018dbe 0x265e40287149307) (w 0x200636f88010ec2 0x274441855f0149 0x266e1da879c8abf 0x201a0c0c1811001)))) (q (q (q (w 0x2f43964801843a 0x2f6360820f043a 0xe6c26b83cb12fd 0x1ef43188835129a) (w 0x157c2ae850f0076 0x137c3d380bd1106 0x1d343d1838f088e 0x2f607e809d01c6)) (q (w 0x1ef4318894d09a5 0x1cb207ec55d0a1e 0x220c107821d0d4e 0x11243d3847b01fa) (w 0x2f41dc838707ee 0x2f604e80e30d82 0x2f43ca81830d75 0x1fc04280890d12))) (q (q (w 0xb0c25f83a10f16 0x1e743a688d70ec2 0x1dfc38a809d038a 0x187403f809e817b) (w 0x15a428f8631130a 0x234412b850f0b06 0x1e9c10e88011106 0x38c3a687a3106e)) (q (w 0xe2c1dc809d038a 0x7ec25e872d1306 0x1dfc3ce8715017a 0x100c1a88906817b) (w 0x45c42d80a48307 0x5fc23243878076 0x15b441284b5126a 0x45421d825703e6)))))) (q (q (q (q (q (w 0x2f40c041f3813a 0x278205ec77102d2 0xf9c0104169808e 0x60634b87f28043) (w 0x21da153c30f054d 0xf8c1c54447808e 0x1a3c08888468abf 0x1ffa353c4690862)) (q (w 0x7143b686a7053a 0x1a9e1bd88d8853b 0x1fda35dc4050f85 0x185420d47c393a6) (w 0x10bc1b287d68c2b 0x27fc05447f38852 0x1afc1bd8a369003 0x5241c5437b839a))) (q (q (w 0x1bbc20285a90bb6 0x4441d186210df6 0x1b8c0fd86c3005a 0x3d604e853f01ea) (w 0x17ca0a4c19302b9 0x14ec37c41938bc6 0xefc2a487a48a77 0x208c3ea866d00fa)) (q (w 0x3d44f2861d082e 0xc1c28e85db0f56 0x1bd410586ef080a 0x1bac37981110df6) (w 0x1be436186e90a76 0x7f428586ed013a 0x14ec37586e911ae 0x25843eb863481eb)))) (q (q (q (w 0x1f9c37586f907d2 0x1b8a105c6e90a76 0x12fc30ec1fb0726 0x1bcc3f386e10df6) (w 0x1bbc29d80f50dda 0xe4c37940f58416 0x206c083420b8df6 0x12fc04e80d90de2)) (q (w 0x1bec20280f50de6 0x1b8410586e30a7e 0x1eac01641078df2 0x14fc07a82d7020e) (w 0x2dc22341078df2 0x1944336832f008e 0x11ac161898107ee 0x1bec20286f50dca))) (q (q (w 0x1be429f802d0d86 0x2de37980f505ae 0x2dc370861d0de5 0x1ada05bc6fb020e) (w 0x17ec26540f586d2 0x2dc37641078ae2 0x82e1af8604816f 0x14fa1b4c89d1095)) (q (w 0x2dc37786f9145a 0x33c19187f2816f 0x22f415e82eb119e 0xe94497836b0a16) (w 0x111e37886c308d2 0x1ba4265c8e10dc1 0x1baa223c6c3088e 0x7ec25f83a10e32))))) (q (q (q (q (w 0x12243eb453b8d22 0x238437480cf0a66 0x1bb437986c30dc2 0x111c376453f8a76) (w 0xaa43eb85be888f 0x1ba41d2853f088e 0x14ec36186e111c2 0x522223c6f30dda)) (q (w 0x82425684ab02ea 0x18c44bb86268293 0x14ee45c86ea82eb 0x18e42b885c90c9d) (w 0x12ac24a8a2b0c7e 0x231432481c106da 0x1bcc08883070a3a 0x10140fd86c3016e))) (q (q (w 0x14fe285809d0df6 0x14fc37488e10de5 0x1bb40fd86c30a16 0x18fc08386388a7f) (w 0x14fc25f410789da 0xf3c1a789b68a7f 0x1e9433684ab0f7a 0x1ca416188b5092a)) (q (w 0x1bb420280010fce 0x1a4437a86e10de6 0x7ec29f80b70df6 0x22d445c45bf837a) (w 0x181629f86910fce 0x22d42ed85670cd9 0x1bcc04e84051292 0x6f42df86e10dda)))) (q (q (q (w 0x2dc37d869103f6 0x132e26586f28b7f 0x16fe37685bf0d86 0x248a30ec6250f61) (w 0x31c312c7eb035a 0x18943024649916a 0x1f9c45c80c70d22 0x1fd2302c53f0b7e)) (q (w 0x18142858625813a 0xf1c376840506e6 0x2dc37d85bf0fce 0x27430e450b8a7e) (w 0x111c377453f880a 0x252c49f44478a16 0xec41a41ad835a 0xf7c29d403f807e))) (q (q (w 0x1bbc10586ef07b6 0x10143a786e08417 0x111c371820b0dda 0x20c2105c0b70df6) (w 0x7044b1401b8036 0x10b4105842887b7 0x20a411082608417 0x13bc49981870fa2)) (q (w 0x9862bb857d0982 0x1eba277c0550b55 0x1304242450b93f2 0x13e604484f88a77) (w 0x62a06ec40501b9 0x19ea0b5c20902d6 0x5c151418b810a 0x1b3c00f86d0802f)))))))) (q (q (q (q (q (q (q (w 0x15f60d089148547 0x136c0be83131051 0x26142bc827304de 0x59e10081668b7f) (w 0x1816041858d1069 0x884136816309a9 0x1ec40c389328c9f 0x27444981f0830f)) (q (w 0xfa414f465186e6 0x144e1f48512853f 0x210a154c39f0551 0xe8c156469183f6) (w 0x1ade23588cc855b 0x59a0a4c16b0291 0x11c4274416788de 0xb660e282d882d7))) (q (q (w 0x129a188c4970621 0xafc0c144a7864a 0x5a623581688307 0xe1a013c1a1004d) (w 0x11c06b43878132 0x9864c9826081af 0x6a274c3270b7d 0xfea00dc385064e)) (q (w 0x14321fdc3df081e 0x11c42ad882d0fc6 0x8840cf450d8932 0x6e4e3801a833f) (w 0xd322adc85102d9 0xea426b434d86be 0x7c3b345bf8986 0x27438546f18eea)))) (q (q (q (w 0x29404c82328e33 0xf161a983c48f5f 0xee3d7803b0465 0x1ffa3d7c15f087d) (w 0x10944418131002a 0x175200ac0ed0222 0x281a3e8c2591196 0x115622a84531362)) (q (w 0x214c47a891d04e1 0x149c2c5858d128a 0x78c327810a84e3 0x7360e681cb0966) (w 0x7dc35080cf066d 0x1ba638d808d0dd2 0x10a23ebc0d31055 0xe841f880db0b26))) (q (q (w 0x164e3bb801f0ed2 0x108c272835f142d 0x1da41d0831f0b26 0xfc43ef8777003e) (w 0x1ddc00f87690742 0x7b40e681f0863f 0xb820e6c00504b2 0x2252153c2e3054e)) (q (w 0x25b43be4423881e 0xb4c0a7817089cb 0x4e40b689fd0696 0xaa41b586db055a) (w 0x12c44f9855a8b27 0xcc1ce892d0866 0xdac2c982bd12de 0x18fc2b7889107fa))))) (q (q (q (q (w 0x1d7a1cec3a10ae2 0x212c3cd839d13ba 0x2743d9876f04b2 0xe762b7889107fa) (w 0xe841ce81fd097d 0x99c04e87b30ede 0x13942b7889107fa 0x16c314439d8df2)) (q (w 0x1d7c3b784670f26 0x1dbc497879b09a2 0x10ce3be86dd0f3e 0x52e12c83830295) (w 0x2aa1c1c84b0865 0xe74042868707d6 0x1cac3b783a10f4e 0x1df40fc86f903f6))) (q (q (w 0x18a436e83830e26 0x2ae36e838303f2 0x27402388f109ed 0x23843cd438384b2) (w 0x10ce1f58428873b 0xe763be839d0155 0x10d4054849502d9 0x139411d879289cb)) (q (w 0xaa40f8856d126a 0x1e9c3cd82590222 0x1d7c1d0809d06d6 0x13963be80ab073a) (w 0x13de1758323119d 0x2922c9c0410a11 0x149436dc2f1006a 0x7c4328856f057a)))) (q (q (q (w 0x1df412c8111013a 0xe941b587a70f36 0x1396272876f0156 0xe76272839d0ebd) (w 0x139605588e10ef9 0x24d42a1808905b1 0x1e7e0f782d98ada 0x71405b81f7066d)) (q (w 0x1cac35e81ef0fca 0x2ac0888413073a 0x1394497875e8fbf 0x18a411d876e8fcb) (w 0x7dc37c82d90f26 0x1cac05587df0fca 0x13943af83a5073a 0x2ac04e877c8157))) (q (q (w 0x163c15340ab8f36 0x2ae0558712854f 0x2be05783df076d 0x4821cec45b1019) (w 0x372090c5710b16 0xede28e85270bce 0x249a04fc43b013d 0x274221dc2cb0142)) (q (w 0x263450e44e58342 0x163e04680b7010e 0x1cac3d386ad0e25 0x163e05587890b1e) (w 0x1c02314c0ab0f11 0xbfc37646f9932a 0x1c7c043867b011a 0x214c085891885ff)))))) (q (q (q (q (q (w 0xdd41ac828c8217 0x1ec17b82f50782 0x149c14c81a1014a 0x14ac11985b5010e) (w 0x11c0458081106a 0x72c103826d08da 0x1de4311810b098a 0x10d404686ed004a)) (q (w 0x11c2a3895b0b16 0x2514045808108da 0x1c1a103c7070e6e 0x251410382150216) (w 0x151c4ad87790e6e 0x22c040846d008e 0x42c47c87068217 0x8c33d410b8a4e))) (q (q (w 0x47c085877d010e 0x23437680250ee6 0x8c3b9410b886a 0x21c376867b004a) (w 0x1df421a811f011a 0x12d409386f88047 0x26b445b420788da 0xcc40178207106a)) (q (w 0x170c2fa861f0b7a 0x22c17f810b0b4a 0xa643bc87370102 0x49c533402f8046) (w 0x13a103c431058e 0x12d445b404f8466 0x1422146c12707a2 0x16cc1ac82c78342)))) (q (q (q (w 0x13c018828d0ae6 0x16f445f8331040e 0x16942e185f50c3e 0xbfc017810b004a) (w 0x11c04686ed0046 0x11b421a87790e6e 0xcb416940238532 0x10140c3402f82ee)) (q (w 0x13e2c688888063 0x42e23e83d10eb9 0x1d3a0bbc2bf1341 0x1b8409f8207880a) (w 0x111c08f81fd0dc6 0x4fe37d80b70996 0xa3610a81cb118d 0x1e42015c09d0055))) (q (q (w 0xbe217ac7c10f7a 0x21a401587fd07aa 0x324336869d04de 0xff420584090416) (w 0x1bec04e82590e9e 0x1b9437a83a10dc2 0xae22386e3016e 0x15c4228863f0ba9)) (q (w 0xdcc22a81f10ca2 0x1bcc105c259013a 0x437080b70982 0x1bac22386e30dea) (w 0x25142a7402b8056 0xae01586fa85ef 0x1b0a0d7c1b9035d 0x24e2015c02b027e))))) (q (q (q (q (w 0xac376413f8192 0x1b8410386fa8057 0x1bbc22386e3016e 0x73a015c6ed0056) (w 0x2de110819d1092 0x3720dcc81511e5 0x3762c085890bc6 0x1d22073c0e70f31)) (q (w 0x96413742ff878e 0xcc62ee83c4865b 0xafe1a882bf10ed 0x16ea182c3050661) (w 0x2262198c3510582 0x176a1acc3ff06f2 0x2644a240d781ae 0x59e0b384d686eb))) (q (q (w 0x14321e2c3510835 0x13043d8864f0812 0xc4c269441b892e 0x13fa20ac3cb082a) (w 0x8bc140444784ae 0xfb44e5422f84fa 0x8fc01543dd87ba 0xc5618a88c2847f)) (q (w 0x13a1f6c0230ec5 0x13e220843f062e 0x152a048c9a50121 0x110626481cb04ba) (w 0xe2c1c783a3056d 0x10143ec88c688ab 0x48444144b59452 0x163c3b741218a1e)))) (q (q (q (w 0x98c11744c58efa 0x7dc52681f7124a 0x132622d87a4845f 0x21ea117c22f0055) (w 0x89441644cb8082 0x21fc50187cd0fee 0x5ba27fc4050982 0xba442b8691031e)) (q (w 0xa0414182090292 0x7ec0de881d097e 0x16a408887688293 0xf5a0b7c405013a) (w 0x135420a80e50eda 0x5bc313855d0bb6 0x5e4260861d04ba 0x19e41228923098a))) (q (q (w 0x1a943b5820f010a 0x1d8c202809d038a 0x27a44628654831f 0x18740b782510a3a) (w 0x1e7a0b7c405013a 0x1da43b382098222 0x63c0b784c5127e 0x1dc43b1809d038a)) (q (w 0x234367818f8e0a 0xb643ca45098292 0x274088886d03de 0x1e7436f80bd038a) (w 0x14361c087150efe 0x196c0e0836d13d9 0x12442ad452b880a 0x20dc1c6836d0f36))))))) (q (q (q (q (q (q (w 0x21416c865d0d02 0xe5c2588a250a56 0x1494448863f118a 0x10141d1856f0ae2) (w 0xbc0394397813a 0xdb44f484ad1246 0xedc167402f8382 0x20243e68a030f76)) (q (w 0x1304017865d0082 0x21434089e50f36 0x1ad404e8405086a 0xe5c2b2402f8f2e) (w 0x1e3438c81c5059f 0xb3a248ca250e16 0x1522167c1c5013a 0xde40988415007a))) (q (q (w 0x178c318839b0d46 0x143c3de86170a86 0x14ae2ae85610ac6 0x71c1c583b909fd) (w 0x11a407684050a56 0x1a4a27fc4c10862 0x143c462813501ca 0xe6a295c5270a8e)) (q (w 0x152e2e7863f073a 0xf42b1c07f0e69 0x143c29580e5038e 0x1c4c27f810d0a96) (w 0x99c042866f13ca 0x11a40768405000a 0x11ec3a2403d8e1e 0x2314190864b135e)))) (q (q (q (w 0x173c2e385270f72 0x3b4202803d0fb2 0x10c4234804e807b 0x116c0518130809f) (w 0x1ef43ed88871442 0x149c2a3804f0bd6 0x12cc04b846901da 0x150c3f644ff8972)) (q (w 0x148c24a845b094a 0xc840278a2108f6 0x173c2fa863f110e 0x3b425984b909fe) (w 0x222227fc09708d2 0x17d4190868f062e 0x106417c452b81da 0xde41dc8161034a))) (q (q (w 0xe2c2818555026a 0x13e405186170bc6 0x1db42f585f30112 0x149c2a3850f009e) (w 0xe0400282670a56 0x1c3c218846901da 0x61a027c0970136 0x17ac260804f0fb6)) (q (w 0x283c3478713065e 0x19bc1f1829313ca 0x2141c5838d1462 0xe04167803d09fe) (w 0x143424884050746 0x13e11781490a12 0x1f4c4c38251005d 0x13c38681c5072e))))) (q (q (q (q (w 0x524284850d0922 0x8340db402f845e 0x83c042827f0cd6 0x1e82027c68d1106) (w 0x143c02780f101e6 0x94412f825d0a96 0x1b64202898703de 0x13a078c09d038a)) (q (w 0xa14128825f09e2 0x224431f86a310aa 0x15a42b785711076 0x27436c840501e2) (w 0xb2c08b88ae809f 0x1b1436a86d7009e 0x14340028405005e 0x8bc0a48509144a))) (q (q (w 0x65c3158014805f 0xc0423482d91116 0x1b4438387770222 0x1434512802f0eea) (w 0xbe11781490a12 0x58c3db82030995 0xb6400a813108de 0x11a40d88301084a)) (q (w 0x164200ac11101da 0x122c1a0404f85b2 0x3c613a826304ca 0x2742d4851d1011) (w 0x2343a840f3880a 0x194c079875282c3 0x3ce38186cd13d2 0x135407284151379)))) (q (q (q (w 0x15742ed82c906f2 0x16a44578a1b0c4e 0x1cbc3a98405013a 0x44426081c50eb6) (w 0x1fac07880f28407 0x543ab8203041e 0x1a8413387590222 0xbc366822f0e06)) (q (w 0x94429f875281e7 0x83604286768407 0x3ce01780f30ec1 0x6f414082030ec1) (w 0xbc38180f303f6 0xa0c122820c81e7 0x13ca101c1fb037a 0xfcc25284ad0686))) (q (q (w 0x26040d6848707c2 0x1a840468751005a 0x1544fc420d8ea6 0x1d7c101820c848b) (w 0xbe017822f01e6 0x213c4b780331259 0x2343b2403386d6 0x1d840a4850c81e7)) (q (w 0x1c12101c22f121e 0x7441f383ef1172 0x245c507420d885e 0x14cc21783b1041a) (w 0xbc384836306d6 0x5450b420d845e 0x156c1a5857f0bde 0xfa401982eb055a)))))) (q (q (q (q (q (w 0xe941b5842f0762 0x245c33942658a66 0xdac21783b1011a 0x99c1328533074a) (w 0xfbc45942658292 0xdac217826507ce 0x28940794265874a 0x4440f782d90f02)) (q (w 0x1e0c04e86d3038a 0x83413282ad8ee6 0x80c117802f0292 0xe8437487508293) (w 0x103c0cd420d84ce 0x19dc1f5847901b6 0x1d6400a8757010a 0x1acc36686e90ea2))) (q (q (w 0x5241018755041a 0x1c0c133822f005e 0x31c33b402f8292 0x1da206dc02f010a) (w 0x1d9c0e2809d0412 0x5262e286cf0ec6 0x105a0cdc1b11065 0x1c3420283210326)) (q (w 0x3b40cd87090e0e 0x1e0424887748337 0x20444f2850d0336 0x279423d83b907d2) (w 0x235c13b84e109c6 0x7443d5808d0292 0x66e04686ce8293 0x1d92101c08d0ec5)))) (q (q (q (w 0x1dc2106c08d019e 0x834046870502de 0x2894262819b0406 0x2340c7416f84ee) (w 0x63e0cd802f041a 0x36c0a4816f11ae 0x234382416f805e 0x8be06a87e0841b)) (q (w 0x1c22132c0c70cf1 0x31c3404277855a 0xab400a803c855b 0xf61d182670922) (w 0xf601e80c70cd5 0x19ac33780150d01 0xb6606382cf8cfe 0xc062868267044e))) (q (q (w 0x1e4c3cd80150e25 0x33c13b43218dba 0x143c31882ad10be 0x71413380150eda) (w 0x9dc06a884c855b 0x143415687750922 0x14ec16c42ad8602 0x1c1c1178277080a)) (q (w 0x8be2868267055a 0xb3c01e80d504ed 0x1b4404e850d04ce 0xc84042822f0d8a) (w 0x5240b7818f0a1a 0xf606d802f04ce 0x526042808d04c9 0x5be2568a550949))))) (q (q (q (q (w 0x5260fd88d70291 0x12b40b782e90311 0x524017416f837a 0x287201ec0db007a) (w 0x36e1e386bb041e 0x296a0a4c4951181 0x24bc06d81db047a 0x36e0fb88d7098a)) (q (w 0x5bc3e488090d9d 0x1f2c2f3847b0a4e 0x31c33c83cf0ace 0x36c3828765080a) (w 0x131425f892f0982 0x297206dc1f711ae 0x235c06d8771018e 0x12c444740db83ee))) (q (q (w 0x36a0b7c4050fea 0x36e01581f712ae 0x202410781f50d99 0x944293887f0e96) (w 0xf3c2b3888f0bce 0x1d7c26080c70cee 0x1d5420281f70bfa 0xe9a0c4c7030742)) (q (w 0x1d8425b8189019e 0xbc01e802b01b6 0x1d8c063874081b7 0x7dc06d875311ae) (w 0xbe017803d0056 0x2ba01ec1c50411 0x35421940af881e 0x36e0e4866081ab)))) (q (q (q (w 0x1c420c4c32905a5 0x234015418f8796 0x7d6044880a8393 0x8264798a450ad5) (w 0x177207bc07f01ed 0x1dca117c41711a2 0x225c1cd423d803e 0x214038866e84cb)) (q (w 0xab6351860484ef 0x1c52167c367085d 0x8842a842d9880a 0x19e400f867a85d3) (w 0x96012802a8603 0x19ba190c1f70391 0x11741044329941a 0x108440a87b08413))) (q (q (w 0xd9e1628a668683 0xa321cbc3ff0d5d 0x8f43b2428d84a6 0x6643658482847b) (w 0x15dc4378607028a 0x13b41d4831b0676 0x227c4b884d51426 0x130409086310c7e)) (q (w 0x96410e81c5000a 0x83c2834121899a 0x1b3a0a2c3c70e62 0x19ea18dc6cd0532) (w 0x22c0e643b187ee 0x173c2c086270ae2 0x96404e8a0705ea 0x9640b741cd86e6))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c52386dc87cf 0x1c7c111867a8833 0x1096439851c8843 0x1dd21f3c09d07cd) (w 0x34c16743ed87da 0xb3e19d840c81a7 0x22b2206c68b0e39 0x23cc4ac88f90116)) (q (w 0x162c2b88527133e 0x2062219c259000a 0xefc500445d832e 0x81c3b1447987fe) (w 0x12461d187528917 0xa96040808b0549 0x105a25bc4910ec5 0xf2c4e1426b84d6))) (q (q (w 0x13c6017871a8997 0x13521d5c3ab1051 0x23ba0b2c22502ca 0x7e40154225808e) (w 0x1d4400f875289e7 0x123415d44ff9096 0x13426f8981125a 0xcc16a841f0006)) (q (w 0x24bc3108137068a 0x103c0064033874a 0x12b40c68492826f 0x4dc15583250ab6) (w 0xe94026892d102e 0x42019c03306d6 0xc940aa828f081e 0x4e44a189fd02e2)))) (q (q (q (w 0x25bc40b82eb11ca 0xe94497836b0066 0x205c09c89428067 0x24bc01983450696) (w 0xb4c4fe4033874a 0x5b4249818d029e 0x2272026c36b119e 0x18fc509862907d2)) (q (w 0x274015861b0ae2 0x12fc3a9870303f2 0x1d841fe84130742 0x4de01780330e36) (w 0x4e625f81f90391 0x7c055874f0e05 0x1c6c09b87510ea6 0xff401780330ec2))) (q (q (w 0x134410587028067 0x1d643ad802f0e36 0x1d4c00f80ab0982 0x4de3b083a10ea2) (w 0x19da0a7c7510272 0x53c09b808500e2 0x4dc25f81f90056 0x4dc1d28138826f)) (q (w 0x53e0fc81dc8273 0xac0fcc0711305 0x4e43b880bd029e 0x247a155c137074a) (w 0x86c37b42d384b2 0x27416986290542 0xdac213870504b2 0xe9420988850056))))) (q (q (q (q (w 0x4e43b189110e3a 0x4e615581370066 0xac34e886904ed 0xee41f5802b1162) (w 0xaac48886350ff6 0xcc09b8139074a 0x18a41f486348557 0xcc20981390556)) (q (w 0x94c2234033826e 0x34e1f780d2826f 0x4e6346864905d9 0x2202155c1f70055) (w 0x19ac1ab8345879e 0x6dc0e082310c8e 0x83c260802f0d1a 0x27413242318dbe))) (q (q (w 0x1b44362890b0586 0x1b4c1e7802f0dae 0xb4368434b8cd6 0xbc21a86dd05ae) (w 0x4e419086ce881f 0xd1a09cc40f0d9e 0x12b425283430256 0x1b544c08487035a)) (q (w 0xb5c34686dd0272 0x83c07b412b805e 0x22bc0b289e9022e 0x28bc0158647038a) (w 0x149c28787c503ee 0x173c2e3864901e2 0x101416187a5013a 0x1b2436a86c50da2)))) (q (q (q (w 0x130401786d70d1a 0x4ac1a586d30dbe 0x1b4424a872881ef 0x90426686d71182) (w 0xbc36b84670462 0x1b7c36980f7086a 0x1b4209cc12b0696 0x1b140d6c2510a7e)) (q (w 0x5941d542318dbe 0x20ec3e285a70bce 0x147c29382970582 0x28bc08d81ff114e) (w 0x191c47381b706ae 0x24c11883db04fe 0x10c434686d90d92 0x71401780f708ce))) (q (q (w 0x31c26086d70c86 0x1b4c36281f70056 0x4e4095834b0dbe 0x1ac27388de8127) (w 0x30c1ab805d07fa 0x2b432388e70182 0x65c0db81c104ea 0x9fa02ec0c70d1a)) (q (w 0x4e4049805d035a 0x1b7c01786c5018e 0x1924095834b0da6 0x176095834b0d1a) (w 0x15fa049c1f71191 0x257c21180210766 0x1b3c056c3a104ce 0x172049c05d0126)))))) (q (q (q (q (q (w 0xcdc0e440ad815a 0x1b3c02e80930d1a 0x99c02e895f015a 0x101404e87c280bb) (w 0x2b60ed802a8127 0xbda060c11503e1 0x982061c115022e 0x13a207bc7b1016a)) (q (w 0x106450a411b8b7e 0x4ae26686c70cd6 0xd6209cc09d0d89 0xef443f41ad877a) (w 0x1dec43241b78986 0x76e3a786c48393 0x17436386df1216 0x7fe36e81f78da2))) (q (q (w 0x8c623e83550f8d 0x90613782f50b01 0x20f402c80730499 0xdbc19583fb0ce6) (w 0x2c415080cd0d4a 0x1ce0ec802a80b3 0xaa0ecc1dd0055 0x3fc01541dd83be)) (q (w 0x77e11a802a81ff 0xaa11ac2370055 0x7440fe41018202 0x40e0e8810283fb) (w 0xaa0e8c24b0055 0x237401542379082 0x926124802a8497 0xaa130c7310055)))) (q (q (q (w 0x6ac015427592ba 0xa5e172802a8357 0xaa160c69f0055 0x4f4015405b80b6) (w 0xb9619b802a827b 0xaa17bc9570055 0x53c0154145828a 0x13b416787b08057)) (q (w 0x5a4017414f8982 0x6c44c08774859f 0x1d8c0f083f708f6 0x1c1c155808d0316) (w 0x6c63bb81fb0da2 0x7862b08543059d 0x1b42075c25d01d5 0x1c1c3bb81fb03c2))) (q (q (w 0x784075877e83c3 0x222c0f780950132 0x1cdc3bc855d0f82 0x1c1c08882ab038a) (w 0x3ae3bb81fb0da2 0x1edc12e808909f5 0x25408881c51116 0x136447d876283c3)) (q (w 0x9fc23d820f011a 0x4cc07181970896 0x15b43e2854302d2 0x3c426081e10ad2) (w 0x1aa43bc84bd0efe 0x11ac07281110e6e 0x1b4401780470eee 0x21433d80c703f6))))) (q (q (q (q (w 0x7140d8877d01d6 0x14f2063c7070556 0x22ec48481c706ee 0x71407281110eea) (w 0x8940f740e58da2 0x3940638111038a 0x1c1c0d8877d01d6 0x1b4401782ab0eee)) (q (w 0x19240c540c783f6 0x1dda072c0c70d52 0x772075c769003e 0x85417440f183be) (w 0xdfc24b883e8363 0x11fc1de82f909f6 0x130426a84d70996 0x13f415641c78862))) (q (q (w 0x7862c085850f7a 0x784137893111f9 0xefc20285770b56 0x163434b41e1879a) (w 0xedc137893111fa 0x141206ec1e101ba 0x3243a341e18786 0x9fe0b187ae844b)) (q (w 0xab610783b910d1 0x20da167c01f0b1d 0xba63b182d7096e 0x1f1428181c70ef9) (w 0x25404482e90f82 0x16042c18117022a 0x9bc43388c70cf6 0x1ddc39b8779010a)))) (q (q (q (w 0x1dfc3ba8259038a 0x86c1d8877c838f 0x8ec3b142e9843a 0x12ba11dc2d7096e) (w 0x96408384b31206 0x44412c81068643 0x23cc4988474866f 0x33c172434384de)) (q (w 0xd2e174871e85cb 0xd66216806f0955 0xb9a1bbc84508c9 0x27418387a5073a) (w 0xb9e3ed87bd080a 0x1812183c4c70491 0x251a1bfc4fd00fa 0x1014406439d8b1a))) (q (q (w 0x1b4a1d5c7db0f7a 0x21a436243b183fe 0x17436383690772 0xda61f583688767) (w 0x133402e83b30832 0x28b405543b38dbe 0x1b121d9c3b3077b 0x1b1c36886d70726)) (q (w 0x1b4c207c6df00ba 0x76c36843b38766 0x1b1a0edc9810dba 0x1b7c0ed841980ba) (w 0x25cc0bd84ae83b7 0xecc17686ce82f7 0x1b9c31e841a883f 0x171c44885810c4e))))))) (q (q (q (q (q (q (w 0xb0c0a586ab05ea 0x1304105825906e6 0x1b320a5c09d059e 0xff4364814b0a66) (w 0x32436b83b30d9e 0x1b4c21a805d0d8e 0x1b7c1d982a303fe 0xbb436281db0da2)) (q (w 0x16620a5c3b30d9e 0xa540dd84c3075a 0x181c40187c5070a 0x281c04089450b8e) (w 0x7c20edc2c306e6 0x1b140ed81170282 0x4e435585cf0ae2 0x1b2436c86d106e6))) (q (q (w 0xf7c2bf832f086a 0xfc436e86d707de 0x1b340a583b9083e 0x4e620c83b30d9e) (w 0x4e609c81f70da5 0x19aa0a0c3b30335 0x50449f808703a2 0xecc36781390dba)) (q (w 0xccc10e811a8273 0x200c3e2801a8237 0x4aa00dc2cf06e6 0x1d3c1fe85330192) (w 0x17436386df0d8a 0x4e41d986cf059e 0x176368840f0da6 0x17436a84670dad)))) (q (q (q (w 0xecc026412b8d9a 0xe941b5813f00ba 0x26b209cc3b30546 0xb8416e8081007e) (w 0x200c2d08935070a 0xdcc16785c70b96 0x1b120a0c2c30862 0x4ac1618141140e)) (q (w 0x1b2436c86cd0636 0xecc36786d706e6 0x4e402e86d50da2 0x107c1d982a30762) (w 0x4ae16b802e80bb 0x33e06783e90655 0x394470815300b9 0x4e609584ff0bee))) (q (q (w 0x1740a0c8e10ea1 0x4e406381fb003e 0x1da2063c0cf0256 0x31e06780c7011a) (w 0x6f40fd80e102a5 0x1d444708768819f 0x260401640e1803e 0x17400f829f01c2)) (q (w 0x33c063812b01ca 0x1d6c159878e818f 0x38615582f6819f 0x25d413740c7818e) (w 0x28bc32a80590cf2 0x1417a85810a3a 0x16600f876b013a 0x45402c82590ee1))))) (q (q (q (q (w 0x7c16184610e86 0x4e6043830080b3 0x103402c8763067e 0x212c0758467018e) (w 0x13cc42586f109e6 0x54e279884a8297 0x66e13782590ee2 0x1da43b88259086d)) (q (w 0x16043e087bd02a6 0x7c04e820f0336 0x54c38e419b8296 0x66e063801f0336) (w 0x54c0edc0870ec5 0x52c0e8819b0cf6 0x54e516840c8297 0x3ac23380590405))) (q (q (w 0x31c0a98a2d0de2 0x204c4e540598296 0x259c1c884df064a 0x52e1f4802d0742) (w 0x52c1f688e101d5 0x52e02c805d05ae 0x135a0a9c1e5059d 0x119c2a9419b91f6)) (q (w 0x25404c84f483cb 0x2663088704812b 0x7de3b8801f0efd 0x7fe40187c50f69) (w 0xd1a09cc1d10271 0x13c0fe86f1125e 0xc1a105c11f04ce 0x24fc4c083dd06be)))) (q (q (q (w 0xf7214ac6a9090e 0xa8e35484dd060e 0x25bc00182bb12f1 0x137c213848d0942) (w 0x772001c3a506d6 0x1d4c1b580030546 0x1ddc10582950296 0xdf44c5892c852b)) (q (w 0x195c1d2821706d6 0x65c0d080350ea6 0x1ddc097813102d2 0x14f2097c0e3023e) (w 0xc09784f7127a 0x444063871f052a 0x1ddc3ba84690862 0x52c3a9836b074a))) (q (q (w 0x52c3a983a50c42 0xd7c183893e8007 0x26041f483dd0416 0x1aa412c8003090e) (w 0x1dfc3bb80c70e3e 0x1d8c046805a8007 0x17401980590d0a 0x220a001c7070006)) (q (w 0x158c48040598ffe 0x11ec21f85f50a8e 0x1de41f680470d72 0x11a421884350e6e) (w 0xe2a02dc0ed0eee 0x2343b184b705d2 0x864108820f00b6 0x1dd4044821b0cf6)))))) (q (q (q (q (q (w 0x1c1a02dc20f127e 0x26043ba88bb00b2 0x2340c5876307ee 0x16c08f87770112) (w 0x1dcc469802480b3 0x24fa02dc0590006 0x94512823b0272 0x4be02c80030ee6)) (q (w 0xd1c1fb81810cf5 0x150c292858711f2 0x4bc3a981690a8a 0x2604383805b01c6) (w 0x1cdc3bc8059004a 0x16600187730eee 0x178c4d384ef03e1 0x100420387c10f72))) (q (q (w 0x6442c085830b12 0x20c056820f065a 0x16e233843104b2 0x51c04184ef0149) (w 0x178c01a873d11da 0x4f442287db09fa 0x6a42c085850b12 0xa5c1078249065a)) (q (w 0x10c4233805b0212 0x1dd433d849104b2 0x40416084bf0efe 0x1aa439b877909e6) (w 0x1c1c3bb80030ee6 0x138a02dc05900ba 0x16c133820f0696 0x137c2f88a10825f)))) (q (q (q (w 0x1d4c0ea84670ac2 0x1ddc3ba81c70862 0x7141c080030ee6 0x38c02d812f0e0e) (w 0xfdc0c540039302 0xe02d800301c7 0x16402e80e30055 0x8ac126405b8006)) (q (w 0x219c0c5810908aa 0x137c271848d041e 0x71435489810efe 0x1c1c001805b0056) (w 0x2272001c05900ba 0x2b2001c00300b6 0xb6c270402b89e6 0x16e02c805d0d52))) (q (q (w 0x16c26e808d0055 0x1741fc83e51396 0x1d04001876300b2 0x76a015c0030ec6) (w 0x2340e840598006 0xac27180590cf6 0x382001c0030ec6 0xe001871f01ca)) (q (w 0x172015c14300b9 0x40402e4059837a 0x38617f82ce80b7 0x165a071c7c50335) (w 0x1e02080c5e5053a 0x8c3a9412f944a 0x16b447086b48047 0x19a209cc28f00ba))))) (q (q (q (q (w 0x125429984ab032e 0x18fc50984ed07fa 0x7c43e085710b02 0x4442e884c104b2) (w 0xdac01785e90d32 0x176404e813905ae 0x179209cc28f00ba 0x5c4251413d818e)) (q (w 0xc7417d828f02aa 0x167435b4143864a 0xa3c09c86948303 0x62e09e85b70273) (w 0x62c0cdc1fb1039 0xcc09c418b851e 0x50c15b813985ae 0x6f431086bc837b))) (q (q (w 0xa3c0a182b7073e 0x93c04281dc8287 0xe2c46983eb0026 0x5640a889a30742) (w 0x50e0a1828f0316 0xb3c43e81390569 0xa3c2ec81430b5e 0x70c03782f08273)) (q (w 0xcc25682d5085e 0xbec1918325005e 0xaec16b836b074a 0x5440a181390572) (w 0x1a52037c28f02aa 0x17a409cc5d10726 0x183c147812b0d32 0x1a520a1c5d900de)))) (q (q (q (w 0x176414785e911c2 0x1a620a1c1430b5a 0x268c01a86910272 0x1742ec806f0c1e) (w 0x4e614785e90286 0x237a0a8c6c1051d 0x6fc2d086190bc2 0xadc16184a705c2)) (q (w 0x1740aa82930b5a 0x4e414785e90286 0x1764037860f080a 0x17941c986988273) (w 0x4e416b8143805e 0x17a42ec806f0c1e 0x50a09cc151051e 0x1bc30785e908ce))) (q (q (w 0x4e436085d90b2e 0x9644554139851e 0x1e42ec41438982 0x7fc26986370c5e) (w 0x1304149844b08f6 0x1bc30785af078e 0x268c09c88d30b6e 0x11ec0a186c080df)) (q (w 0x66c34c80df0896 0x4e446985b7051e 0x1e614786951346 0x1742f288e10bb1) (w 0x175c2d685e900f2 0x1b0203cc139051e 0x1be147807900de 0x17941dc83e70c1d)))))))) (q (q (q (q (q (q (q (w 0xe8c2e883890722 0x1bc22785d9005a 0xb3c2ec40798d32 0x16dc03c80df8b5e) (w 0x183c0a5803280f3 0x17a42f285d10726 0x113c34c80790bb2 0x66c019c5b700de)) (q (w 0xb5c01685d880f3 0x1a94017806f089e 0xb601985b700f2 0xb404682ab0af5) (w 0x1792016c5b70066 0x10141618265013a 0x1bc1c785d90772 0xc240178a170ba2))) (q (q (w 0x183c01682fd0606 0x1742019c5b7027a 0x183c03cc5e50726 0x285c01985b10742) (w 0xb417e83030612 0x17941f385d08273 0x4e41c483b90a26 0x16dc01985b100de)) (q (w 0xce2ec802d0606 0x37a09cc08d0b5d 0x3c01640338066 0x37e44d82ce805b) (w 0xb3a09ec1e7059d 0x119c0334143938e 0x54623783d680cf 0x43a0aac46706e1)))) (q (q (q (w 0x45c21d410f8932 0x62e238886e82b3 0x12d20cdc46f1379 0x100c15f41bd84b2) (w 0x71e18582ce8387 0xeea0bdc17f02f5 0xdbc1ac41d1880a 0x76e26e830683ab)) (q (w 0x74a0b1c1631379 0x10c450f81e5099e 0x1684091805d0002 0x10d406785cb126a) (w 0x171c3dc8a4f05ae 0xb3c23383730d56 0x6cc02e40018532 0x48e0d3805c819f))) (q (q (w 0x1720d3c1fb00b9 0x6a402e41b3837e 0x146028805c8353 0x172025c04b00b9) (w 0x13cc02e40ff81fe 0x17609d805c837f 0x40a082c11f0209 0x47c0294103823e)) (q (w 0x47e08f81fc80a7 0x113207bc99301ed 0x5cc081413b80b6 0x21a2081c449089a) (w 0x1bc1c641d3843a 0x23e0cf808e83cf 0x17920cfc3a103cd 0xbc2f482c30f4a))))) (q (q (q (q (w 0x69c081810083cf 0x3441ed8281041e 0x1ec430c82510382 0x22442ed863d11be) (w 0x121400981e70f7a 0x1bc01984c1080a 0x176401785e90586 0x67c30785b10ba2)) (q (w 0x17a40cf860f00f2 0x12043e340138bb2 0x1742068c3530796 0x25bc0ea4101840e) (w 0x4e00981388207 0x1bfc175810300a5 0xdac1d281bf05e6 0x14e009806f125e))) (q (q (w 0x14c2d688e10bc9 0x27400041038bd2 0x4ec2cb85e50273 0x1bc02985ad0206) (w 0x1742081c5e90026 0x40c30785e502a6 0x1ce4187854882a7 0x173c2f380e1140e)) (q (w 0x9c4040808b0b86 0x2745018373051a 0xbc03c85b081c3 0x17a4081860f02a6) (w 0x23040b9805c80f3 0x40e24a8109094a 0xbc23387291416 0xe4c20285b100b2)))) (q (q (q (w 0x6fc09d85970ba2 0x4c01984cd00de 0x16c2037c09d0bd2 0x1bc470802f0202) (w 0x12fa019c5e90066 0x16b4470806f837e 0xcc30783a100a6 0x1e42d785e90026)) (q (w 0x1c9a009c5d90bca 0x6a40ae4033805e 0xf1c5204053819e 0x34004801280f3) (w 0x7415340098022 0xf2448c81350226 0x11c16185c90a82 0x13a006c59f0d6e))) (q (q (w 0x4ca008c01504b2 0x27401e40158072 0xe602d81d8803b 0x7aa027c43909b5) (w 0x33e0ce88530c46 0x40612d8499129d 0xb6003800b0059 0x4d604289e50d11)) (q (w 0x31e38e80c70e09 0x133401681db127d 0x1e6c4708712805b 0x54e1af80088277) (w 0x1ea41bc80891119 0x108c208800882bb 0x220cfc02102e7 0x2c00941c180ca)))))) (q (q (q (q (q (w 0x3e2003c00f000e 0x269404a80a30a62 0x15e418b81508017 0x1f141e380790a0e) (w 0x5dc0ae400f843a 0xf840044013808e 0x1dc0e0807480f3 0xd840044075818a)) (q (w 0x3140d9807700ea 0x18fc4d5814680eb 0x5aa04ac5e70c02 0x22412240a382fe) (w 0x51e12c82d30682 0x1e0a0a8c58b0411 0xf1c395415d863e 0x69c25f416b8e42))) (q (q (w 0x5ae0b5871c82ef 0x5fe1a887f910f1 0xfe01f80550149 0x7061fa83e30011) (w 0x179c20b811b0839 0x149429387c50b12 0x1c131411b8a3e 0x6d600381b483ab)) (q (w 0x9d20f3c0071295 0x1c32241eb800e 0x15e003805683f7 0x19220d7c007035d) (w 0x1c0d541fd800e 0x7fe00382e48357 0x14a0edc00703b5 0x5ec0994007800e)))) (q (q (q (w 0x5744194053821a 0x1c34090879a821b 0x6b420181f48243 0x36c27d415d8586) (w 0xa140b2808908b2 0x1f1426081c503de 0x1eb446f40db9266 0x1054009417b945e)) (q (w 0x1f143de85a10bce 0x147c28e85230a4e 0x22444be401388d6 0x153c27d85010ade) (w 0xb9c313855d02ca 0x13040e2808900fe 0x14fc12e825f080a 0x826128853e82cb))) (q (q (w 0x1f6c1d580310315 0x7d2018c51d076e 0x1aec0bf83390796 0x62e10e84c1080a) (w 0x173a0fac35303e9 0x25c0fa892b02a2 0x101419c87bb10ee 0x11c23581c30586)) (q (w 0x251c1cb8732812f 0xedc16587bd0bce 0x2943dd851d0a4e 0xa0409181e682a3) (w 0x21c4275412384fa 0xb0c23588768387 0x116022835703cf 0x3a02bc3f700ad))))) (q (q (q (q (w 0x17740be819d01da 0x4f445183d9045e 0x3e167821d078e 0x752076c09d0e19) (w 0x69c09181b50486 0x4f6001877c8247 0x241a024c0490149 0x2741c3818303ea)) (q (w 0x3442a6417d838a 0x22403f883502ba 0x2741c381f3051a 0x122068c21d038a) (w 0x15241e582310236 0x126501821d0596 0x45c24e83770ab9 0x20a441a860b1142))) (q (q (w 0x10c40e2897f0ae6 0x18c42b8809e8237 0x11f407e8a411142 0x21d204fc1c50796) (w 0x24ea07ec3cb06a6 0x11c0f381ad073a 0x396072871e82bb 0xb4a0dac9910f39)) (q (w 0x342c241d5813a 0x7d60fe867a801b 0x51e0a383cb03a5 0x1c1a0bfc40702fd) (w 0x1de409e80e5028e 0x38c48241478e6e 0x1dcc1d0870704b2 0x4f410e84c1028e)))) (q (q (q (w 0x3963bf876301ca 0x39607283810405 0x51e3cd88db01d5 0x1eea065c0cb0245) (w 0x190433e8043080a 0x74e0d381fc8247 0x1934202804302a1 0x74c07287210e4e)) (q (w 0x27404280050246 0x1a1a091c0e50586 0x1c8a065c1d30196 0x65424a85c11302) (w 0x18c084893504a2 0xfdc45785cb0faa 0x19c420287a500ae 0xb0c06587210e56))) (q (q (w 0x48c0d980e5013a 0x27943374057810a 0x21402b87130dfa 0xe9c0bb4057828e) (w 0x121c2f640cb8e3a 0x119c2cf870b05be 0xd5c46f88770bbe 0x4d43d341238086)) (q (w 0xb5c06580570e5a 0xeac26485a880af 0x19c2065c4050f7a 0x1cac38e8085106e) (w 0x15e02b802f0fd2 0x15c0558a2d018d 0x2140e9868080af 0x9ec1048a34826b))))))) (q (q (q (w 0x51e10782270506 0x32c0b2862712e1 0x19f20a8c09d099a 0x51c042815103a6) (w 0x16400280e5026a 0x74c3374135834e 0x4d438482d9090a 0x36a09ac0e50982)) (q (w 0x22442ae85710c7a 0x1e9406585cf0b8e 0x10141618643013a 0x1c8439287270dfa) (w 0x1407284c1026a 0x1c940b286fc81b7 0xbc01987210e2e 0x15e02b80e501b6))) (q (w 0x1cb404281d30d11 0x74c459405780ae 0x10a206dc1770742 0x19c451c83eb033e) (w 0x36c38e83a1010a 0x2bc08d00ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3800484190580992712726),(1,2072662),(2,67),(3,12483698728),(4,14631420108),(5,6003850764434646512895593986441239),(6,53337382956514403622379862497234911273),(7,29319919505400516070252585),(8,4685936921012873895977),(9,3133424861849890146800422255752537301894733865),(10,10920940892388331929607),(11,11953868503918762827785),(12,1315079681447624741),(13,8458066892318872296220172021776456),(14,3800484190578979282985),(15,16979255381),(16,1013428677710028960),(17,900775456583360553),(18,1026874047126208553),(19,292768063391186961),(20,2535563673064448460008581669249041),(21,828759099466383400),(22,9335083947121696170036),(23,1581128),(24,46691709527480674806709028161969471510),(25,7181238336),(28,125906429837352),(29,15090697706924220629047),(30,3800484172986658922518),(31,119996218102232283311390724),(34,31133418946813199529615377),(36,766327098459348761936578776650848116385563201433858359300),(37,79723788034088),(38,76170739364447927204937929),(39,114852565022341691370676284),(40,110510650499112),(41,7748766923128263027132948168384520),(42,1787965339640979460),(43,4295401512),(44,12953460776),(45,125905154768936),(46,828759099600830504),(47,1216014784571498502),(48,62871559093880643050938504),(51,32644797613789417134792777),(55,14495940648),(56,123709555384477),(57,103366442385460),(58,981871040161447976),(59,7563957791726800871560),(60,1139532216055480524),(61,1270064574820999191),(71,1000352270494192435406595129361),(72,49183545422634542865778531452057698310),(73,4685968444013725540407),(74,15938558894019246301263),(75,21103644623548494313389134763799257129),(76,1135023660840230966),(79,6277751590578985057784454169070962725399671643054144403685380),(81,4095636594410358448172),(84,13208364209366676987945),(85,16913277052),(86,12617973812),(87,15101288605),(89,1441203012411834397),(90,2576128490155799620174094440783916),(91,4612235513111626752041),(93,106113677393974),(94,11073994836),(95,7261830578286269609536348251029510),(96,11437445230550092996630),(97,262474421304599456975421800487),(99,1139534415010627648),(101,124826276812129278286553110),(103,1000349247404609903721594560550),(104,1393940871747516498951741232880505887469789237),(105,1013428677172764817),(106,8302034751048126046365),(107,7159948112750666827519011227877385),(108,139103590621397),(110,21103644608692004916113431088352010269),(111,572010484829167686),(112,20771337624602265345217226194257633321),(113,15385557452099656040508),(114,704565),(115,37782769078483210838540293),(117,16980279398),(118,6845816855),(120,102815344336948),(121,123159530176565),(122,139101979672721),(123,63473212974262819592171896764212158508),(124,6004316231099598000573751083728900),(125,123709957939357),(126,37782769222615993248432136),(127,90718635196456),(128,14093884498193162969135),(129,76170739179778345470853159),(130,1026915284114505769),(131,314473646274736963220564008998),(133,37783433323421443952320585),(134,139095066804277),(135,38387896246749454301323311),(140,10846928735012546469894),(141,3478837420452598738747009833606710351020147903731693106452464281669746692),(142,463922444504473607),(143,105565531840553),(144,9297731026381745594409),(145,626428793297349224601703858193),(146,108210667240147478123126831),(147,107599010100150317097787465),(148,14765695177),(149,1646785),(150,4686035998008270356542),(151,1008923428009050208),(155,14352044306644888641580),(156,3800484190580992712759),(157,1134975281657356329),(158,1015894),(159,1013428677374484637),(160,64080447601123426092638249),(161,1878068120661958733),(162,8458220404439972827368554343465012),(164,1135032462235500655),(165,1139536065150394423),(166,1769972931565568044),(167,63473212974266446591045718230008610878),(169,123709689569484),(170,33249260523596731722121289),(171,119688342114800850189107244),(172,31435871780660140451487751),(173,124825428261900238379884582),(174,25577672594162548585060960433873743543051559018537),(176,116561654906933),(177,269902968788186869195566759985),(179,63140865403074276630440289066939695132),(180,10920936402533539455012),(181,9298167936027263213632),(182,1135037963283595468),(183,4685909894469454905366),(184,16040706222),(185,8302039254647753506976),(186,115154243070420634778779670),(187,14497095720),(189,436900845800570897),(190,144296839352550130785973156280777268715573),(191,4686022490508124348489),(192,15348154987921621418025),(193,436896997912944662),(194,1711436585126035507),(195,1720444885033271343),(196,1135037413527888044),(197,172884213733461341704850207277022378991669),(199,2576175538225075449395465035399212),(200,4685896368825353822246),(201,2924897),(205,32946918338680239438708780),(211,12953526312),(212,11879702568),(213,106115221299252),(214,563003285842878534),(215,12483698833),(216,15089999660526313381934),(217,11879456808),(218,900789200545570857),(219,563003286044237884),(220,1724948480633724969),(221,262470492295739760873408970758),(222,38386973832963681686052886),(223,12415565864),(224,121510330744989),(225,38387896273766103323918406),(227,38386604889082705694171191),(228,314467903286721405687140171836),(230,2576175536713327825010979882065961),(231,14020088513049668362285),(232,15827878430676097884245),(234,4686035992508765757493),(235,141574580437472461531079393268395602788392),(236,12349374516),(237,9335047911177784369204),(238,12617809972),(239,103916399468596),(240,1416267479735343670697610428981491993435193373),(242,13134568225872584286281),(243,255044968012293734397047545864),(244,1022571721747150195295640870967),(245,101166747983924),(249,31133049903833238445899823),(250,106115220815900),(251,16980279422),(252,1013428677709381685),(253,139102986289309),(254,12953518237),(255,123708011642932),(258,262462330902642123870004674578),(259,4686035998007800373303),(262,14227521589),(274,123709957972125),(278,119860593524862),(280,37782658542159797596684305),(281,224855832674310),(282,139100906020916),(283,139100570230836),(284,2251609936497299083896645445173292),(286,139103255036000),(287,139101174472756),(288,26296719413556568553611286),(291,123159531028664),(293,12349448244),(304,8458230325791942949723785084305460),(306,3579091739247999762454),(309,4685968444013859799102),(315,1013428677708791861),(316,2535563671855522725969493179777047),(319,13134550210374361554989),(324,1540300898059345987),(325,4685909891719199383605),(326,562985691509088278),(328,71939277558301698305409158),(331,14564163636),(333,126034354081518715711144013),(335,1139534415615606868),(336,1139534415614607388),(338,56494725384532895667503592564140294150),(340,123709353992393),(341,12953526324),(342,8154312130736572342327),(344,1010196854899879905402200621122),(352,139102516387892),(355,31434469571378417703723016),(358,14905446628856040898589),(359,8322211925),(360,1139534415682797725),(362,13826056326),(366,886464203882927368394676707396),(375,31133566511758590756855849),(378,15237402456538739040278),(379,139101174431796),(380,15053020595190753755202),(386,4612140935321771155529),(390,8376949633909195151592244694401028),(392,38387232159456451411697686),(394,1711436586065436741),(400,38387453524891682856165414),(403,208915598762076),(404,47152719200481452363358262),(406,1441221704109490231),(408,31435871776159289402007620),(411,314473646274736963220765335593),(412,51682885574663),(417,435582533303392589543607963695422059651101),(418,4612235510913610252317),(419,139103590580424),(420,12544240884268099321933),(422,8781663611061588770958),(429,68010194893607205693104182),(433,119303454654518),(435,2150158273491421307821162928595010),(436,15101239453),(442,1824004582758866967),(445,4501446954581060010003),(447,15533946486948693876765),(449,38386863152503637810798633),(451,463910897484972039),(457,4685936918815998222391),(471,124826092304153396034289690),(474,567510183736582185),(478,15101239420),(482,1585320401457242185),(489,2535563671855448907461402672087084),(492,3579091739246523285552),(499,4685909894469454929975),(509,123709756670109),(528,864776898751414333),(529,1013430327178862752),(530,10367642178258853093398),(537,8782597832933994735701478464651305),(544,15385156547615750807578),(546,1724912745834659862),(554,1026941675615387780),(558,6530440170157512114198),(560,3837386685926659776550),(561,115758705980227952252215369),(571,60450976917650274733588545),(572,436899197472710678),(577,1639370194458083372),(580,15369609417),(581,64077754475573353858474039),(584,119311306506312),(589,12101532542244949114885),(590,1648386740299874350),(596,1062963875161702575),(599,13208422760010325221414),(605,1927607717301207090),(610,16913170556),(626,31434469665955660219686920),(632,13422362688),(636,216058464477190),(638,3449113),(640,1823994134176776196),(641,1842008532686258180),(643,15385147560759206117436),(645,8032705751221024314995693410861085),(648,15237582613718174720038),(650,3318031),(651,3481873),(652,3547409),(653,1585335794821341201),(656,292766964349321224),(658,3514649),(659,3547417),(660,3186971),(662,3318043),(663,3350811),(666,3350821),(668,3252519),(671,4686035998007800348727),(673,3481897),(676,262474421489161483201370275844),(678,1783483730447679532),(679,1819512527466643500),(680,1842030525603495980),(684,126941712344346214680379418),(685,1135037963283595461),(687,120411020501149),(691,1585335794821480477),(696,3547447),(698,1711436585125814331),(699,14942340130748496445506),(700,1711436584052072507),(702,11806479192864413949969),(709,3547457),(713,3837138962656239206417),(719,3449161),(720,3481929),(721,13245230674814941315077),(723,1878068121400131634),(725,14610298737421724516418),(736,13208364209366677250121),(738,16980279350),(740,3449175),(742,1139532766214004893),(745,1765480330611507246),(746,14093884496544365289527),(753,3514721),(765,3449191),(770,119996218165282677155143698),(774,115465033918153988346748983),(778,3579091732649990234134),(782,38388006882169101574660118),(785,14905446628856175190060),(786,3579091739247999860791),(788,16912449632),(793,3137877),(807,114859759342613973703311405),(808,3210116313280856645670),(817,9298059812248247607377),(819,869283245211705367),(826,1026930674659663941),(834,139103590686933),(843,222655534047238),(845,1639370194458083389),(849,188022797295635),(851,262469585527588075255755751428),(853,12618036865013211799574),(854,4685909891720541642807),(856,139101106339892),(859,12101528030948740333609),(861,4686035998008136097852),(863,1396163716931960851),(877,10331149573159560724502),(883,15385147574503101579341),(888,139103523471460),(891,3210026236890128506933),(895,1076479072157638852),(916,314474552969101674194794111049),(929,468430991934283783),(935,4686035996358532931639),(963,314468205850118613582657953800),(978,12618144956902162350135),(984,1720444885033271358),(985,1540282755446382614),(988,3416421),(989,423386198426435592),(990,3383639),(991,2810185),(992,3383607),(994,3416445),(998,4612235513113774637133),(999,63473212966837899587181743815665393708),(1000,4686022494354267406391),(1003,1013430876934217873),(1005,3383679),(1006,118761551634565),(1008,10469425205),(1009,21104029996757999467943174895263260718),(1015,3121473),(1016,1441187618913329169),(1019,4686022494356415168604),(1024,314473646274732458521425010729),(1025,3416405),(1026,69274131947561),(1031,1927609368179343420),(1039,2576128491667288936085707345477676),(1040,1013430876934578336),(1043,11437553318590417354774),(1044,262470492037476332793191841836),(1046,314470321470415540720478142508),(1047,16980344893),(1051,139102718173341),(1052,13208332683068834390054),(1055,4685968444562810036279),(1058,3383655),(1061,15101239480),(1065,14905446628855839596585),(1066,115465033918152339079282710),(1068,170978420703292),(1070,3121509),(1072,972894631259349149),(1073,11437553318590417354790),(1076,4686035995257544867895),(1077,2629929),(1078,125908377215140),(1087,4612235510914550038588),(1096,3514711),(1103,1711437685778513980),(1104,11363649248705133297709),(1105,3579091739246523301948),(1106,103366958029716177836752903),(1107,3837283095438648590344),(1108,108202661339699891323461673),(1109,4612235516959917588540),(1113,14228357173),(1115,12544240884268099321929),(1118,3837386685926659776553),(1119,12544348975607361216585),(1130,105563585945664),(1131,14295834808),(1136,463918595274367017),(1137,262470492037476332790507159556),(1140,4686036005155297280085),(1141,10469679158),(1142,1585320400316342301),(1147,1441220604597878813),(1150,14905541226988472623148),(1151,153936527171606),(1155,3579091736498750930966),(1158,1616826354777866278),(1159,14228111413),(1161,1013431426488451100),(1163,1013428677307343008),(1165,124825649627337670324174870),(1167,4611978786491718869014),(1168,2810153),(1172,1585336894333083677),(1173,12618144960200965808201),(1175,15101141176),(1176,1441187617906696221),(1178,3481959),(1179,1013431976446255264),(1183,16980418748),(1184,14227914835),(1187,224854557499398),(1191,1720444885033402430),(1192,1134992872366907446),(1193,1134992874849968189),(1194,9298059818841827450941),(1196,170428463505427),(1197,89464348029149190027550728),(1202,1909596069181636702),(1204,557138912105502405674942070848),(1205,1022632168259496368033604354070),(1206,11437553330685716389941),(1210,32038969482772916761501702),(1212,972891882211803271),(1213,238048629997628),(1216,16980418780),(1220,1585335794821341257),(1223,13134568226422474448964),(1225,210015244607582),(1227,8456314921),(1228,881516070503235683983752314957),(1229,69275071619113),(1230,14094897809210108289103),(1244,37887298265750795507885342006801834129),(1245,932341890627543180),(1247,14020088513050138288205),(1248,1842020080779714564),(1254,4686022485558174400572),(1256,31434469665959508711882760),(1258,4685968442362645954608),(1261,37782510954696409709248534),(1265,279253416017051656),(1266,139102516682909),(1267,1012738319093439253098075930628),(1272,272378244514564324466885181462),(1274,1026939476592099460),(1275,122408425186410819356295234),(1276,119688342092277903713206338),(1278,129757473218736),(1281,563003285842878486),(1285,31133566520765789206003734),(1289,14093884498192558989367),(1290,38388006841624610166202397),(1291,119860593524838),(1293,28412966863738020437475350),(1298,15369674953),(1302,16980386005),(1303,153936527015953),(1306,106113677393948),(1307,1400686560898859058),(1308,1013415480079679516),(1314,14905446628856040955950),(1319,13134550211474074664996),(1329,21103644603738430964414112925221240876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12c24f83610521 0x7ec03a800900c6 0xfdc0d980f50b9a 0x19f432c83fd0c52) (w 0x214517839b03aa 0x149404e82d70586 0x15c431f860d0f06 0x3944b6856f1122)) (q (w 0x20dc33e404b80ae 0x7543144063810a 0x12c3aa83a300c6 0x224431f860d0eca) (w 0x15c4b6856f0ae2 0x7a42ae404b81ca 0x26043ca84671142 0x291424e86f70c46))) (q (q (w 0x60c4a385010c26 0x1a241fb81f3070e 0x7143d387a30f16 0x39404e80850586) (w 0x1dc403f808900ae 0x18e025879d000a 0xe8c04288370d11 0x18c3b887a70ec2)) (q (w 0x280c0be40638096 0x1e8c3c582c301a2 0x39404e80050f3a 0xcbc08d407580ae) (w 0xee40e0809f04ca 0x1e5412b838b0092 0x280c344808900fe 0xe8c512891f051a)))) (q (q (q (w 0x1e8c3c58761010a 0x27400280570f3a 0x18c3b8807501ca 0x9fc13940498096) (w 0x119c0ad85810bd6 0x2604385404b8862 0x4640e488fd0096 0x13e42808537148a)) (q (w 0x7ec0bc808900fe 0xce4042866f07ee 0x15c387870d000a 0x12e0728709080a) (w 0x1c0c1d188370fc1 0x1c1438987150096 0x4a4381404b8092 0x1aec0db83b90316))) (q (q (w 0x1c340728005080a 0x1c5402b821d0e1e 0x12438487050096 0x260404282a08093) (w 0x38c2b4404b8296 0x18e10e896d0982 0x15c07283a103f2 0x1fe0ea877080eb)) (q (w 0x15c025862900ea 0x12e07280490826 0x21541fe82d11165 0x15bc2b888910c7e) (w 0xe943b8896d04b2 0x15c05583bd0ea2 0x12c072809d0092 0x214489845480eb))))) (q (q (q (q (w 0xaa40b686ff055e 0x2f43b0886d06d6 0x133407283a100c6 0x1fc072409f80ae) (w 0x12c03a809f00ae 0xe8413b404b8092 0x124025870500af 0x1c0c1b188208093)) (q (w 0x12604680488097 0x23fc044830d0a39 0x1014002804901da 0x27943f0407581ca) (w 0x1d447086fd0e0a 0x39402482cf0276 0x1c3c009815c80ff 0x1d447082c302fe))) (q (q (w 0x14024807f0982 0x1c8a009c0e5080a 0x23401e871d144a 0x1c6c39286fd013a) (w 0x1240728013005e 0x840b980d48027 0x1da451a86810742 0x1e0c392808d010a)) (q (w 0x2ec216403d8026 0x1c141fe834f0742 0x11c04687bb114e 0x238438482c308d6) (w 0x5cc49b800880eb 0x861d080210846 0x1c2403a8667041a 0x1bf4072804911c2)))) (q (q (q (w 0x394024803d11c2 0x24bc390403d8026 0xf4017871b023e 0x25a009c0490026) (w 0x14145870d0e1e 0xf40868120807b 0x1d607280490026 0x1c24167884b0e09)) (q (w 0x238402b870880ff 0x124009803d00ea 0x1d4470820d01ca 0x3aa01ec0e50092) (w 0x15e090875911ae 0x3c38188d70e09 0x15c07284050726 0x4c133811f007a))) (q (q (w 0x235c3aa400f8092 0x24bc3a840759096 0xb3c3148075047a 0x1d54008812e80eb) (w 0x18c38140118e12 0x15c008892f0742 0x47c01e800f00ea 0x394024801304ce)) (q (w 0x3cc49781608023 0x47c01e800f0022 0x3e024801304ce 0x7f433740118f3a) (w 0x3941da80108027 0x1e5201ec00f0092 0x1c5202bc761144a 0x3c0728057003a)))))) (q (q (q (q (q (w 0x460088049007a 0x3e008800f121d 0xa1c14487bf0d6d 0x11cc23189928023) (w 0x334010401d88e2 0x7c063823c807b 0x15e1d287d68093 0x102c24b82c90385)) (q (w 0x1a0c02b865e80c7 0x12fa02bc75b0f0a 0x245c004408581b2 0xbac4bc82d48113) (w 0x25e063876e811b 0x27e34081fd0e49 0x15da05dc36502a5 0x23b449489f7078a))) (q (q (w 0x1e61f98078818f 0x3463a982cf0ea1 0x29a06ac3cb0561 0xde426183af0d46) (w 0x5c2053c7bd07fe 0x116c2ea40d9831a 0x38e31b894e81b7 0x39606382cd0685)) (q (w 0x2b2076c00f03b9 0x23b407240ad801e 0x179c04a80531252 0x21143ed85430b12) (w 0x147429185250a4e 0x6fc01c409588d6 0x4ec3af40e5801e 0x3ce072813d144a)))) (q (q (q (w 0x3d600781bf0109 0x4363ac84770ea9 0x4660078235127d 0x192c1a781af0959) (w 0x11c470804503ce 0x46e21288fe808b 0x101402283830e19 0x47e4708708808b)) (q (w 0x43408c80450f06 0x289404282ab0d62 0x3940078685090e 0x1d82022c0f3027a) (w 0x11451280f51336 0x7fa022c13d01e6 0x6c406a4085801e 0xbe4041850281e7))) (q (q (w 0x46600781d881eb 0x242090c3130335 0x26244fb4091801e 0x1f0428885e3019e) (w 0x278c005853d0a8a 0x14088846b0f0e 0x4a60078259008e 0x178c4c489f90acd)) (q (w 0x20c00580550a8a 0x3c2358111000a 0xd5c2ab81a48017 0x4cc20e80c702be) (w 0x150c2f3805302d2 0x148c29388450fb6 0x44402380050a3a 0x2c052405388d6))))) (q (q (q (q (w 0x2e1e7804700a6 0xf541d481631155 0x21a40c889d10676 0x141118259066e) (w 0xe2029c4c10222 0x342be4039801e 0x3d2006c46b0342 0x6b407e811d00fa)) (q (w 0x11ac023840502fe 0x3da02ac4c10586 0x176c43f87db0452 0x5fc0d680fd0ace) (w 0xf3c16184c1080a 0x4a42388336818f 0x1ba07ac4c108d6 0x1c43b9406f801e))) (q (q (w 0x11ac029867b01ea 0x28943a9877f008e 0x1ddc3bc8045086a 0x1dfa029c70700de) (w 0xe843b980e501ea 0x1c1c3bb80530922 0x7d2029c045086a 0x12fc1d087730016)) (q (w 0x1c7c3bf87530556 0x39438387790eee 0x14c0228435144a 0x1c4086400b801e) (w 0xda43c14053944a 0x39429f805311c2 0x14e12c800b008a 0x4444aa885903e1)))) (q (q (q (w 0x28a07bc09d11c2 0x1874146833b033a 0x254c02387d10a42 0x27402980f70eb2) (w 0x1304072800b099a 0x14e5128259008a 0x14fc08688e10f05 0x11451280530742)) (q (w 0x14e12c80e50016 0x14c0728a250369 0x1f044b540538016 0x273407388fc8147) (w 0x15dc17c89c10362 0x6b407e87bb0932 0x11c202872902fe 0x39e260846b0586))) (q (q (w 0x19bc066800d0c95 0x39c38483690042 0x1c3438780050702 0x10d451287030e2a) (w 0x14c072800b008a 0x5ec0d5865c801b 0x1c94155879d080a 0x289407284f111c2)) (q (w 0x3c005809d001a 0x1e0c155884a80a7 0x13c407288e10e4a 0x2c029800f144a) (w 0x1540094053801a 0x289401c84f10e2a 0x1c343878005008a 0x14c00586fd0556))))))) (q (q (q (q (q (q (w 0x1c22005c00f001a 0x1bf4155800b1096 0x2e007800d00a6 0x1014008801d01cd) (w 0xd4c018400d88d6 0x101450188ff0c2a 0x761e782648023 0x105c20e84010241)) (q (w 0x18c431f84d3133a 0x21a411084330bce 0x3c03940318982 0x134c34d84d68073) (w 0x4f41c981f6808b 0x2c3b4871d0ede 0x4f2029c2d7005e 0x14e0298055859e))) (q (q (w 0x2c02985c50e25 0x2c1a3876e80a7 0x3c0ef807281fb 0x14c02a80fc80e7) (w 0x2c245877080a7 0xc207ec00b0e3a 0xc61e386ad0ef2 0x1e8c3ce80e10efd)) (q (w 0xbc07e80e50062 0x203a08ec43505ae 0x130401c820f03a2 0x16c0df872d0e3e) (w 0xe60078727078e 0x97c31381670309 0x101429f80cb1436 0x486007809d0982)))) (q (q (q (w 0xdcc46a80b10e5a 0x1c9401c81110e3e 0xbc07e83c7023a 0x81425d403985ae) (w 0x744110845704b6 0x37c09688e90102 0xdcc26084050d76 0x1c1c38a80df801e)) (q (w 0x1c3c38680990dfa 0xb5c01780390e0a 0x14c26680050016 0x39407a88048073) (w 0x2c21a87690ea2 0x394018876081eb 0xc4402843501ea 0xc621a80f501ca))) (q (q (w 0x3d600782ab048d 0x1c9407288e10e3d 0x14c002803109e2 0x2c209803901ea) (w 0x1c3400687068063 0x1c0c37e80e50e2a 0x14c01c80f50062 0xc9a006c4130016)) (q (w 0x274070847102ea 0xaaa018c3c70222 0x3c11f4039801e 0x386007823680a7) (w 0x98207ec00f0495 0x3c012411d801e 0x4a600781ea804b 0xb02097c00f052d))))) (q (q (q (q (w 0x3c3584133801e 0x3e600780f8826b 0x51209dc00f05ed 0x3c0d54145801e) (w 0x3c600780f0828f 0x6fa0a8c00f03b5 0x3c02d4153801e 0x3fe00780fe80b7)) (q (w 0xb200cc00f0031 0x1f142bc400f801e 0xb606788530ad2 0x9b20adc0390109) (w 0x18fc2c58571019e 0x15dc17c81b1029e 0x9640888499092e 0x278a067c3d10782))) (q (q (w 0xac02e80350212 0x1cc3c5800704b2 0x1e04e805b02a6 0x15a440186e70549) (w 0x7340f880630596 0xdcc04e82590982 0x1c3c588e10222 0x1421a80870cfa)) (q (w 0x343b287830f0a 0xb5c07a40078016 0x1dcc0038721005e 0x34005876500aa) (w 0xa7c1af800e800f 0x3e005876f1302 0x120c03d85290c05 0x8542ba81ed0ab2)))) (q (q (q (w 0xdd4016402b8396 0x11c12c89d113c6 0xb62358337019e 0x1314001801f001d) (w 0x54c497400f8016 0x200c0a182a4803f 0x19440f882cb0ad2 0x54c08c405b813a)) (q (w 0x193c015881e80bb 0x160431385710286 0x173c2e385c9022a 0xb0c355865105ea) (w 0xdcc04e84c104b2 0xae3a78409010e 0x1ce24a845d0955 0x7c42b8863f129e))) (q (q (w 0x1da43b18111013a 0x16a067c36b04b2 0x2bc044405b8222 0xff407d40f58192) (w 0x3d61d280f481f7 0x3d42108a150cf5 0xee402b40f584ce 0x15a402d84090036)) (q (w 0x7c403180270e9e 0x3d404e8373010e 0xb5c26082590222 0x1d3c07d86808037) (w 0x122400d8777010e 0x140058435019e 0x394003800f001a 0x15e0a087628037)))))) (q (q (q (q (q (w 0x143bc802d0ea5 0x15c08884c1001a 0x1d6c02d402d8016 0xb41b988e100c6) (w 0x14005843500ae 0x38a016c4c104b2 0xd3417c84950286 0xfec50b80650466)) (q (w 0xff4204836f044a 0x9c3a786810cba 0x71c04382bd058a 0x1da43ac81cd013a) (w 0x6c01687970eee 0x2c12c84c101ca 0x3e003800f000a 0x3241fd89170459))) (q (q (w 0x1dc424480870d12 0x6e005836b074a 0x6c016c1b50efd 0x3e003800f01ca) (w 0x25a200dc1a70109 0x21c3388a3907f6 0x13c41b583a50912 0x1c7438f80e511c2)) (q (w 0x1c007815b0016 0x1960ad872480af 0x1e003800f00ae 0x14d4281811301f1) (w 0xbe41e08044801f 0x20400740458c12 0xfec044400f8116 0xdac1f780578192)))) (q (q (q (w 0x3241b187030096 0xc540c0404b8e12 0x24844f340858286 0x2040458373001e) (w 0x1160428044801f 0x24ac35b809b0375 0x18b43de859f0732 0x20400780450c4e)) (q (w 0x12c161804708d6 0x1c3c002806311d6 0x3e38684c106e6 0x392022c15b0df9) (w 0x17143838713001e 0x1c0058705086a 0x1e0038715001a 0x1104297807b104d))) (q (q (w 0x20a417c81cb042a 0x12cc48684ae8017 0xc8404b400d820e 0x12e09f8056801f) (w 0x142a02bc20f0159 0x178c4768083007e 0x20e07f811880f7 0x1f0427e895900f5)) (q (w 0x1ee2c085850b12 0x1b4034803700bd 0x17e1e3812c806f 0x1a609381931311) (w 0x1d9c3c9825900bd 0x2a02fc0070e46 0x16042c1847f0f82 0xbe40d8826f1156))))) (q (q (q (q (w 0x2732034c069021e 0x4f4260815300ae 0xab41c5406d84b2 0x119c0344085815a) (w 0x100420380850922 0x1cdc058815300da 0x10c409e84c10ef2 0x1c12c87750eee)) (q (w 0x18403b89b880d3 0x18606281b306da 0x1d8c1e3805710d1 0x1c1c09e815300d2) (w 0xcb438340698e3e 0xf3c44f86310b16 0x1c7c09e867b0842 0xb74005406980d2))) (q (q (w 0x1f142cf85fb039e 0x18fc31b86390ae2 0x10c41e083d1029e 0x119c08782590532) (w 0x22c01f400b8982 0x15342b4851f12b2 0x83c10a8221023a 0x2c12c829910d2)) (q (w 0xfe03487728017 0x195c1ab80570689 0xbc0fe867b028e 0x1dcc260803f02a6) (w 0x139201fc025027a 0x782034c6590082 0x21a4006819108fa 0x11a426082231156)))) (q (q (q (w 0x1dca006c11104b2 0x1e6a01fc007007e 0x2ca036c72b0726 0x434340879700f6) (w 0x235c1c983e704b2 0x38401f8005026a 0x1de0a9803f00da 0x1dc3b483930e39)) (q (w 0x259203bc03f00aa 0x17040aa89350962 0x192c0d984ab092a 0xb0c0eb8123069e) (w 0x1c2c218810d08ce 0x4d438688d7000a 0xfc0a984050e26 0x1dc3828077000e))) (q (q (w 0xd74254407780aa 0x27d40d481c10312 0x20c094838b01fa 0x125c05a407b800e) (w 0x1aec049816f0452 0x19c450187cd079e 0x27400284c1080a 0x1c10387230e4e)) (q (w 0x54c1d1807a8107 0x78c35384ba80f7 0x18f4093849b0f62 0x172c44887b90b42) (w 0xc443d281170b8e 0x1c6c23382c31416 0x1c94218808300f6 0x27410387230e4e)))))))) (q (q (q (q (q (q (q (w 0x1304266803f080a 0x216003800500ee 0x169c30e81e30241 0xdcc3d980b10b8e) (w 0x1c740b584310106 0x274103805f0e4a 0x1304266803f080a 0x21603b808500bf)) (q (w 0x1ee266807b0651 0x6a423381490e51 0x4a407e870b0e06 0x1c26681530e1a) (w 0x1014260807b0113 0x1bf426084050652 0x1ee0428077007e 0x1c14386809901bd))) (q (q (w 0xfc049c4cd0e1e 0x1dc042807b0dfa 0x1ee247810480ef 0x67410f80dd07b1) (w 0x84c0ab4085880a 0x275204bc8a304d6 0x84c416854d0332 0x10141e680dd077e)) (q (w 0x25e0428405012e 0x63c20b80a70bb5 0x61a04cc405105a 0xee441740a78372) (w 0x2741f3806d037a 0x138403d80ec80db 0xe2c03c835d02a2 0x1c4c03cc0070fba)))) (q (q (q (w 0x432036c3a300da 0xfc202809d0236 0x181447e809680f7 0x1f404280950d2e) (w 0x1c3433780470672 0x101400287030e1e 0x1b403d87130266 0x1caa036c077007e)) (q (w 0x2732036c06d026a 0x1ee260812d01e6 0x14b406a80990fed 0x1ec12a88fd0aa2) (w 0x1f3405b8009065e 0x1c3405888610abe 0x14194870b0e1e 0x101405382070982))) (q (q (w 0x1ee01f83a3000e 0x1c0c38780e70e19 0xfc03d8207000a 0x24203dc06d00ee) (w 0x1d0c1bd80b10a7a 0x27408880830196 0x1c5c26083810dfa 0x1c8c39284690862)) (q (w 0xfc036807b000e 0xe4c382406d80ee 0x24a03bc0550ed2 0xfc03b803f040e) (w 0x17c37e407780da 0x1b403b81350e56 0x804114823880bf 0x1f3409687f704ca))))) (q (q (q (q (w 0x10141e7847913b6 0x14c097406d8982 0xe409d405382ee 0x51c331890680ef) (w 0xe403b879b0586 0x274017840505ae 0x1f608189f080f7 0x1ee02f807b007d)) (q (w 0x1e3433f82c30039 0x1f4505401d800e 0x1c161843108ce 0x1e5c036868080fb) (w 0x1640fe801d00fa 0x762668039080a 0xbc00e88e10021 0x17c03d8005013a))) (q (q (w 0x1dc3894011807e 0x31a00ec01100be 0x119c337856701ae 0x224002870b0862) (w 0x1c16b84050e1a 0x1c385406d805e 0x1c34063801280ef 0x11b40238039000a)) (q (w 0x74017806d00ee 0x4601f805f0022 0x9043a1811512e9 0x274161846708c2) (w 0xe8c03c81528027 0x964009875500ea 0x1e0c3c2873b0f02 0x1e2401f81330cfa)))) (q (q (q (w 0x4438480070022 0xbc08f80528027 0x1e0c3c480130e42 0x7c2009c011007e) (w 0x1f043ed82f501b6 0x7612c803f013a 0x1c8412c805704dd 0x742c081530022)) (q (w 0x130400887210f06 0xaf436d40478026 0x1a445e83a306da 0x238408884690eaa) (w 0x96400e851d008e 0x4c2608781013a 0x443c1803f0e42 0x11e0088709000e))) (q (q (w 0x211448d81031071 0x14e00384670586 0x3f42568189071d 0xb8c170834f0526) (w 0x196402180530b36 0x2744708059028e 0xb0c01c8013099a 0x1e043c18467007e)) (q (w 0x1c023802f0022 0x207a009c0110e12 0x1e1439d83d30692 0x1d9401f8373059e) (w 0x1c00887810026 0xdcc51b88268087 0x4c3b282cf0982 0x11e01f8011013a)))))) (q (q (q (q (q (w 0x10c08081150889 0x16e432780470396 0x96403185810c4e 0xbc390801d0e9e) (w 0x2743c184310002 0xb3c260878106e6 0xfc00880130eca 0x460088709000e)) (q (w 0x1bc2009c0070ee9 0x1c0088793145a 0x160447b867e803b 0x4440f887c100e2) (w 0x1e3400883a100de 0xfe003809d04b2 0x18c3ab805b003d 0xfc3b383730056))) (q (q (w 0x1e3c39f801104b2 0x74009878d0982 0x4e003870b000e 0x44009815b0e45) (w 0x21740f24013800e 0xc314401d89a6 0x26fa001c0110826 0x2c3a9402b88fa)) (q (w 0x1cdc2098153003e 0x4c260810f0ef2 0x12a005c0110e0e 0x1c7a01fc3a506d6) (w 0xfc011801b0016 0x4c05883690ec6 0x2e00887770006 0x1c7c2108a150ec5)))) (q (q (q (w 0x1c1c037801b0742 0x32011c67b0022 0x1c7a006c0110826 0x19ec011800d02b6) (w 0x1cdc00980030016 0x4438387770ef2 0x11a400f87528007 0x443bb800308ce)) (q (w 0x116c4a740038026 0x1f043ed82f503e2 0x155c04781a28017 0x26643f1857704da) (w 0x189c2dc85eb039e 0x10c4087800b0b02 0x130412c809d0026 0x1d3c204840b06e6))) (q (q (w 0x1144328400d8006 0x15c4060402388a6 0x175441f863f103e 0x189c0e7802b0046) (w 0x96404e84310016 0x1d3c1b980130982 0x293a006c00d0006 0x14040778131002e)) (q (w 0x5e2a8854f0b2a 0x15a414d808b0a91 0x22f4088837b03e2 0xdcc04e843108d2) (w 0xcd419e806a8047 0xf5417c881f09d6 0x1f1428b84d70786 0x16042c185870fb6))))) (q (q (q (q (w 0x130402081a10afa 0x16aa015c5510446 0x102423e858506fe 0x2734455826f0816) (w 0x88c00984c10006 0x256c4358930807f 0x2ac0a580748083 0x1c0a9841300fe)) (q (w 0x1c1400087028087 0x22fc3e740478e1a 0x171c44888030c7a 0xdcc085839508fe) (w 0x1c1438182c300ce 0xc009874f0e1a 0x9ba025c4c1000a 0x17ac08781270fc6))) (q (q (w 0x10c400584670b02 0x1dac3a8809d04b2 0x130400287050ed2 0x32005c0030026) (w 0x104c1b187590eb6 0x1752006c0050022 0xee424a88b70c66 0x89405d842b02da)) (q (w 0x434080c9015e 0x44009809d010e 0x14e003800306e6 0x14e44e085a3017d) (w 0x119c2d582f90136 0x1c3438780470586 0xdcc006810b00a6 0xff420584090016)))) (q (q (q (w 0x1bc1d0801f0096 0x10c26084cd000a 0x2e00980110006 0x1c9438e81390df9) (w 0xe8400d800b09e2 0xc009801f00de 0x52c2e2400b8022 0x298c509400d800e)) (q (w 0x18ec3278863024e 0x162c2b887b90f8a 0x43c30085f9126a 0x1dac21888a90222) (w 0x130423680030ed2 0x25ea00dc2590026 0x1754400863f12a6 0x1fbc3f8401f84b2))) (q (q (w 0x3341dc864b113e 0x7c4a8802106b6 0x2ac0b684c1092a 0xdac03882a9145a) (w 0x441d0800b0026 0xda407b401f800e 0x9640088a2d0eb2 0x9c01e865c8087)) (q (w 0x27412c804311c2 0x95401540278022 0x19bc325803f04b6 0x2dc0108369019a) (w 0x2ac26080270e1e 0xc009801f145a 0x7e002800b0022 0x3c04e825900e5))))))) (q (q (q (q (q (q (w 0x3ac2e284690222 0xc00980ab00aa 0x441b5801f0016 0x156c06c89fc801f) (w 0x13417d808d064a 0xdac00784cd0043 0x1c00f8011074a 0x2ac00680d0801f)) (q (w 0x1d3c2048022801b 0x2c3a887590eb6 0x96400180130982 0x73408583668047) (w 0x1d3c3cb89410812 0x8c470801b038e 0x1304002800b0026 0xc00f800f001a))) (q (q (w 0x18c13c401b8022 0xdcc00082ef0216 0x1c1438787030e1a 0x3c00684c10036) (w 0xc0098011003e 0x5a000c0050016 0x97425c881f114a 0x7bc074847d04be)) (q (w 0x2244527898f03e2 0x17fc29e85eb0ae2 0x2a405182930c02 0x13041bd84950dfe) (w 0x11a4088809d02da 0x1bf415480ab0862 0xbc01981350e4a 0xc00982d706d6)))) (q (q (q (w 0xe0400080050016 0x3600380110742 0x11400888e100c9 0x44001800d09e2) (w 0x82006c0010016 0x1c00883a506d6 0x21c01c809e801f 0x2c47087690e4a)) (q (w 0x104c024800f09e2 0xc000800d0022 0x60088001008a 0xe10a825304dd) (w 0x171c3e2804f0a0d 0x28416581590732 0x2e1e383730862 0x6401b83190885))) (q (q (w 0x179c2ee85190f72 0x14c423e851b06aa 0x188c09b88290a2a 0x3612b822104d2) (w 0x34005823111c5 0xa3450184310052 0x100c04e80810116 0x2e1b983c70c4a)) (q (w 0x3600080bd00b9 0x144030400f80aa 0x21c00586890cca 0x341c080050efe) (w 0x1e743ca87a3001e 0x2e00080070e2a 0x117c00e847f0185 0x184c17c849d0986))))) (q (q (q (q (w 0x17e4001803b024a 0xc140a285830a3e 0x19d43b084670662 0x1e743ca84310016) (w 0x140a987150f46 0x4007800d078e 0x1c3ca4003800e 0x24bc3c540058002)) (q (w 0x43b081530002 0x4e43bf40038006 0x1c5400280010f3a 0x34001800b8002) (w 0x2c01780010e5a 0x2e40764003801a 0x218400489bb0716 0x3c40d780c50abe))) (q (q (w 0xd416386648017 0xaf41ae82f10016 0x11a408888bd0012 0x1e74396855f10c2) (w 0x1d843ca802f0746 0xc012809d017a 0x164a004c0070002 0x28a005c0030342)) (q (w 0x95c129814d0ba6 0x2944f180410a3a 0x19941b682f1006a 0x22f415e82c90016) (w 0x1e7439684690222 0x24344802f0746 0x1e543d18025013a 0x1c00180010ec2)))) (q (q (q (w 0x5a004c0010e2a 0x72c12b8197002a 0x1afc0f781f1095a 0x15c4074847b08fa) (w 0x14f42f58a4f087a 0x2a405182930c02 0x2ac0b684950dfe 0x10c40888a2d0552)) (q (w 0xbc3ce872d08d2 0x1d343d18715013a 0x1dfc1b5839f0f2a 0xc3b080090f16) (w 0x43b88001000e 0x44cb80028013 0x361c080098012 0x11a43a6803100a9))) (q (q (w 0x43bf879d0f2a 0x1c5400380090006 0x439680010f16 0x46000877e801f) (w 0x2c34480d30cc9 0xe94026809d010e 0x4440088055099a 0x4007800508d2)) (q (w 0xc003800d0012 0x2609c8008800f 0x1400480070ec1 0x43ce80010022) (w 0x1e0008714800b 0x4ac000872d000a 0x1c0008003005a 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h44 h58 h59 h64 h79 h116 h120 h122 h123 h124 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755935 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1449 21),Z2385,Z3792⟩,⟨(R u12 (R u10 Z463 10) 12),(R Z1657 u128 128),Z2773,(R Z3954 u115 115)⟩,⟨Z924,(R u101 Z1892 101),Z3325,(R Z4052 u91 91)⟩,⟨(R u21 Z1140 21),Z2117,Z3614,Z4133⟩⟩,⟨⟨(R u65 Z65 65),Z1515,Z2468,Z3861⟩,⟨Z532,Z1732,(R (R Z2858 u115 115) u127 127),Z3994⟩,⟨Z990,(R u101 Z1934 101),Z3434,Z4070⟩,⟨Z1199,(R u124 Z2261 124),Z3656,Z4159⟩⟩,⟨⟨(R u12 Z158 12),Z1540,(R Z2565 u58 58),Z3896⟩,⟨(R u79 Z771 79),Z1771,(R u57 Z3106 57),(R Z4016 u127 127)⟩,⟨(R Z1040 u116 116),(R u101 Z1986 101),Z3510,Z4088⟩,⟨(R u120 Z1228 120),Z2335,Z3713,(R u120 Z1228 120)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1574 u15 15),(R Z2618 u59 59),Z3913⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1842 u44 44),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4034 u91 91)⟩,⟨(R u21 Z1078 21),(R u120 Z2047 120),Z3568,(R Z4113 u127 127)⟩,⟨(R (R Z1340 u74 74) u122 122),Z2361,Z3761,(R (R Z1340 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1475 85),Z2394,Z3817⟩,⟨(R u12 (R u10 Z473 10) 12),(R u37 (R u1 Z1672 1) 37),(R u120 Z2791 120),(R Z3960 u127 127)⟩,⟨Z936,(R u101 Z1898 101),Z3333,(R Z4056 u91 91)⟩,⟨(R u85 Z1156 85),(R (R Z2164 u105 105) u122 122),Z3618,Z4139⟩⟩,⟨⟨(R u1 Z91 1),Z1520,(R Z2484 u128 128),Z3874⟩,⟨(R (R Z640 u5 5) u15 15),Z1749,(R (R u120 Z2909 120) u128 128),(R Z3998 u107 107)⟩,⟨Z999,(R u101 Z1939 101),Z3441,Z4074⟩,⟨(R u120 Z1215 120),(R u37 Z2278 37),Z3663,(R u120 Z1215 120)⟩⟩,⟨⟨Z164,Z1544,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3901⟩,⟨(R u79 Z807 79),Z1782,(R u57 Z3118 57),Z4020⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),Z3517,Z4099⟩,⟨(R u57 Z1245 57),Z2342,Z3719,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z377 u16 16),Z1608,Z2651,Z3942⟩,⟨Z896,Z1862,Z3231,Z4038⟩,⟨(R u85 Z1103 85),(R u120 Z2053 120),Z3574,(R Z4117 u115 115)⟩,⟨Z1358,Z2367,Z3774,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1501,(R u79 Z2417 79),Z3824⟩,⟨(R u10 Z484 10),(R u101 (R u65 Z1698 65) 101),Z2796,Z3984⟩,⟨Z945,(R u37 Z1907 37),Z3341,(R Z4060 u91 91)⟩,⟨(R u85 Z1168 85),(R (R Z2169 u74 74) u122 122),Z3635,Z4143⟩⟩,⟨⟨(R u1 Z104 1),Z1529,(R u57 Z2490 57),Z3879⟩,⟨Z671,Z1755,(R u57 Z2924 57),Z4002⟩,⟨(R Z1013 u28 28),(R u37 Z1959 37),Z3488,Z4080⟩,⟨Z1219,(R u101 Z2304 101),Z3670,Z1219⟩⟩,⟨⟨Z186,Z1553,Z2600,Z3905⟩,⟨Z817,Z1791,Z3178,(R Z4024 u107 107)⟩,⟨(R u85 Z1061 85),Z2016,Z3525,Z4103⟩,⟨Z1288,Z2346,Z3733,Z1288⟩⟩,⟨⟨Z401,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3946⟩,⟨Z901,(R Z1869 u116 116),(R (R Z3236 u59 59) u64 64),Z4042⟩,⟨(R u85 Z1108 85),Z2059,Z3579,(R Z4123 u127 127)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2371,Z3780,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1511,(R (R Z2459 u16 16) u64 64),Z3835⟩,⟨(R u12 Z520 12),Z1726,Z2824,Z3988⟩,⟨Z957,(R u37 Z1912 37),Z3399,Z4066⟩,⟨Z1187,(R (R Z2194 u44 44) u59 59),Z3651,(R Z4149 u115 115)⟩⟩,⟨⟨(R u12 Z149 12),Z1536,Z2553,Z3883⟩,⟨Z717,Z1762,(R u57 Z2928 57),Z4008⟩,⟨Z1032,(R u37 Z1970 37),Z3501,(R Z4084 u107 107)⟩,⟨(R u120 Z1224 120),Z2329,Z3707,(R u120 Z1224 120)⟩⟩,⟨⟨Z288,Z1560,Z2607,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,(R Z3183 u58 58),Z4028⟩,⟨(R u85 Z1069 85),(R Z2035 u56 56),Z3557,(R Z4107 u115 115)⟩,⟨(R (R Z1336 u89 89) u122 122),Z2354,Z3756,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z1653,(R u101 (R u85 Z2742 85) 101),Z3950⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),Z3319,Z4048⟩,⟨Z1129,(R u57 Z2076 57),Z3598,(R Z4127 u107 107)⟩,⟨(R u124 Z1435 124),Z2375,Z3786,(R u124 Z1435 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1452 21),Z2387,Z3810⟩,⟨(R u12 (R u10 Z470 10) 12),(R Z1658 u128 128),(R Z2776 u56 56),Z3955⟩,⟨Z930,(R u101 Z1894 101),Z3327,(R Z4053 u91 91)⟩,⟨(R u21 Z1142 21),(R u10 Z2135 10),Z3615,(R Z4134 u115 115)⟩⟩,⟨⟨(R u65 Z67 65),Z1516,Z2470,Z3866⟩,⟨(R u12 (R u10 Z567 10) 12),Z1734,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3995⟩,⟨Z992,(R u101 Z1936 101),Z3436,Z4071⟩,⟨(R Z1205 u56 56),(R u124 Z2263 124),Z3658,(R Z4160 u127 127)⟩⟩,⟨⟨(R u12 Z159 12),Z1541,(R Z2566 u58 58),Z3898⟩,⟨(R u79 Z773 79),Z1773,(R u57 Z3111 57),Z4017⟩,⟨(R Z1041 u116 116),(R u101 Z1987 101),Z3512,(R Z4089 u115 115)⟩,⟨Z1229,Z2339,Z3715,Z1229⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1582 79),(R Z2619 u59 59),Z3916⟩,⟨Z883,(R Z1843 u44 44),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4035⟩,⟨(R u21 Z1080 21),Z2048,Z3569,(R Z4114 u107 107)⟩,⟨Z1352,Z2362,Z3762,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1487 85),Z2399,Z3820⟩,⟨(R u12 (R u10 Z474 10) 12),(R u37 (R u1 Z1677 1) 37),(R u120 Z2792 120),Z3981⟩,⟨Z941,(R u101 Z1901 101),Z3335,(R Z4057 u91 91)⟩,⟨(R u85 Z1157 85),(R (R (R Z2166 u74 74) u105 105) u122 122),Z3619,(R Z4140 u127 127)⟩⟩,⟨⟨(R u1 Z92 1),Z1521,(R Z2485 u128 128),Z3875⟩,⟨(R u79 Z645 79),Z1750,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3999⟩,⟨Z1001,(R u101 Z1940 101),Z3445,Z4077⟩,⟨Z1216,(R u37 Z2281 37),Z3665,Z1216⟩⟩,⟨⟨Z173,Z1545,(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z3902 u91 91)⟩,⟨(R u79 Z811 79),Z1785,(R u57 Z3124 57),Z4021⟩,⟨(R u21 Z1057 21),(R u101 Z1998 101),Z3519,Z4100⟩,⟨(R u57 Z1248 57),Z2343,Z3721,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z1627 u16 16) u28 28),Z2657,Z3943⟩,⟨Z897,(R Z1865 u116 116),(R (R Z3232 u59 59) u64 64),Z4039⟩,⟨(R u85 Z1104 85),(R u120 Z2054 120),Z3575,Z4118⟩,⟨(R (R Z1363 u28 28) u59 59),Z2368,Z3775,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1503,Z2435,Z3825⟩,⟨Z512,Z1712,Z2804,(R Z3985 u91 91)⟩,⟨Z946,(R u37 Z1908 37),Z3351,(R Z4063 u91 91)⟩,⟨(R u85 Z1170 85),Z2181,Z3639,Z4146⟩⟩,⟨⟨(R u65 Z118 65),Z1530,Z2511,Z3880⟩,⟨(R u10 Z690 10),Z1758,(R u57 Z2925 57),(R Z4003 u115 115)⟩,⟨(R Z1014 u28 28),(R u37 Z1960 37),Z3495,Z4081⟩,⟨(R u120 Z1221 120),(R u101 Z2311 101),Z3690,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z188 u76 76),Z1554,Z2601,Z3906⟩,⟨Z818,(R (R Z1815 u107 107) u115 115),(R (R Z3179 u58 58) u64 64),Z4025⟩,⟨(R u85 Z1064 85),Z2022,Z3545,(R Z4104 u107 107)⟩,⟨(R u10 Z1296 10),Z2348,Z3742,(R u10 Z1296 10)⟩⟩,⟨⟨Z403,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3947⟩,⟨Z903,(R Z1870 u116 116),(R Z3237 u59 59),(R Z4043 u115 115)⟩,⟨(R u85 Z1109 85),(R u57 Z2067 57),Z3591,(R Z4124 u107 107)⟩,⟨(R Z1367 u59 59),Z2372,Z3782,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1512,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3840⟩,⟨(R u12 Z521 12),Z1727,(R Z2829 u56 56),Z3991⟩,⟨Z959,(R u37 Z1913 37),Z3417,Z4067⟩,⟨Z1190,(R (R Z2195 u44 44) u59 59),Z3652,(R Z4152 u115 115)⟩⟩,⟨⟨(R u12 Z150 12),Z1537,Z2560,Z3884⟩,⟨(R Z718 u74 74),Z1763,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4013⟩,⟨(R Z1037 u116 116),(R u37 Z1972 37),Z3505,Z4085⟩,⟨Z1225,Z2330,Z3708,Z1225⟩⟩,⟨⟨(R Z296 u69 69),Z1562,Z2613,Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),Z1837,(R (R Z3184 u58 58) u64 64),Z4029⟩,⟨(R u85 Z1073 85),Z2042,Z3559,Z4108⟩,⟨(R (R (R Z1337 u74 74) u89 89) u122 122),Z2356,Z3758,(R (R (R Z1337 u74 74) u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1654 u128 128),Z2753,(R Z3951 u107 107)⟩,⟨Z920,(R u101 Z1889 101),Z3321,(R Z4049 u127 127)⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),Z3601,(R Z4128 u107 107)⟩,⟨(R u124 Z1438 124),Z2379,Z3787,(R u124 Z1438 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1458 21),Z2388,Z3813⟩,⟨(R u12 (R u10 Z471 10) 12),Z1659,(R Z2777 u56 56),Z3956⟩,⟨Z932,(R u101 Z1895 101),Z3328,(R Z4054 u91 91)⟩,⟨(R u21 Z1143 21),(R (R Z2138 u44 44) u58 58),Z3616,Z4135⟩⟩,⟨⟨(R u65 Z68 65),Z1518,Z2474,Z3868⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1735,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3996⟩,⟨Z993,(R u101 Z1937 101),Z3437,(R Z4072 u115 115)⟩,⟨(R Z1206 u56 56),(R u124 Z2266 124),Z3660,(R Z4161 u127 127)⟩⟩,⟨⟨Z160,Z1542,(R Z2567 u58 58),Z3899⟩,⟨(R u79 Z805 79),Z1774,(R u57 Z3112 57),(R Z4018 u91 91)⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),Z3514,(R Z4090 u115 115)⟩,⟨(R u57 Z1239 57),Z2340,Z3716,(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1587 79),(R Z2620 u59 59),(R Z3917 u127 127)⟩,⟨Z894,(R Z1844 u44 44),(R (R Z3209 u122 122) u125 125),Z4036⟩,⟨(R u21 Z1083 21),(R u120 Z2051 120),Z3570,Z4115⟩,⟨Z1353,Z2365,Z3763,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1496 u89 89) u125 125),(R Z2404 u15 15),Z3821⟩,⟨(R u12 (R u10 Z475 10) 12),(R u37 (R u1 Z1678 1) 37),(R u120 Z2793 120),Z3982⟩,⟨Z943,(R u101 (R Z1904 u69 69) 101),Z3337,(R (R Z4058 u91 91) u115 115)⟩,⟨(R u85 Z1159 85),(R (R (R Z2167 u74 74) u105 105) u122 122),Z3620,(R Z4141 u115 115)⟩⟩,⟨⟨(R u1 Z102 1),Z1525,(R Z2486 u128 128),Z3876⟩,⟨(R u79 Z647 79),Z1752,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4000⟩,⟨Z1008,(R u101 Z1941 101),Z3447,(R Z4078 u127 127)⟩,⟨(R u120 Z1217 120),(R u37 Z2287 37),Z3666,(R u120 Z1217 120)⟩⟩,⟨⟨Z177,Z1546,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3903⟩,⟨(R u79 Z812 79),Z1787,Z3158,Z4022⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,Z3521,(R Z4101 u127 127)⟩,⟨(R u57 Z1251 57),Z2344,Z3722,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z1628 u28 28) u64 64),Z2663,Z3944⟩,⟨Z898,(R Z1867 u116 116),(R (R Z3233 u59 59) u64 64),(R Z4040 u107 107)⟩,⟨(R u85 Z1106 85),(R u120 Z2056 120),Z3577,Z4119⟩,⟨(R (R Z1364 u28 28) u59 59),Z2369,Z3776,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1504,(R (R Z2456 u44 44) u64 64),Z3830⟩,⟨(R u12 Z515 12),Z1723,Z2806,(R Z3986 u91 91)⟩,⟨Z954,(R u37 Z1910 37),Z3388,(R (R Z4064 u91 91) u127 127)⟩,⟨Z1180,(R (R Z2191 u44 44) u59 59),Z3641,(R Z4147 u127 127)⟩⟩,⟨⟨Z141,Z1532,Z2541,Z3881⟩,⟨Z701,Z1760,(R u57 Z2926 57),(R Z4004 u115 115)⟩,⟨(R Z1015 u28 28),(R u37 Z1961 37),Z3496,Z4082⟩,⟨Z1222,(R u101 Z2317 101),Z3696,Z1222⟩⟩,⟨⟨Z284,Z1557,Z2604,Z3907⟩,⟨Z819,(R (R Z1817 u107 107) u115 115),(R (R Z3180 u58 58) u64 64),Z4026⟩,⟨(R u85 Z1065 85),Z2026,Z3546,Z4105⟩,⟨(R (R Z1310 u28 28) u58 58),Z2349,Z3746,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z404,Z1637,(R u37 (R u21 Z2720 21) 37),Z3948⟩,⟨Z904,(R u37 Z1875 37),Z3317,Z4044⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),Z3593,(R Z4125 u107 107)⟩,⟨Z1431,Z2373,Z3783,Z1431⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1513,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3841⟩,⟨(R u12 Z522 12),Z1728,(R Z2830 u56 56),Z3992⟩,⟨Z962,(R u101 Z1932 101),Z3432,Z4068⟩,⟨Z1193,(R Z2196 u59 59),Z3653,(R (R Z4153 u115 115) u127 127)⟩⟩,⟨⟨(R u12 Z155 12),Z1538,(R Z2562 u58 58),Z3885⟩,⟨(R Z720 u74 74),Z1765,(R u124 (R u123 Z3088 123) 124),Z4014⟩,⟨(R Z1038 u116 116),(R u37 Z1974 37),Z3508,Z4086⟩,⟨(R u120 Z1226 120),Z2332,Z3710,(R u120 Z1226 120)⟩⟩,⟨⟨Z300,Z1566,(R Z2615 u59 59),(R Z3911 u115 115)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1839 u44 44),Z3204,Z4032⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2043 120),Z3563,Z4109⟩,⟨(R (R (R Z1338 u74 74) u89 89) u122 122),Z2358,Z3759,(R (R (R Z1338 u74 74) u89 89) u122 122)⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),(R Z1655 u128 128),Z2770,Z3952⟩,⟨Z922,(R u101 Z1890 101),Z3322,(R Z4050 u91 91)⟩,⟨(R u21 Z1131 21),(R u57 Z2083 57),Z3611,(R Z4131 u107 107)⟩,⟨(R (R Z1441 u76 76) u91 91),Z2382,Z3789,(R (R Z1441 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1470,Z2390,Z3816⟩,⟨(R u12 (R u10 Z472 10) 12),(R u37 (R u1 Z1666 1) 37),(R u120 Z2790 120),Z3959⟩,⟨Z934,(R u101 Z1896 101),Z3331,(R (R Z4055 u91 91) u107 107)⟩,⟨(R u21 Z1144 21),Z2154,Z3617,Z4136⟩⟩,⟨⟨(R u65 Z71 65),Z1519,(R Z2482 u128 128),Z3873⟩,⟨(R (R Z639 u5 5) u15 15),Z1737,(R u120 (R Z2908 u116 116) 120),(R Z3997 u107 107)⟩,⟨Z996,(R u101 Z1938 101),Z3439,Z4073⟩,⟨Z1213,(R (R Z2271 u76 76) u107 107),Z3661,(R Z4167 u127 127)⟩⟩,⟨⟨(R u12 Z161 12),Z1543,Z2586,Z3900⟩,⟨(R u79 Z806 79),Z1775,(R u57 Z3117 57),Z4019⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),Z3515,Z4092⟩,⟨(R u57 Z1242 57),Z2341,Z3718,(R u57 Z1242 57)⟩⟩,⟨⟨Z372,Z1606,Z2650,Z3941⟩,⟨Z895,Z1855,(R (R Z3210 u122 122) u128 128),Z4037⟩,⟨(R u21 Z1085 21),Z2052,Z3572,Z4116⟩,⟨Z1355,Z2366,Z3764,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,(R u79 Z2412 79),Z3823⟩,⟨(R u10 Z478 10),(R u101 (R u65 Z1692 65) 101),(R u120 Z2794 120),Z3983⟩,⟨Z944,(R u37 Z1906 37),Z3339,(R Z4059 u91 91)⟩,⟨(R u85 Z1166 85),(R (R (R Z2168 u74 74) u105 105) u122 122),Z3632,Z4142⟩⟩,⟨⟨(R u1 Z103 1),Z1527,(R Z2487 u128 128),Z3878⟩,⟨(R u79 Z648 79),Z1753,(R u57 Z2923 57),Z4001⟩,⟨(R Z1011 u28 28),Z1958,Z3449,Z4079⟩,⟨(R u120 Z1218 120),Z2299,Z3668,(R u120 Z1218 120)⟩⟩,⟨⟨Z180,Z1550,(R (R Z2592 u113 113) u122 122),Z3904⟩,⟨(R u79 Z813 79),Z1788,Z3166,Z4023⟩,⟨(R u85 Z1060 85),Z2011,Z3524,(R Z4102 u127 127)⟩,⟨Z1256,Z2345,Z3724,Z1256⟩⟩,⟨⟨Z396,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),(R Z3945 u91 91)⟩,⟨Z899,(R Z1868 u116 116),(R (R Z3234 u59 59) u64 64),Z4041⟩,⟨(R u85 Z1107 85),(R u120 Z2057 120),Z3578,Z4122⟩,⟨(R (R Z1365 u28 28) u59 59),Z2370,Z3778,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1507,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3833⟩,⟨(R u12 Z516 12),Z1724,Z2823,Z3987⟩,⟨Z956,(R u37 Z1911 37),Z3395,Z4065⟩,⟨Z1182,(R (R Z2193 u44 44) u59 59),Z3645,(R Z4148 u115 115)⟩⟩,⟨⟨(R u12 Z146 12),Z1533,Z2551,Z3882⟩,⟨Z706,Z1761,(R u57 Z2927 57),Z4007⟩,⟨Z1029,(R u37 Z1969 37),Z3500,(R Z4083 u107 107)⟩,⟨(R u120 Z1223 120),(R (R Z2325 u105 105) u125 125),Z3706,(R u120 Z1223 120)⟩⟩,⟨⟨Z287,Z1558,Z2606,(R Z3908 u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1818,(R (R Z3181 u58 58) u64 64),(R Z4027 u115 115)⟩,⟨(R u85 Z1068 85),Z2029,Z3550,Z4106⟩,⟨Z1325,Z2353,Z3752,Z1325⟩⟩,⟨⟨Z405,Z1644,(R u101 (R u85 Z2736 85) 101),Z3949⟩,⟨Z906,(R u37 Z1879 37),Z3318,Z4045⟩,⟨(R u85 Z1112 85),(R u57 Z2074 57),Z3596,(R (R Z4126 u107 107) u115 115)⟩,⟨(R u124 Z1433 124),Z2374,Z3784,(R u124 Z1433 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1514,Z2465,Z3854⟩,⟨Z528,Z1729,(R u120 Z2842 120),Z3993⟩,⟨Z989,(R u101 Z1933 101),Z3433,(R Z4069 u107 107)⟩,⟨Z1196,Z2260,Z3654,Z4158⟩⟩,⟨⟨(R u12 Z156 12),Z1539,(R Z2563 u58 58),Z3886⟩,⟨(R Z723 u74 74),Z1770,(R (R u124 (R (R Z3104 u116 116) u122 122) 124) u128 128),(R Z4015 u127 127)⟩,⟨(R Z1039 u116 116),(R u101 Z1985 101),Z3509,Z4087⟩,⟨(R u120 Z1227 120),Z2333,Z3712,(R u120 Z1227 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1571,(R Z2616 u59 59),Z3912⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1840 u44 44),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4033 u127 127)⟩,⟨(R u21 Z1077 21),(R u120 Z2045 120),Z3564,Z4112⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),Z2359,Z3760,(R (R (R Z1339 u74 74) u89 89) u122 122)⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R Z1656 u128 128),Z2771,Z3953⟩,⟨Z923,(R u101 Z1891 101),Z3323,(R Z4051 u91 91)⟩,⟨(R u21 Z1133 21),Z2086,Z3613,(R (R Z4132 u107 107) u127 127)⟩,⟨Z1447,Z2383,Z3791,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
