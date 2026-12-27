import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992677) (lf 990909030104334484) (lf 3178801)) (node (lf 2951695242168969052172) (lf 103366241173668) (lf 15101321431) (lf 1277980)) (node (lf 14698127515) (lf 17114325179) (lf 15638257833) (lf 14698127515)) (node (lf 95119098552453) (lf 14631420108) (lf 69826438225983) (lf 95119098552453))) (node (node (lf 13221568645) (lf 4058562945784431820814) (lf 15101272279) (lf 3195211)) (node (lf 12013707411) (lf 1531963) (lf 53332488618016) (lf 117660629778496)) (node (lf 103914386137229) (lf 106115557105825) (lf 17114718439) (lf 103914386137229)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 3187075) (lf 56627600613383))) (node (node (lf 11208302727) (lf 11879702697) (lf 1810525) (lf 3309923)) (node (lf 99516339626131) (lf 35738221977645) (lf 1044961022799544484) (lf 139653010145376)) (node (lf 53330676293661) (lf 116561924366468) (lf 679987) (lf 53330676293661)) (node (lf 26940786663461) (lf 6510223439) (lf 3162391) (lf 26940786663461))) (node (node (lf 11342520453) (lf 3959857203) (lf 121510330736797) (lf 3309947)) (node (lf 14563942549) (lf 1564735) (lf 9076843046387410583718) (lf 14563942549)) (node (lf 15100813469) (lf 126457663250566) (lf 17114783975) (lf 15100813469)) (node (lf 483375) (lf 14430150867) (lf 3195173) (lf 483375)))) (node (node (node (lf 1106053) (lf 15906349229) (lf 51682885648454) (lf 3178813)) (node (lf 6493974569610265067656) (lf 1499191) (lf 14967038159) (lf 139649252048936)) (node (lf 981886983818403986) (lf 17114325167) (lf 136904835899561) (lf 981886983818403986)) (node (lf 125906229502117) (lf 7315529805) (lf 69826371108926) (lf 125906229502117))) (node (node (lf 11074183301) (lf 11745419407) (lf 16711950553) (lf 3342667)) (node (lf 29139004465171) (lf 8254890043) (lf 194620404039779) (lf 1572928)) (node (lf 8117414157133615939724) (lf 5704884293) (lf 140203773452495) (lf 8117414157133615939724)) (node (lf 10847144912193109417990) (lf 6375989319) (lf 3252619) (lf 10847144912193109417990))) (node (node (lf 13356032135) (lf 106114751766697) (lf 53332555767885) (lf 3309933)) (node (lf 12147990677) (lf 11658630518499585654812) (lf 57731273252903) (lf 1884262)) (node (lf 1297089473536073756) (lf 6912860231) (lf 2023635) (lf 1297089473536073756)) (node (lf 468400752277372936) (lf 6510223377) (lf 3293463) (lf 468400752277372936))) (node (node (lf 95117487743109) (lf 12282405043) (lf 53332690034775) (lf 105562780467216)) (node (lf 118757994430600) (lf 69823350956087) (lf 7047274597) (lf 118757994430600)) (node (lf 15101075617) (lf 5436383241) (lf 16577781943) (lf 15101075617)) (node (lf 12483674284) (lf 14430134419) (lf 3162407) (lf 12483674284)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 9076798002144061571270) (lf 3326269)) (node (lf 7674638256168252833928) (lf 34088551858198) (lf 1843297) (lf 105565330604086)) (node (lf 51129505521685) (lf 35738356260897) (lf 15906676909) (lf 51129505521685)) (node (lf 1026915284316102788) (lf 14027432133) (lf 2089185) (lf 1026915284316102788))) (node (node (lf 1105927) (lf 1450033) (lf 8255152219) (lf 3277149)) (node (lf 46731190509573) (lf 12819341499) (lf 57731139018789) (lf 126458065109076)) (node (lf 104464343318670) (lf 6778560517) (lf 1958121) (lf 104464343318670)) (node (lf 100616656707719) (lf 14966989007) (lf 3326211) (lf 100616656707719))) (node (node (lf 2751537159) (lf 12953460909) (lf 12839366271999406604316) (lf 3260783)) (node (lf 14295670933) (lf 106115557187741) (lf 495453140528414790) (lf 14295670933)) (node (lf 15100813469) (lf 6912794631) (lf 2056371) (lf 15100813469)) (node (lf 128104447385737) (lf 14027432081) (lf 3277083) (lf 128104447385737))) (node (node (lf 918828891648401540) (lf 12282388627) (lf 69825498701903) (lf 139647641436176)) (node (lf 118757994430600) (lf 11732417495893935570990) (lf 7047274537) (lf 118757994430600)) (node (lf 29139809902597) (lf 57179973910536) (lf 2056315) (lf 29139809902597)) (node (lf 7315267629) (lf 51132995510293) (lf 3309863) (lf 7315267629)))) (node (node (node (lf 4630814725) (lf 3154436111) (lf 1108007568621101254) (lf 3227973)) (node (lf 1812127763) (lf 135252682399922) (lf 53332555735073) (lf 125356540198966)) (node (lf 2213753419977885646860) (lf 35738289143840) (lf 69826438291503) (lf 2213753419977885646860)) (node (lf 25841275035655) (lf 15906480325) (lf 2040001) (lf 25841275035655))) (node (node (lf 2617434119) (lf 35737416572945) (lf 14967087323) (lf 3318163)) (node (lf 10182981046450943836164) (lf 1548349) (lf 486445941139210276) (lf 1753174)) (node (lf 122058542678158) (lf 125908377247941) (lf 1007699) (lf 122058542678158)) (node (lf 127005875298439) (lf 16040845519) (lf 3244303) (lf 127005875298439))) (node (node (lf 9731907719) (lf 11879653521) (lf 121510733455517) (lf 3252619)) (node (lf 47832446984199) (lf 106115557073053) (lf 128108608413863) (lf 47832446984199)) (node (lf 12953329809) (lf 127008023109831) (lf 1126035161941164210) (lf 12953329809)) (node (lf 1044931881915957384) (lf 6107603027) (lf 3211553) (lf 1044931881915957384))) (node (node (lf 11745239183) (lf 32988906012708) (lf 12913288357382577635406) (lf 117658213859356)) (node (lf 1270064576834273307) (lf 12953575607) (lf 15638257893) (lf 1270064576834273307)) (node (lf 55528894275589) (lf 181425459019852) (lf 17114816731) (lf 55528894275589)) (node (lf 7315365933) (lf 50583239688212) (lf 3244331) (lf 7315365933))))) (node (node (node (node (lf 155653) (lf 11611185293) (lf 990910679573102740) (lf 3260721)) (node (lf 2951695242168969052168) (lf 103366241173652) (lf 15101321423) (lf 139648446742556)) (node (lf 120407060603027) (lf 12819292335) (lf 136904835915945) (lf 120407060603027)) (node (lf 125905692598437) (lf 1679437) (lf 69827176546398) (lf 125905692598437))) (node (node (lf 10000375941) (lf 11879702695) (lf 16711885015) (lf 3244363)) (node (lf 14161191059) (lf 4228358203) (lf 8302034753247350751392) (lf 123158187999296)) (node (lf 6936696433977169445004) (lf 12953559201) (lf 16040911055) (lf 6936696433977169445004)) (node (lf 56628540203047) (lf 5436465223) (lf 3195139) (lf 56628540203047))) (node (node (lf 13355786375) (lf 106114751783057) (lf 53332555817045) (lf 3342691)) (node (lf 117108525670547) (lf 35738221977629) (lf 1062975421309026468) (lf 126459138850916)) (node (lf 53330676293649) (lf 125358017388676) (lf 67076786634802) (lf 53330676293649)) (node (lf 22542605918217) (lf 53331750412305) (lf 3211543) (lf 22542605918217))) (node (node (lf 11342585993) (lf 3557187603) (lf 1008927827197329612) (lf 3342715)) (node (lf 14563844233) (lf 35738356244535) (lf 9076870068535266164902) (lf 14563844233)) (node (lf 106113677893777) (lf 5436399685) (lf 17114783959) (lf 106113677893777)) (node (lf 163831125229612) (lf 14698586323) (lf 3227941) (lf 163831125229612)))) (node (node (node (lf 1204357) (lf 15906218125) (lf 51682885648406) (lf 3244349)) (node (lf 7674566190327676371080) (lf 30239992635415) (lf 17114587351) (lf 105565196386356)) (node (lf 1286173) (lf 9371810785588751548590) (lf 16712016041) (lf 1286173)) (node (lf 125905692565637) (lf 6241755205) (lf 572024230268092478) (lf 125905692565637))) (node (node (lf 13221666949) (lf 16040452263) (lf 1117015867454570708) (lf 3211601)) (node (lf 46731190509587) (lf 4228341787) (lf 15504023779) (lf 139650862661696)) (node (lf 8117414157133615890572) (lf 6778626117) (lf 1144045712428351662) (lf 8117414157133615890572)) (node (lf 100617059377319) (lf 7449731143) (lf 3260675) (lf 100617059377319))) (node (node (lf 891803995215036551) (lf 97318390276241) (lf 53332555767837) (lf 3342701)) (node (lf 14295474325) (lf 11658617006051033448476) (lf 61029808365607) (lf 2031736)) (node (lf 1319069) (lf 5302181895) (lf 2023603) (lf 1319069)) (node (lf 468400752277356552) (lf 12396644407632502292496) (lf 3326231) (lf 468400752277356552))) (node (node (lf 95118293082253) (lf 12550840499) (lf 69825498701915) (lf 116557896908816)) (node (lf 14496825492) (lf 69823350956079) (lf 57731273498665) (lf 14496825492)) (node (lf 1351717) (lf 57179973926980) (lf 16577650871) (lf 1351717)) (node (lf 1417261) (lf 1744981) (lf 3211559) (lf 1417261)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 999917878962176198) (lf 3162431)) (node (lf 1204243) (lf 30239925518358) (lf 53332690051153) (lf 116560447045686)) (node (lf 51131384602653) (lf 35738356162593) (lf 130307497500845) (lf 51131384602653)) (node (lf 1026919682631049348) (lf 14832771277) (lf 2089153) (lf 1026919682631049348))) (node (node (lf 1543577607) (lf 35737416622121) (lf 6376087635) (lf 3293533)) (node (lf 46732801187861) (lf 12685107355) (lf 486445941139456068) (lf 1736788)) (node (lf 122056529363086) (lf 55531042086981) (lf 1941681) (lf 122056529363086)) (node (lf 127005875314855) (lf 14966972615) (lf 3350935) (lf 127005875314855))) (node (node (lf 2751537157) (lf 11879686289) (lf 12839352759550854397980) (lf 3285391)) (node (lf 117108525670533) (lf 103916399665309) (lf 495453140528414758) (lf 117108525670533)) (node (lf 1319057) (lf 56630687948871) (lf 1859795) (lf 1319057)) (node (lf 792726454291169416) (lf 15101206673) (lf 3293467) (lf 792726454291169416))) (node (node (lf 918828892453707908) (lf 12550824083) (lf 69825364451415) (lf 100066027552796)) (node (lf 1269787) (lf 106115691405495) (lf 8121032805) (lf 1269787)) (node (lf 55528894308389) (lf 647245) (lf 8523833435) (lf 55528894308389)) (node (lf 4094009381) (lf 50583239802948) (lf 3326247) (lf 4094009381)))) (node (node (node (lf 9463472261) (lf 7449468967) (lf 1108007568553951430) (lf 3211591)) (node (lf 3422740499) (lf 135252212596902) (lf 53332622934096) (lf 126456051843126)) (node (lf 3394471141484863324172) (lf 35738289045536) (lf 69826438094895) (lf 3394471141484863324172)) (node (lf 56628003282983) (lf 13758931085) (lf 1843393) (lf 56628003282983))) (node (node (lf 4764917767) (lf 11215841098488869093392) (lf 16846151899) (lf 3342687)) (node (lf 10537312403) (lf 35738222026805) (lf 128108474179749) (lf 139652339056726)) (node (lf 1318945) (lf 117111747289221) (lf 1007667) (lf 1318945)) (node (lf 819750800968704134) (lf 14966972559) (lf 3178773) (lf 819750800968704134))) (node (node (lf 11342520455) (lf 12953460881) (lf 123709890928845) (lf 3187075)) (node (lf 1252030384766599174) (lf 103915996946589) (lf 9076870068535266394310) (lf 1252030384766599174)) (node (lf 15101075617) (lf 118211393151111) (lf 16712130791) (lf 15101075617)) (node (lf 1044931881915941000) (lf 5704933395) (lf 3244321) (lf 1044931881915941000))) (node (node (lf 13892722831) (lf 32988906012692) (lf 123710025195735) (lf 123155772080156)) (node (lf 1270064576834265106) (lf 12953575599) (lf 136904835916005) (lf 1270064576834265106)) (node (lf 10773348923201055662084) (lf 1695949) (lf 17114816699) (lf 10773348923201055662084)) (node (lf 11879686309) (lf 990910679573217476) (lf 3260715) (lf 11879686309))))) (node (node (node (node (lf 155655) (lf 15906218149) (lf 1761367) (lf 3309873)) (node (lf 2951695242168969035784) (lf 99517749035156) (lf 14967070935) (lf 125355600674856)) (node (lf 12550627475) (lf 140200551833775) (lf 16712016101) (lf 12550627475)) (node (lf 99517145063557) (lf 5436448837) (lf 69827176546366) (lf 99517145063557))) (node (node (lf 11074117765) (lf 12819243183) (lf 15101272277) (lf 3260747)) (node (lf 945853788618653843) (lf 4094124083) (lf 1859683) (lf 125357211287616)) (node (lf 8117288054694580748428) (lf 869299194305052832) (lf 16040911023) (lf 8117288054694580748428)) (node (lf 56628540137479) (lf 6376005711) (lf 3219847) (lf 56628540137479))) (node (node (lf 11208351879) (lf 12953460911) (lf 53332555816989) (lf 3178861)) (node (lf 117110136283283) (lf 35738221912093) (lf 1062977070777794724) (lf 1867876)) (node (lf 1297071879269613584) (lf 1630279) (lf 2056439) (lf 1297071879269613584)) (node (lf 468400752277372964) (lf 6510223437) (lf 3227927) (lf 468400752277372964))) (node (node (lf 1155085) (lf 3959873587) (lf 1008927827197264028) (lf 85771570872336)) (node (lf 14563942537) (lf 69823350956091) (lf 9076870067985174806694) (lf 14563942537)) (node (lf 12953329809) (lf 7047012421) (lf 17114783927) (lf 12953329809)) (node (lf 1433773) (lf 14295916691) (lf 3309861) (lf 1433773)))) (node (node (node (lf 1204359) (lf 8707709976289488437388) (lf 47834259308566) (lf 3277117)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 17114587343) (lf 123157382692916)) (node (lf 51131384569883) (lf 1581121) (lf 200118431744044) (lf 51131384569883)) (node (lf 125906229436549) (lf 7315628109) (lf 9408965512754617893054) (lf 125906229436549))) (node (node (lf 13221798021) (lf 12819226767) (lf 6376104027) (lf 3178845)) (node (lf 46732801122323) (lf 8254906427) (lf 1876069) (lf 117661971955796)) (node (lf 14966841505) (lf 6778691653) (lf 1958125) (lf 14966841505)) (node (lf 96218610196615) (lf 7449862223) (lf 3293443) (lf 96218610196615))) (node (node (lf 1122313) (lf 11879686313) (lf 53332555702301) (lf 3211631)) (node (lf 12147925125) (lf 11658630518499183001628) (lf 56631493189671) (lf 2080894)) (node (lf 10805813393) (lf 6912925767) (lf 2056419) (lf 10805813393)) (node (lf 92919941079177) (lf 14027448465) (lf 3162395) (lf 92919941079177))) (node (node (lf 112710479126669) (lf 12148170899) (lf 53332690001999) (lf 126453501706256)) (node (lf 14496727176) (lf 69823216705591) (lf 8121032807) (lf 14496727176)) (node (lf 29140078370853) (lf 57179302821896) (lf 2039929) (lf 29140078370853)) (node (lf 3288703013) (lf 51132995625029) (lf 3227943) (lf 3288703013)))) (node (node (node (lf 2483200005) (lf 7449485359) (lf 1108007568621101266) (lf 3211583)) (node (lf 1543675923) (lf 34088551759894) (lf 53332690051105) (lf 117659958689846)) (node (lf 51131384569877) (lf 35738221944865) (lf 1957999) (lf 51131384569877)) (node (lf 1368103) (lf 15906513101) (lf 17114603713) (lf 1368103))) (node (node (lf 2617319431) (lf 35737416622097) (lf 8255168603) (lf 3342685)) (node (lf 46732801122309) (lf 12819325083) (lf 486445941139456036) (lf 139652204838996)) (node (lf 122058542678170) (lf 55531042021381) (lf 1071986469257216176) (lf 122058542678170)) (node (lf 127004935774343) (lf 16040714439) (lf 3178761) (lf 127004935774343))) (node (node (lf 2751602697) (lf 106114751733905) (lf 123709890978005) (lf 3309935)) (node (lf 7822230220957683957892) (lf 106115557138605) (lf 468430992672604198) (lf 7822230220957683957892)) (node (lf 1581217) (lf 56630687883271) (lf 1859763) (lf 1581217)) (node (lf 1044931881915957412) (lf 1728595) (lf 3326235) (lf 1044931881915957412))) (node (node (lf 1216014783430647814) (lf 1482805) (lf 69825364418639) (lf 105563585773596)) (node (lf 1270046982634954770) (lf 12953575611) (lf 7047258153) (lf 1270046982634954770)) (node (lf 55528088969221) (lf 745549) (lf 8523833403) (lf 55528088969221)) (node (lf 3020201997) (lf 50583239802900) (lf 3162411) (lf 3020201997)))) (node (node (node (lf 10000343173) (lf 4228243471) (lf 136903762043093) (lf 3227975)) (node (lf 3025491222364862709779) (lf 135252682399910) (lf 53332622934048) (lf 1490998)) (node (lf 103914386186381) (lf 35738154827808) (lf 1648378493358686254) (lf 103914386186381)) (node (lf 30239321546759) (lf 15906611405) (lf 139654621561024) (lf 30239321546759))) (node (node (lf 4765048839) (lf 11215908654132681342992) (lf 14967070875) (lf 3162467)) (node (lf 12147925139) (lf 35738222026781) (lf 1062977070778040516) (lf 125359358771296)) (node (lf 35736342732817) (lf 125907840311429) (lf 811091) (lf 35736342732817)) (node (lf 1035923583082487942) (lf 16040714383) (lf 3227925) (lf 1035923583082487942))) (node (node (lf 9731907717) (lf 1466419) (lf 123709890928797) (lf 3219847)) (node (lf 1252047976952643590) (lf 864795044787683500) (lf 9076870068535266394278) (lf 1252047976952643590)) (node (lf 10805813393) (lf 127008023044231) (lf 16712130775) (lf 10805813393)) (node (lf 385069) (lf 6107619411) (lf 3277089) (lf 385069))) (node (node (lf 13892706439) (lf 29140413874196) (lf 15101321435) (lf 125354795368476)) (node (lf 10537361555) (lf 12819325111) (lf 128108608659625) (lf 10537361555)) (node (lf 10773348927599370608644) (lf 1794253) (lf 2089087) (lf 10773348927599370608644)) (node (lf 12685025453) (lf 990910679573217428) (lf 3309867) (lf 12685025453))))) (node (node (node (node (lf 141838207991812) (lf 12684992653) (lf 52232641372183) (lf 3326257)) (node (lf 79724190736521) (lf 103366241058964) (lf 17114587355) (lf 1376296)) (node (lf 14698111123) (lf 17114325175) (lf 15638241449) (lf 14698111123)) (node (lf 125906229469349) (lf 6241787981) (lf 69827176415294) (lf 125906229469349))) (node (node (lf 13221601413) (lf 12819226791) (lf 16711885013) (lf 3293515)) (node (lf 1220629) (lf 4094124059) (lf 6913040483) (lf 126456722931776)) (node (lf 8117414157133615939732) (lf 1613893) (lf 17114718383) (lf 8117414157133615939732)) (node (lf 10847144907794660253702) (lf 7449747535) (lf 3227907) (lf 10847144907794660253702))) (node (node (lf 13355835527) (lf 11879702673) (lf 51133398294557) (lf 3244397)) (node (lf 10537312389) (lf 33538661785629) (lf 1892455) (lf 139653278580836)) (node (lf 1297089471455658000) (lf 5839118407) (lf 2023651) (lf 1297089471455658000)) (node (lf 468396903785332744) (lf 53331750395921) (lf 3277079) (lf 468396903785332744))) (node (node (lf 86321394720901) (lf 3691405331) (lf 1826911) (lf 100065222246416)) (node (lf 10738630792) (lf 35738356211759) (lf 1908841) (lf 10738630792)) (node (lf 15100813457) (lf 4765294601) (lf 16577781975) (lf 15100813457)) (node (lf 1532079) (lf 14698602707) (lf 3326245) (lf 1532079)))) (node (node (node (lf 9798992004) (lf 1433647) (lf 51682885550102) (lf 3309885)) (node (lf 7674638256168252850312) (lf 34088551858214) (lf 9371954918371161194702) (lf 1474612)) (node (lf 33537319477269) (lf 35738356260913) (lf 15906676941) (lf 33537319477269)) (node (lf 810742502202318980) (lf 6241755149) (lf 2089209) (lf 810742502202318980))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 6241869907) (lf 3244381)) (node (lf 29139004465157) (lf 4501284810151336230938) (lf 55531981545509) (lf 123159530176596)) (node (lf 12819062927) (lf 5704818693) (lf 16040960177) (lf 12819062927)) (node (lf 127005338443943) (lf 14027448519) (lf 3318163) (lf 127005338443943))) (node (node (lf 1140924423) (lf 106114751766673) (lf 51132995575837) (lf 3244399)) (node (lf 14295408773) (lf 106115557187765) (lf 61029808136231) (lf 14295408773)) (node (lf 12953329821) (lf 5839052807) (lf 2056403) (lf 12953329821)) (node (lf 97318121808009) (lf 15101206733) (lf 3244315) (lf 97318121808009))) (node (node (lf 95118293049477) (lf 12550856883) (lf 69825498701911) (lf 1179664)) (node (lf 14496825480) (lf 69823216672815) (lf 66527500754985) (lf 14496825480)) (node (lf 55528357437477) (lf 57179973926920) (lf 136905708339416) (lf 55528357437477)) (node (lf 4094042157) (lf 46734814781461) (lf 3260711) (lf 4094042157)))) (node (node (node (lf 4630683653) (lf 4228243495) (lf 1108004270019068102) (lf 3350935)) (node (lf 3422724115) (lf 104465887019174) (lf 53332689952801) (lf 123157516910646)) (node (lf 51131384569869) (lf 35738289143856) (lf 69826438291535) (lf 51131384569869)) (node (lf 30239724216359) (lf 14832738501) (lf 2040033) (lf 30239724216359))) (node (node (lf 4764803079) (lf 35737416605737) (lf 4501428942933745877018) (lf 3211615)) (node (lf 10182836931262867980292) (lf 16845889723) (lf 468429893160960036) (lf 136353804124246)) (node (lf 999903581619568782) (lf 11953940565911115702276) (lf 1007715) (lf 999903581619568782)) (node (lf 127005875364007) (lf 13893165199) (lf 3211529) (lf 127005875364007))) (node (node (lf 9740061023700435124228) (lf 12953460905) (lf 123709890977949) (lf 3342703)) (node (lf 47832446984211) (lf 106115557138589) (lf 495453140528185382) (lf 47832446984211)) (node (lf 1843361) (lf 12027736550504854511622) (lf 1728691) (lf 1843361)) (node (lf 1044928033423917192) (lf 5839167571) (lf 3178785) (lf 1044928033423917192))) (node (node (lf 9731956871) (lf 33538661720085) (lf 12913288357932669026382) (lf 116558702215196)) (node (lf 1270064574820999186) (lf 106115691372719) (lf 8121032745) (lf 1270064574820999186)) (node (lf 55528894341157) (lf 745551) (lf 1702429936633724986) (lf 55528894341157)) (node (lf 7315234853) (lf 46734747664404) (lf 3195179) (lf 7315234853)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 14564384981) (lf 3162443)) (node (lf 10403094675) (lf 1107989974220161190) (lf 53332622835744) (lf 116561118134336)) (node (lf 121508719730843) (lf 12953575613) (lf 1648386740299874350) (lf 121508719730843)) (node (lf 56628540153895) (lf 14832738445) (lf 3162371) (lf 56628540153895))) (node (node (lf 9597689991) (lf 106114751783081) (lf 9224371956933029675162) (lf 3228003)) (node (lf 14295408787) (lf 33539064504349) (lf 1062977070778040484) (lf 1835104)) (node (lf 53328528777233) (lf 125908377182341) (lf 811059) (lf 53328528777233)) (node (lf 1384489) (lf 1712209) (lf 3326229) (lf 1384489))) (node (node (lf 92918464454789) (lf 3691421747) (lf 123709890863261) (lf 3277179)) (node (lf 1252047979033059334) (lf 864795044787617948) (lf 8781695141208057757862) (lf 1252047979033059334)) (node (lf 12953329821) (lf 117661570228358) (lf 16712130743) (lf 12953329821)) (node (lf 483373) (lf 5839151123) (lf 3178789) (lf 483373))) (node (node (lf 927837190414786694) (lf 32988905898004) (lf 123710025162959) (lf 126454307012636)) (node (lf 12550643867) (lf 140200551866551) (lf 16712016103) (lf 12550643867)) (node (lf 99517413531813) (lf 1794255) (lf 69827243532351) (lf 99517413531813)) (node (lf 11879686285) (lf 972894631594852500) (lf 3326251) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1022367c34d0811 0xa72368c35308da 0xa6214bc2970a96 0xf5c205429d84d2) (w 0x1b5629c85868da7 0xa0a36bc39b00e1 0xd3420746d985ae 0xbbc0cb828e8db7)) (q (w 0x177c2fc817b03c6 0x167c2d385a10b52 0x8bc03f46dd800e 0x152c2aa84dc8dbf) (w 0x1b8e29d82908dc3 0xc2a372c25f0521 0xfd2373c27304e2 0x158c20a46e987ae))) (q (q (w 0x104c2a484188dd7 0x106632985ee8827 0x56e35f815b0d51 0x7a22f7c15701dd) (w 0x3ba17ac2f505f6 0xf5c20446ed82aa 0x1bc632e86208ddf 0x55c379c6ed0d45)) (q (w 0xc1c14b46f581de 0x1be629e84b68def 0x1bee2b283070531 0x105237ec56b0531) (w 0xba42c346ff8902 0x1c0e2e180da8e03 0x372382c14b0261 0x9240f447078b86)))) (q (q (q (w 0x87410c828e8493 0x1c260a581328433 0x15ba385c25f04f9 0x16bc2e4470d8abe) (w 0x17f431c86268b5f 0xa0a2e4c1e306f2 0x1c46062870f84da 0x17fa389c2e10531)) (q (w 0xff22ffc1e30b66 0x159414c471587c2 0x1c660d882968e2f 0x1baa38dc53f096d) (w 0x52c07446eb8916 0x171632c85c48e3b 0x36c2e5c5b30b95 0x1c860fd81e88e3f))) (q (q (w 0x7a2391c1ab052d 0x57c35142ff85fe 0xf5c1fb472582c2 0x1ca624084128e4f) (w 0xa6a395c5730b0d 0x39a396c5490aae 0x159414d472f82aa 0x1cce2a083f68e63)) (q (w 0xa6a2fec5fd03c5 0xb0c13d47358ad6 0x9ea39cc25f0e6f 0x4ec18e473b84be) (w 0x1cfe174828e8e7b 0x9ea21ec43d091d 0x11bc20447418a82 0xde4378864c8e87))))) (q (q (q (q (w 0x1c023a3c51d0e8b 0x1d26237873f0a76 0x127a3a5c2c30639 0x19642d3474d8286) (w 0x1d4600385f90e9f 0xde4003874f0c45 0x168c2d287028e9f 0x15442c645a5800e)) (q (w 0x1d4e12f82788e07 0xfca3aac2690509 0xf5c3a14757865a 0x1d6e12f828e8eb3) (w 0xc2a3aec173096d 0xc2e09c8133056a 0x2922d8c5b30b61 0x14cc0ed45b384da))) (q (q (w 0x12ca299c187097e 0x7a23afc3f30a7a 0xa1414182fd0402 0x1c3a3b0c269053a) (w 0x5cc0e2470f8182 0x1d9613781e88ec7 0xfd23b3c2e90eb5 0xa3a3b4c44b0166)) (q (w 0x5ac13e476b8a76 0x5cc27a84b68edb 0x1dc619686a48edf 0x10523b9c57b03d1) (w 0x13d40e34775890a 0x16a42d380068eef 0x16a62a083f48b4f 0x9f23bcc32d07f1)))) (q (q (q (w 0xbe414c45a98b52 0x1df607f81348ef7 0x195a3bfc32d06d9 0xcb434c47818bfe) (w 0x6dc3b282988f07 0x1e1e13482808f0b 0x4a23c4c1af03d1 0x1d440f1478b81fe)) (q (w 0x1e361e484a08ea3 0x78a3c7c53b04f5 0x14fc14745f98bf2 0x188e31183788f23) (w 0x7a23c9c2cf03d1 0x1b32169c2db05a6 0x40421f42db8b1e 0xa0a3cac579090e))) (q (q (w 0x14ec2c347978402 0x1e6e22483f28f33 0x167e2d0859f000d 0x1a042d0c44b07e9) (w 0x1e7e225849c8f3b 0x16323d0c3070b19 0x10322bcc579090e 0xb943c047a387ae)) (q (w 0x160c2c3821f0a3a 0x1e9e12f82928f4b 0x13023bbc1730eed 0x1ac04647a9867e) (w 0x1eb612e827a8f57 0xa622e6c65b0b99 0x94c04647af84ba 0x1d361e4874c8f63)))))) (q (q (q (q (q (w 0x9c42ac47b38cde 0x3f405247b587ca 0xf9413880c30f6f 0x1eee180858c8f73) (w 0x15ba3dec4270add 0x13642ad87bf8846 0xd143ac82da8f83 0x1ef435987c10d72)) (q (w 0x49a26cc4d90ab6 0x54c07747c18202 0x1f1604f81328f87 0xc723e3c3e10829) (w 0x1bc431b47c98472 0xb7223cc47906f2 0x15ec3dd42dd8566 0x1eee114807e8de3))) (q (q (w 0x1bea0ffc1ff03d1 0x1e4a381c3070e06 0x10a42b7479385aa 0x1f2e1d784a28853) (w 0x12d23e6c3e107fd 0x15ba25ac27d0a7e 0x62417a47cf883a 0x1f4e03c808e8fa3)) (q (w 0x1f562b583e9082d 0xb4616882d903d1 0x4aa3ebc0490535 0x14642e447d98406) (w 0x14f426a47db8a2e 0x1f7e1a284e48fbb 0x7407547e18a2a 0x33c1fe47e381de)))) (q (q (q (w 0x1f9e22084028fcb 0xa1a3f4c7dd0819 0x103200ec01d003e 0x89439047eb869a) (w 0x1c8602184e0844b 0xdc23f6c0d107fd 0x155414247ef864e 0x1fce1f087ec8fe3)) (q (w 0x13822d8c5b1000d 0x1fd625584f90ace 0x4e23fbc05506e1 0x1dc04747f980f2) (w 0xbfe18282fe8ff7 0xa120f3c1e705bd 0x89c14d4305831a 0xa723fec269053a))) (q (q (w 0x1e5c14247ff8ad2 0xa5c11481388f2f 0xbfc14e48018606 0xd3425384d49007) (w 0x1d863fe8760900b 0xdb23fec5651005 0x12ac26d4803869a 0x202601083fe900f)) (q (w 0x1bea405c2f9052d 0x1534261480d84d2 0x204619686c4901f 0x204e01282030321) (w 0x1b5a36fc3bd0dbd 0x1143dd46d7804e 0x1f3e2ae87ce8f77 0x1b623f9c41f0fe5))))) (q (q (q (q (w 0x152c14146d98192 0x205e2af8298902b 0x1e12402c4e91009 0x16b400347858ad2) (w 0x168e2d180068b5b 0x78a003c5ab000d 0x17dc0f145ab8bea 0x78e2fd81e28beb)) (q (w 0xde22fbc61f06f1 0x18941bc45fb8c42 0x188631383788c3f 0x12a21bcc62906f1) (w 0x190c25446258c7e 0x18a632084a88c4f 0x15da254c63d0951 0x198c2bb463d8cbe))) (q (q (w 0x15de33085768c7f 0x1702309c65b0c25 0x196c2f445c18cb6 0x16ae32d85aa8bd3) (w 0x12a22fbc65b0bed 0x19742f044a98cb6 0x168e32e85a28bc3 0x17ea2fac65d0be9)) (q (w 0x19642de45fb8cba 0x178e32c85e28b7b 0x18622f6c6590bd9 0x196430e46198cb2) (w 0x189632c86248c3b 0x180a320c6530ca1 0x194c00346038ca6 0x78e32981e2800f)))) (q (q (q (w 0x174a30fc6530c3d 0x18e431945d38c72 0x16b631c85ac8c67 0x179a310c6390c41) (w 0x185c2ea45e78c2e 0x17ce30b85f28bab 0x18422dfc6170b7d 0x185c30346118c2e)) (q (w 0x185e3c282968c0f 0x9f2299c5090a65 0x5cc25a46398a7e 0x190e0b984b8896b) (w 0x19460b9871b04f1 0x1d42329c2c30d01 0x5c432cc26304c2 0x64232dc27f04f6))) (q (q (w 0x6461428797003e 0x6cc32ec56909c1 0x9ac28882de8cbf 0x1fc41438285097e) (w 0xa0a330c507030e 0x15ec331c79705be 0xbfc38b457b8aa2 0xf7c1a785a68f0b)) (q (w 0x1a6240cc40b081e 0x13cc362469989e6 0xa1c409812a9037 0xf6c1ec874e9027) (w 0x207e399827a903b 0x20860cd81a10ea1 0x93e127824303d1 0x1caa411c2e10649))))))) (q (q (q (q (q (q (w 0x26407b472b88d6 0x3de1f480a48133 0x30606080fd04da 0xa42412c44306f1) (w 0x9a43bd482784ce 0x20a622183f28ef7 0x110c415c46b0939 0x18360f1860c905b)) (q (w 0x1114415482f8596 0x20c60cf84d49057 0x1612419c19d0525 0x162241ac213042a) (w 0x8f441bc213042a 0x17dc322850c9073 0x20d241ec1f11077 0x1dae10982110ed6))) (q (q (w 0x143241fc0170971 0x14fc26a484183e2 0x2116109828e9087 0x1342423c03b09a9) (w 0x1a02424c3a9075a 0xe4423484b85ae 0x21361c48840908f 0x12ca427c48b0d99)) (q (w 0x5d441f4851894e 0xe2c1c684b8907f 0x21042ff864a90a7 0xb942ba858690ab) (w 0x21662c986cc90af 0xe34259485b8d52 0xb8415c831890bb 0x127c1d3858290bf)))) (q (q (q (w 0xf041b7486188e2 0x2196016800e90c7 0x1632433c015038d 0xb842c348698a42) (w 0xe141c4875e90d7 0x1d7e2ba85848713 0x21b61ff839708c9 0x188a437c6570a39)) (q (w 0x17f2438c3570c3a 0xc6a439c233046e 0x6dc26e487585d6 0xf1425048778a4a) (w 0x21ee173831a90f3 0x10522a6c54d0b19 0xaf418c487d8ad6 0x22061ea83f290ff))) (q (q (w 0x12da441c8570b91 0xe5c1a14885894e 0x314443c3fd07fe 0xe5c1c0400b8016) (w 0x1882444c3fd07fe 0x21ea445c47108d6 0x11ac311487b8466 0xf0424f488d88e2)) (q (w 0x224628a8588911f 0x21e2414c3d91051 0x10741fe48798892 0x12241c0489387c2) (w 0x9140f44895890a 0x8ac0dd424584a2 0x3a115c4e109b6 0x1b4095489787d2))))) (q (q (q (q (w 0x91c03c808c9133 0xdac1d4849e9137 0xe9423c489d8782 0x22861a4836a913f) (w 0xa3a424c849093d 0x1342451c2e70346 0x2124452c3a70746 0x1dc033800e9093)) (q (w 0x147a453c08f0122 0x6c03948a98c9a 0x1e7a00dc08d011e 0x8b403f40738282) (w 0xd8203fc1350266 0x105c23f88ab8086 0x108437f48ad882a 0x1c8602087208dff))) (q (q (w 0x4c2457c05d01e1 0x1cb420b48b180f2 0x22ce233849a8e5b 0x22d620a83b306c1) (w 0x22e61f488b7882e 0x1643e148bb8aba 0x22f63f884c08f87 0x6f236fc6df0b19)) (q (w 0x1b7a45fc2290ad2 0x1f7436746df8aa2 0xb8414b81950fbb 0x14440c484be9183) (w 0x136c26c84dc8313 0x205e181881689b3 0x39a461c4ab097d 0x12f2462c0c700ba)))) (q (q (q (w 0x105a463c4fb0956 0x12ac26c48c987c2 0x20ea465c55b09f6 0xcb425b48cd83ee) (w 0x5641278324919f 0x10b421983f491a3 0x234e0cf82928867 0x4e246ac46f00e5)) (q (w 0x1584434422f845e 0x235e0c3828690d3 0x1bae1f0841f0dd5 0x1f2a46cc25f0a85) (w 0x2cc39b47cb88fe 0x105a46ec25f11b7 0x8140c748df8ace 0x23860aa80ea840b))) (q (q (w 0xc5a471c15501e1 0xecc20b48e585d2 0x5a407548e7882a 0x23ae20e841491d3) (w 0x23b60a9806301cd 0xffa477c2e90631 0x762478c3fd072e 0x21b41fe48f384b2)) (q (w 0x23d611c831a90db 0x23aa1adc35b0825 0x232a475c55d07c2 0x67c3a448f78a42) (w 0x23e602d81d88e93 0xff247dc2f50649 0x11fc1ad48fd87ca 0x11fe25584c086b7)))))) (q (q (q (q (q (w 0x15ba47fc2e90521 0x1b404849018a06 0x50418c490387a2 0x57c0648126920b) (w 0x34420f8714920f 0x1dd61f387748e2b 0x1052484c2e1053d 0x9c414d490b87ce)) (q (w 0x130410284bc921b 0x243e053876c840b 0x1e82488c5110989 0x148438147a18aca) (w 0x244e0d9829a8e07 0x3aa48ac0d10509 0xac076491782ae 0x10c39649198042))) (q (q (w 0x1ef2396c56b0082 0x15ac3e3491b8abe 0x24763d682988f8f 0x247e0c380bd0509) (w 0x292490c203031d 0x144425f41038206 0x1d560c387549247 0x104c20a835d112d)) (q (w 0x31c00748978ace 0x1d42493c0bb124b 0x228c14982e3012a 0x14143df4929851e) (w 0x9ac140492b8ad6 0x8fc1244281830e 0x6bc12081d8847f 0x24b62b084da8493)))) (q (q (q (w 0x24be1c6842d06f1 0x24c617682ef0b91 0x75a499c02d031d 0x197a49ac1db0446) (w 0x2d42d849378956 0x3142d94939815a 0xad408440c587ca 0xad615881e88213)) (q (w 0x4ca32cc65904f5 0x10ac07541098212 0x24f61b1849a9277 0x13f449b493f8812) (w 0x364419817a926f 0x17f42fc85ad0bc6 0xa4c01e840c9283 0x54c073494381b2))) (q (q (w 0x251e23786d2928b 0x1fb2182c0cd0609 0x59c04747ed884e 0x1cb4077494987a6) (w 0x25362ab82849297 0x106a4a7c3990681 0x24524a8c58d0a9e 0x16ca48ac7bd0a96)) (q (w 0x225a4a9c3e501fa 0x23ea4aac1570fc6 0xb3c14048fb82aa 0x255e3a2851e8503) (w 0x256626e83b506bd 0x197a4adc05b01cd 0xb0c13c495992b2 0x257e2b9854292bb))))) (q (q (q (q (w 0x13624b0c04d06e1 0x15ac46444d98ab6 0x926280824892c7 0x22ea483c2d7120d) (w 0x15ac20d48bb801a 0x229e0a688a692cb 0x137e26f854709c5 0x2a271c26d123d)) (q (w 0xe1c1c4400b87ca 0x247e0b9870a8713 0x207449c882507e5 0xdb41e283c100a2) (w 0xde2412c0b506d6 0x1d724b3c4430892 0x211c3a8475d894e 0x9e410982a3012a))) (q (q (w 0x1d6c14981c504fa 0x9e23a8c19f04be 0x97c3a881c503de 0x4413e4751833e) (w 0x13ac0e3825f0ea2 0x1d460b984a7033e 0x9f2423c6270a85 0xf5c3ab496982f2)) (q (w 0x5460a8812a92d7 0x259a4b6c15701e1 0x25be3ab83f71272 0xa9615182a5051d) (w 0x854109879109a5 0xb425d83428f23 0x25c602d800e8977 0x129c4b9c34d09a1)))) (q (q (q (w 0x25de29e83f492eb 0x1a3c34e880d0d99 0x16c0d881d692f3 0x3400480d492f7) (w 0x17ec31b847692fb 0x35c13382928c6f 0x167c2dd80b692ff 0x260e0f6817c9303)) (q (w 0x1cba4c2c13f0941 0x10024c3c0d100c2 0x16c397498988ca 0x344271800f1317) (w 0xc8c073498d930e 0xa14136800f00b6 0x26464c380d1131f 0x26224c9c0d10e5d))) (q (q (w 0x123c11749898686 0xe4c117c5930a6a 0x8ba4cac37b073a 0x265420083990722) (w 0x41c17a898906f6 0x16c00783e5018a 0x8fc4c980e503a2 0xb5c4c689910f26)) (q (w 0x261c06882d5059e 0x95c47d40e5883e 0x344072828702fe 0x261c47c800e81cb) (w 0xc840e780f0820f 0x61c005810681e3 0x2e06880e501e2 0x261c068898f050d)))))))) (q (q (q (q (q (q (q (w 0x3440e688e281e3 0x221a083c0f101ca 0x261c06882830aae 0x736078818701ca) (w 0x73400581d111c5 0x39406880f1020e 0x12cc0fb850c8017 0x2602072c53d096e)) (q (w 0xad2078c0d701b2 0x494093822d040e 0x372083c1350e12 0x736148828f0072) (w 0x160a0e7c0430825 0x16120e8c57308e6 0x11d42e441f78dc6 0x154c200422d88e6))) (q (q (w 0x109c20f86b6845f 0x16c0d881d8847f 0x16b42f881a6856b 0xb5630f8630859f) (w 0x14d2190c3c90cdd 0x16b42f2452b8a56 0x11bc2c446b782f6 0xc7417188728dc7)) (q (w 0xfa443e47098632 0x238e0b9827c90fb 0x82e10582090255 0x23e644b83610825) (w 0x9e413d80150d6d 0xfdc13b84b88d6f 0x10224c3c32d09e6 0x189a4c4c475068e)))) (q (q (q (w 0x26361a6834f1272 0x26024c7c17704f1 0x11a43114991812a 0x85428e499388da) (w 0x1e140d58764932b 0xca43a74765852e 0x244e2b48912932f 0x266613e853f0edd)) (q (w 0x13724cdc04306bd 0xcb41fb499d89f2 0x26860cf828e933f 0x26824d1c19f0391) (w 0x112c25049a184be 0x269e2ff886e934b 0x24ce25f89330979 0x102a4d4c0c701cd))) (q (q (w 0x1e6414749ab81ae 0x17ac0f985f4935b 0x26c62038294935f 0x17fa4d9c2690535) (w 0x1b3a4dac2bb0582 0x98c41049b78daa 0x210c39f482184c2 0x15ac37f4843833e)) (q (w 0xcb43ae46ff87c2 0x1c1e2d187069373 0x1fa23eec34d0fb9 0x1f721aac35501b2) (w 0x2ec47647e9833e 0x26f62f185f89377 0x22ae20b88ab01d1 0x26b24dfc0ad0b49))))) (q (q (q (q (w 0x67c17488431362 0x270602483609363 0x25ca4e1c17304f1 0x11924b9c6cf0a7a) (w 0x27161fd83ff0196 0x1f9a4e3c0cb01d5 0x11c1b047e7864e 0x11c428b8582808f)) (q (w 0x272e2d688729393 0x27360b782370395 0x273e0ba8335096d 0xf141b8838b0941) (w 0xcac42e84a093a3 0x6742d3432b878a 0x6cc14b485d8bf2 0xaae15580f893a7))) (q (q (w 0x27560d385f50bd5 0x275e17582e50bf9 0x16c23a2c7451329 0x5b44eb49d9865e) (w 0x8e402a83170396 0x27761d5837893b7 0x39a4efc1ed04f1 0x32449d41918322)) (q (w 0x278e11c874a93c3 0xdba4f2c53709a5 0x1844d449e780aa 0xc5c0e0875a93d3) (w 0x27b60d2835493d7 0x134e10b821f09a5 0xc5c3ad81c104f1 0x1c2e341c184be)))) (q (q (q (w 0xcb44cc49ef839a 0x9743b6499982e6 0xfa413887b68edb 0x64e283819293e3) (w 0x1be24e3c15f138d 0x106a37cc757065a 0x50c47a49f38aae 0x236c2a0876891eb)) (q (w 0x27de05a85a693eb 0x275a4fcc16b0e15 0x26424fdc31d058a 0xf5c36984090076) (w 0x440ba81ca93fb 0xc6c087831693ff 0x11411481bc821f 0x280621885428453))) (q (q (w 0x280e30f863108a1 0x1b32502c37708a1 0x26543af4a078b22 0x17e44eb84751413) (w 0x193c50485f89417 0x282629b85848c9f 0x1dea506c33307e5 0x1b2434e86a90ad2)) (q (w 0x72c10881a88ef7 0xf40e34a0f838e 0x7240ee81a89423 0x5f6507898302fa) (w 0x12820eec80b0d39 0x15dc2a14a13870a 0x17ac2f2817c942b 0xde250bc5a30b5a)))))) (q (q (q (q (q (w 0xea42398a198652 0x71a50dc3d7081a 0x28760cf89a31306 0x287e0e389830391) (w 0x9fa4fdc9fb0635 0xb22510c1730586 0x288e0f7860d8c1a 0x9fc512c1f90a19)) (q (w 0xb040bb827e944f 0x162421889dc9453 0x27762d689d70b0e 0x28ae06482d71025) (w 0x5f2516c3d7133d 0x17dc31185df0bda 0x150c1458a1e945f 0x177c2f9817c9463))) (q (q (w 0x28ba254c4a90c4e 0x26c25485430862 0x10c4518409b942e 0x16b41bc86270bca) (w 0xd3404d80d70b62 0xe2c1eb834706ce 0x16bc06d409b8076 0x1b4c197809a8953)) (q (w 0x1d3a04dc3d70812 0xfda517c32f068e 0x28b41eb83f50136 0x27762d889dc8137) (w 0xd4e1a9819b0b91 0x28aa516c2a90a85 0x28c63408a2b82be 0xa62519c1b909c1)))) (q (q (q (w 0x15c62a2857110d6 0xbce17982f703d1 0x2c4223844f0e9d 0x219a3a7c34705ef) (w 0x2c42d248678022 0x4400a81ca90d7 0x8dc3c08994946b 0x86c17b89fd146a)) (q (w 0xba42c489ad0756 0x102401d80951362 0x1e0642b86d307ae 0x25451a84a910e5) (w 0x1e04254c5a50076 0x26c04a86a910ae 0x1b4c1eb84090076 0x1dc02c804a932b))) (q (q (w 0x1b341348730946f 0x164435f4a398d3a 0x265451ec6cd1477 0x28fe2f58a0e932b) (w 0xa1c51587d10649 0x8c4425868102b6 0x110405389fd146a 0x9d44ca830d0136)) (q (w 0x254204803b0e9e 0x9d404d83d70da6 0x102401d85a48e9f 0x10241b383f2932b) (w 0x15cc5174a4187ae 0xa2c31383290a86 0xcb44c181c7033e 0x16b42f285b107e6))))) (q (q (q (q (w 0x1b4c1eb84090076 0x14742c549839482 0x28ba521c3770ae6 0xec3a783f3012a) (w 0x26c36983d70812 0xa34521832904ea 0x260c0e489a3032e 0x26542d886571482)) (q (w 0xfcc00b84090076 0x26c36980950e9e 0x26523a7c3d704ea 0x24ea4c1c6d307ae) (w 0xa34521499582aa 0xd3450f8a2f032e 0x16c432b832d0652 0x102401d85ad0bca))) (q (q (w 0x134520c6d307ae 0xb0413f4a4581ce 0xc3c3cc4a4782da 0x6413e827f0396) (w 0x2d44df4a498026 0xe2c52489dc937f 0x23924eec3f7148e 0x16b42fc88730582)) (q (w 0xec2544a498b4e 0x2912254c857012a 0x1e041f98157002e 0x1a2c05380950952) (w 0x10243a7809b0d1a 0x9fa254c6d307ae 0xde23c0c16d03de 0x161c1d58a458ae6)))) (q (q (q (w 0xc3c2ff8a4b8b12 0xeac5014a4d8466 0x293e2c385890ae6 0xd9c1a681a90391) (w 0x293c17585f90bda 0x293642b88db149a 0x28bc0f082ed1485 0x5b432b834d0dba)) (q (w 0x35c38585b102e6 0x1b4c204803b04be 0xf5c1fa83f70716 0x28bc4c6895e9487) (w 0x2b41eb832d0652 0x12e442681ca949f 0x10c42a1898d02e6 0xfcc1b8838708a2))) (q (q (w 0x1c94073804d149e 0x2cc05383d70cea 0x10c649c864b0c6a 0x215c3b381971491) (w 0x102401d825f0862 0x2b405a86d307ae 0xcb450b44318952 0xeac28e44a9802e)) (q (w 0xa3c2c5819f0e4b 0x78417682650aea 0x10241b38a408b17 0x289c25a484d87ae) (w 0x5c45214a1782e6 0x5b436e4a278e16 0x3a236ec17304be 0x290e0268a418856))))))) (q (q (q (q (q (q (w 0x1aa23a7c74f0d1d 0x1b4c204803b149a 0xf5c1fa83f70716 0x5b44c1826304f6) (w 0x27743544a4982e2 0xec524827d04c6 0xf5c1fa86d30812 0x6541b381c89493)) (q (w 0xbe419282970462 0xae4186869d02b6 0xfdc204826304f6 0xb22526ca4907ae) (w 0x18245078353088e 0x1e042fc85ab0bda 0x71c0e582610422 0x5c4009827d04fe))) (q (q (w 0xe2c36984090076 0xd4e1eb83f507ee 0xc341a98a4d1305 0x102401d89bf1492) (w 0x289a3c0c6d307ae 0x10c63a787810862 0x19c00780770095 0x1104093812b01fa)) (q (w 0xd9c02a83f30cde 0x72c0e2804d032a 0x5a418682c903de 0xae435f86810862) (w 0x182c2c586dd04f2 0x2d449c85a70cae 0x35c51380a70166 0xec3a7878104be)))) (q (q (q (w 0xf5c3698409068a 0x10c604a886a8097 0x17ec20c86d1141d 0x112406d85c30b8e) (w 0x5c00a83f31052 0xec21889fd0022 0x1b4c04a83d70812 0x112c42683f28833)) (q (w 0xf5c204803b1322 0x10c620c86d3012a 0x11242c483ab0e89 0xfcc414828d033e) (w 0x5c00a8a35038e 0x26c20c84310022 0x12c1eb84090da6 0x15d415185868833))) (q (q (w 0x275c10d85888547 0xd9c41b82c90392 0x259c31085c90c22 0xd1c15184490886) (w 0x5b44c1826304f6 0xfdc3b4840902e2 0x260a218c3d707ea 0x9f413189dd06a6)) (q (w 0x102401d83f50862 0xec4df86d307ae 0xd4e36983d70812 0xa3416481ef0389) (w 0x65c392443185d2 0x10c44d0875b0b12 0x182c2c586dd04f2 0x2d449c85a70cae))))) (q (q (q (q (w 0xd4c12f80d7144e 0x102401d84190ed2 0x12e02586d307ae 0x13e429084ab1259) (w 0x18b41a385f686a7 0x18a220cc38b08a2 0xd1c1a684318c42 0x162c3108a148b17)) (q (w 0x12c51e45f7868e 0x1b4651286508c17 0x12a61a683670951 0x1692392c3731409) (w 0x18a45004745812a 0xfdc0b9838b145e 0xf5c12f870b07ea 0x70c1b8474f869a))) (q (q (w 0x2136154863e8f03 0x21ae05a81710e15 0x1d24c1ca1907e5 0x24f41f94075843a) (w 0x17dc516827a927b 0xf5c2c58a2f04c6 0x259c49c83f71323 0xd1c1eb84430892)) (q (w 0x102401d893d13bb 0x182c02583d70da6 0x150c1548708927b 0x17dc2c586210932) (w 0x28e4145834706e2 0x71c20481950d1e 0x1b4c4fe8011002a 0x1124221804b07ae)))) (q (q (q (w 0x26c1f8860b0896 0x12e025885b127a 0xaa61eb893f07e5 0x285a025c04b0c16) (w 0xcd413185b10c96 0xfd41fb827d0892 0x1b44321458b82e6 0x24e4325844907e2)) (q (w 0x1024369803b0b16 0xf5c305875707ae 0xc5424f458b8096 0xa3404c82af059a) (w 0x17342f486110352 0x21541d186450c96 0x84401d883d1082 0x14fc29b84a703e2))) (q (q (w 0x27fc4e7883f038e 0x112c4fe8011002a 0x12c30584430892 0x1024369858b0136) (w 0xf5c025875707ae 0x26613088728097 0x103404dc34f1321 0x1dc4f3866e8353)) (q (w 0x31c521836e83e3 0x4e407e81f1001e 0x1a04183814b026a 0x10141f584070d3a) (w 0x6a4249849108ce 0x10cc2b68a3b0ed2 0xf5c1fb83f50716 0x7c6019836e8353)))))) (q (q (q (q (q (w 0x28ba0d4c1a90d99 0xc82157c329069e 0xfc1b7800f00ba 0xabc21580e9009a) (w 0x29c35f840507d6 0x24e41a78824859b 0x3f416683f312ce 0xc1c0a581350272)) (q (w 0x164435f846d08d2 0xf5c2b6869d0d02 0x6a405680b308ce 0x1c920d4c6cd0096) (w 0xb0c324846d0c66 0x9fc429850d1076 0xfd425a8433148e 0x2842166c17307ae))) (q (q (w 0xcc0e344b5806e 0x17a625688108b17 0x194442982c11075 0x11a42f483f30c86) (w 0xf5c2c886bf08da 0x162a305c04b02e6 0x12d625a840d0072 0x6a60d4860b0d99)) (q (w 0xb0c46d8099062d 0x187c4eb863108a2 0xfdc523838b0c42 0x276c1e5409987ea) (w 0x14425a836f04ee 0x17ec49c862b055e 0x2b41eb83790c42 0xc6411c81468b17)))) (q (q (q (w 0x5b413b89d7062e 0x162e194858a8c17 0x18c611982371415 0x13843058195038a) (w 0x195c255856909f2 0x169c2d686c90bae 0xd141a6859f0b62 0x11bc1b8836b00a2)) (q (w 0x162c1f98a03070e 0x2d405686c50d3a 0x11bc1eb80990166 0x6a4025847508e6) (w 0xde44298a0c8133 0x12d405a80ad0b62 0x11d404c8173059a 0x12c1eb81a908e6))) (q (q (w 0x6a62cd86be8133 0x216c23782cd8d52 0x248204cc04b0132 0xb1c13f458b804a) (w 0x35c2cf460b82da 0x114420c862d081a 0x35c04e44198716 0xeb426b86288c5b)) (q (w 0x1d3c1bc81970a86 0x16c436e89410c7a 0x43431680070b5a 0x10cc4a1886b057e) (w 0xfdc1c5825f04f6 0x1c2c0b683d707ea 0x18f606b840c8c67 0x11bc4c985a70136))))) (q (q (q (q (w 0x10cc1c586330832 0x250c43583f507ee 0x147a04dc3d704be 0x67c4d084d7043e) (w 0x10d42a1898d0c52 0x195c1eb825f06ee 0x150c156863e8833 0x97c3ad84d70c4e)) (q (w 0x9e44268542855b 0xab40cf81c30c4e 0xea41d283ad06de 0x18ce31d825f08ee) (w 0x2b42d689390832 0x11d450c441987ae 0x106649c841908e6 0x18ce49c83d70c65))) (q (q (w 0xa440cf857f108d 0x101c1b546438526 0x11441c386330c86 0x2cc20c83f3085a) (w 0x12c04d89390c6a 0xf5c12f894310d6 0xca41f944198132 0x1064236899312ce)) (q (w 0x26c05689390b4e 0x97c4a1886b0096 0x114204dc09907ae 0xf5c3ab8853085a) (w 0x24e431a80b302e6 0x264c4b38a0c8833 0x24e42d3841908da 0x26c0b9870b015a)))) (q (q (q (w 0x26412f886b1286 0x103204cc04b07ae 0x26e1d483a503e2 0x158425585211339) (w 0xea406d840c83e3 0x24e400383790b8e 0x106605680b507ae 0x11461a7805106d9)) (q (w 0x5f2319c19f09ad 0x5f620687eb06ce 0x190e11c813d13f5 0x21cc26789d70ebd) (w 0x72c0e3840d046e 0x6400980db141e 0x7fa322c5f10006 0x4e404782fd0606))) (q (q (w 0x3c02c80770116 0x55c13483d3060a 0x1b1434e86bf0cde 0x19142d880930d1e) (w 0xde450185c30c86 0x25e423a86210bf6 0x12c219809908ce 0xf5c1fa83f70716)) (q (w 0x287c01c840c83ff 0x18842f2834f00a2 0x22fa04dc0010136 0x4e40ee829d008a) (w 0x1a74354815b05f2 0x26c0ff84670d1e 0xfdc21983f50716 0x7fe1eb804b0132))))))))) (q (q (q (q (q (q (q (q (w 0x7fc14ec46f12f1 0x1ff20ffc0990096 0x1a7436682690f2e 0x17c40be46438d1e) (w 0x10320bec0950bca 0x5c1eb85a50952 0x190e05386428953 0x26c310817d0951)) (q (w 0x5f61eb80170652 0x1b2217bc0ab05ed 0x1d842b4817d1006 0x1afc0ab80e7009a) (w 0x11cc23a868f0d3a 0x26402580a70c86 0x264025829d03fe 0x7fe2bf854282fb))) (q (q (w 0x7fc254c0d7104d 0x18a44ec81ff84ce 0x4c0e3464387ae 0x19164bf85b10032) (w 0xde4322819f0c85 0x26c51e84750c42 0xfd41fb84330716 0x441b8464387ae)) (q (w 0x67c0f886c88c97 0xdc50f46d1832a 0x168c06c819d081a 0x6742d845e18bc2) (w 0xba42548a1b052a 0x16b4318810e8dbb 0x1b7406c80f10b4e 0xf5c00b85e10c9a)))) (q (q (q (w 0x43e4d882e90952 0x193451a82370be9 0x65c17b851d1302 0xa540fb8265033a) (w 0xc622f0c2e90522 0xc6208ac1150222 0x78c41785dd028e 0x193c31285430aea)) (q (w 0x8cc11b82390516 0x4400a8a35038e 0xfcc2f0811501e2 0xba425489b1021e) (w 0x28f432183d708ea 0x43e025809902fa 0xdaa0a3c3870c95 0x51c4c041e3870e))) (q (q (w 0x51e22882f71406 0xa2e4bf8867016d 0xde2318c46f10b5 0x26042d881411426) (w 0x18c4025464b802e 0x6fc0be464d837e 0x3641a7840c8c9f 0x16c431281fe8dbb)) (q (w 0x11d404d83790c46 0x1afc2ca86cd08e6 0x12c04c83d70d52 0x5c327864d037e) (w 0x2ac0a341ff8652 0xfcc21680991406 0x51e0df804b07ae 0x80c038824f11f5))))) (q (q (q (q (w 0x4ac14380ff004a 0x1a04347884b120e 0x56c0a38383089e 0x29c0df80990d52) (w 0x7fc1f984410c9a 0x7fc1b5414787ae 0x12c0a383a9074a 0x25405b4147837e)) (q (w 0x5c1bc85bf0fd6 0x287c02680e683ff 0x219c1aa859f0bbe 0x5f40ad819f12fe) (w 0x26405381470c9a 0x190c0be4147837e 0x12c0a3885b08de 0x192a0a3c1bf0132))) (q (q (w 0x56e2548295033a 0x192a1aac2e70bf9 0xfcc1c280ab0136 0x50422584a107ea) (w 0x11a4236809907ae 0x51c0df810f0096 0xabc04b85f68c4b 0x56c171840d08de)) (q (w 0xfcc312801701e2 0x11a423683d707ea 0x5f404c810f0096 0xfcc1948147037e) (w 0x1b44362409787ae 0x19122fbc6cd02b7 0x17dc14583f70136 0x25c22489670b7e)))) (q (q (q (w 0x11b423784690c4a 0xf5c0a3817d021e 0x25e0df80990096 0x25a04dc3d70eae) (w 0xbbc116410f865a 0x12d4132829502de 0x51e06c8943033a 0x77409c84c70451)) (q (w 0x55434e82f90ef6 0x29c0c8416f8d1e 0x1a8c134815707ee 0x17a40b7868b0d22) (w 0x119c04c83d7053a 0x25c25681bf0096 0x1a3c51886a882df 0x110425680990896))) (q (q (w 0x5f604b81bf0136 0x28f20c8c2f707ed 0x51c17b417d82fa 0x1a04227881107ee) (w 0x110425683d71456 0x11d404b816f0136 0x1a3c0df804b02fa 0x51e35481bf0132)) (q (w 0x11bc0b7c09912f1 0x20fa0bec1bf0096 0xb2a0eec9ff1082 0x70c17184b903f2) (w 0x77405b83710952 0x1c2408783f70516 0x18842df86110c92 0x124c24a844912ce)))))) (q (q (q (q (q (w 0x11a40be809b0896 0x26402583d708da 0x5f60df8147012e 0x39a0b7c1bf02dd) (w 0xe2406481dd92c2 0x10b450186810666 0x8a635f81570d1e 0x8a440884510321)) (q (w 0x25c256809907ae 0x12c23a809b02fa 0x28f204dc16f037e 0x54429416f82fa) (w 0x178408a8a0301e2 0x12a408783f307ee 0x11cc23a82e91362 0x51c0be809b02de))) (q (q (w 0x6fc04c804b07ae 0x97c4a1404b812e 0x22f204cc939012f 0x248a04dc1870a0e) (w 0x2442087c5070306 0x1d920a3c5070306 0x1b7c09c416f860e 0x256c18386fb11da)) (q (w 0xdd423b417d8aca 0x60c0ed422986e6 0xc240f4422d91f6 0x1f4084813884cb) (w 0x2661eb809880fb 0x29c343809b1021 0xfcc374804b064e 0x7fc0d3410987ae)))) (q (q (q (w 0x14254897f05ce 0x264c2de85ed016e 0x50400b846908da 0x7fe033802e816f) (w 0x1ba434e80990d1d 0x1a040a5817c8517 0xde4145868f13ea 0x11a42368467070a)) (q (w 0xfcc3748687014e 0x2902145c04b07ae 0x29c1f5866700c6 0xa7404c80b6853b) (w 0x12442b6840506f2 0xf5c1f9846908da 0x1a1c19481430276 0x4ec0be83d707e6))) (q (q (w 0x424343828b0942 0x1ba405384670096 0x3c205bc6cd10b6 0x1b2416f87eb0216) (w 0x130c27e826b0412 0x235c3f884c1050a 0x1a1c34e8811030e 0x9d442d830d0096)) (q (w 0xfcc00b8327014e 0x11fa084c6e907ae 0x7b418b428b89fa 0x18a214ec2790d6e) (w 0x15dc2fc85430346 0xa3414e82bb0582 0x103440884ad055a 0xf5c31b83a9075a))))) (q (q (q (q (w 0x8a42d685a70096 0x69a114c63b04be 0xa4c17382ad899a 0x135a165c4070522) (w 0x97c14e828d0a3e 0xaec16085fc8613 0x18a445183090667 0xb2c2068811095a)) (q (w 0x8a41bb84350a86 0x97c32b85ad0be2 0x1a3c0568099012e 0x5c05b804b0d3a) (w 0x216c08483f507e6 0x2034344410987ae 0x1b1a114c1090096 0x8a43aa896b101a))) (q (q (w 0x8a608486e9014e 0x2cc340816102f9 0x8a434783f5014e 0x42434386cd0d7e) (w 0x119c02583d7016e 0x52c0ab867a816f 0x52c0a986648213 0xb2e0a5893a8453)) (q (w 0x32416543098d02 0x15b424886810597 0x2dc22583eb080a 0x61c14543739476) (w 0xdce1b9868e8517 0x7a21bbc0790111 0x18b21c4c241049a 0x642d384a90556)))) (q (q (q (w 0x97c04c827d07ee 0xaae2ea83d7012e 0x1a7221ac17d0d0d 0x259c22486230556) (w 0x2dc216844b08da 0x9c4492444f86e6 0xc1c37d84350e32 0x113c21ac6870296)) (q (w 0x112c340804b08ce 0xfda227c6bf016e 0x11dc1c5863b1272 0x18ba23bc42d0c6e) (w 0x11dc39286350556 0x11de1eb8097085a 0x1a7223fc5df02f5 0x10d6233804b086a))) (q (q (w 0x5f437d80a70f59 0x10d621a868082fb 0x1aa2266c157089d 0x1a1a28fc44f0b2a) (w 0x5f434e45778096 0x133428f82c30aee 0x5f61b98467086a 0x2da156c2ad0a85)) (q (w 0x5f4227849108ee 0x12bc0bd443586e6 0x167c31f85df0a86 0x434163862d0b62) (w 0x9ec1fb8019057e 0x97c21a80b30e16 0xf5c1b9817d012e 0x2de05b842d0096))))))) (q (q (q (q (q (q (w 0x7a2086c1870f0d 0x1b320bec30305fa 0xcb44ee40b7816e 0x10d609d893a86e7) (w 0xfac37480a7093a 0x113e248856d080a 0x27741a3837312dd 0xb2c347437387ae)) (q (w 0x15b424884050d02 0xfac05b82a90896 0x102401d89be8597 0xaa41b982ca88ef) (w 0xf5c36984090076 0x1d5435e40b7816e 0x3f408342cb8d1a 0xc9c04d8782820f))) (q (q (w 0x2de05b8a3a8137 0xf5c1a382af0321 0xb044c74191888e 0x204449b86c886e7) (w 0x12be1388912888f 0x1a0a223c4470d39 0x140432f44cd8896 0x1b3228fc9130aaa)) (q (w 0x85c0d340b7816e 0x16f64bf84a90b2b 0xab204fc09f0269 0xa44149857f05de) (w 0xbdc2d88982855b 0x2dc23786be8b7f 0x2ac2df45e18b36 0x178435440ab8162)))) (q (q (q (w 0x112c4f086808b7f 0x10141f58491089e 0x16fc0aa81a90ada 0x64c0ec444f8d52) (w 0x113c347419383a6 0x16fe10d81a6889f 0x17860d385f310dd 0xa54267821b007a)) (q (w 0x11d41eb840d03ee 0x7de02580b705d2 0xcbc1fb801106d9 0x17a61978996852b) (w 0xeac267821b0bc1 0x12c1748589135a 0x1b4c1eb84090076 0x7b418e44cf816e))) (q (q (w 0x7761c381dc8bc3 0xdb22f8c1091406 0xd3e1a7840d0066 0xf5c1f885f105ee) (w 0x2dc23a847308de 0x26c3aa881085ef 0xbdc1f985770137 0x26c1fb42f787ae)) (q (w 0x26e2bb83d705ee 0x6c40e981fd02f9 0x61c086805b0e32 0x2f406686c5001e) (w 0x29c1fb832d0d3a 0x15dc04d810d87ae 0xfdc05580f08137 0x12a41eb85e9052a))))) (q (q (q (q (w 0x36422780b705d2 0x11d404d81f7080e 0x26e05b844f08e6 0x292c055c21f0a39) (w 0x17c4320837503a2 0x2c42e385cb07e6 0xec2d280db065e 0x1b4c04a8409069a)) (q (w 0x26c05b83d71312 0xaa438f896681b7 0x102401d809501b6 0xf5c4c4809b0da6) (w 0x18400740db816e 0x7de073895b01e3 0x7da0fec2cb0d2d 0x7f42d2809302ae))) (q (q (w 0x10d424f403b8076 0xcb41b1803b0922 0xfac06d83f7065e 0xf5c204856d080a) (w 0x4342bb809b0da6 0x189c4af403b8aee 0x26c267803a81b7 0x77201dc68f089e)) (q (w 0x29c05984190212 0xec1eb834f07ee 0xfcc05b847308de 0x424073409b87ae) (w 0x7a2086c0a70166 0xdba0eec17d0efa 0x464019813d0796 0xabc07d81f5081a)))) (q (q (q (w 0x98c130817b0bd2 0xf5c16188db04fe 0xfc4237803b0096 0x187c2e885fb0c56) (w 0x11cc1c583790bce 0xcb419780b708ea 0x7d62cd86a88233 0x7d20fbc14703d1)) (q (w 0xe2c2378a030232 0x26c05b847508e6 0x3f40be813483fb 0xc9c408800f028e) (w 0x184340815712b6 0x1ba405380b3021a 0x7f423784670076 0x3520fec0b70136))) (q (q (w 0x55417c8061013e 0x10ac35186f511c2 0x15b420283eb0232 0x11bc233803b04ea) (w 0xe2c501810b016e 0x2dc237847508e6 0x2cc084893a813f 0x7f404f86e9014e)) (q (w 0xec2b6840507d6 0x1a7404d80b708de 0xfda04dc04b0d0e 0xec1eb86d308ee) (w 0xd34223409f8136 0x26c1eb8409068a 0x26e0258687013e 0x150c3138987131d)))))) (q (q (q (q (q (w 0x15fc17685f5125e 0xa442f585f3042e 0x101c1a682ad0526 0x27e23a825f07ae) (w 0x16c42f481e306f1 0x27c206829501ae 0x26c1eb80970096 0x2dc23a84730076)) (q (w 0x744177851c813f 0x46632b8a031496 0x7463ad85bf0b11 0x17e404081ef13bd) (w 0x74417782ed00ea 0xe1c1c7837100ae 0x16d42f581490232 0x167c2d185b90bb6))) (q (q (w 0xfdc05a80990b4e 0x2624267825f0096 0x1bbc0c880b7069a 0x1b4c06b83d7012e) (w 0x36a025c09b0076 0xcbc19685e90b62 0x26241a6804b00eb 0xf5c04b825f016e)) (q (w 0xec36980d70dde 0xaac311404b8136 0x12c4b384490886 0xf5c04b89890322) (w 0x1b4c06b86ef016e 0x12e04f809b0076 0x2dc23984750bd1 0xfd4056809707e6)))) (q (q (q (w 0xec04d83d70096 0x20452786ee8103 0x97c02583f307ea 0xec05b83d7012e) (w 0x204425b403b8136 0xec365404b8d8a 0x33405e800e8103 0xa6c0d887610137)) (q (w 0x27e040855f04d2 0x1a3a05bc99b03b1 0x149426e409f813e 0x4660a1878c81b7) (w 0xc920a4c50703b5 0x16c2f7419182c6 0x7be2cb808083a3 0x24d204fc09f0d39))) (q (q (w 0x1844b841fd8a16 0xb4c13681fd052b 0xaa60648287050a 0x11bc2cc87010d51) (w 0xaac29b804a8557 0x1afc154816b095a 0x112c3ab404b85b6 0x27c35f804b0d02)) (q (w 0x12e04083d703de 0x9ac104859905bd 0x235c3f88285097e 0x12fa04fc1870a12) (w 0xb4c14341ef929e 0x151c29942098192 0x1afa154c5090852 0x27c05382a90b42))))) (q (q (q (q (w 0x75c11182090d02 0x61c271829503b6 0xf5c02586c50a12 0x156c480404b8102) (w 0x12fc015894e8103 0x152c142802b8982 0x5fc0f4409f8a8e 0x5fe141828704d6)) (q (w 0x12c347420985a6 0xa1612f88fe8097 0x1b841da8389016d 0x6cc489851f04de) (w 0xaa628a84de816f 0x1352155c019103d 0x27a2156c36d006a 0x65414942af8296))) (q (q (w 0xbde15c88228597 0x264a1a7c1010249 0x1b3c36443638bda 0xaa61a282a886eb) (w 0x9ec13e82c102f5 0xe3e07c809c870f 0x18321aac2e306a9 0x3f409443b583e6)) (q (w 0x10364d781a68797 0x196a20cc3c90fed 0x2cc39d44298c16 0x10d627889b88857) (w 0x1f4a223c4ed0d4d 0xba44d0444f848e 0x24cc0fd84be88eb 0x88e111853488ef)))) (q (q (q (w 0x1dda154c1950551 0xc0413244b7832a 0xc0627c88c284cb 0x1722260c17d0c2d) (w 0x1b41d044cf84c2 0x142602881c880db 0x1f1a28ec059001d 0x9a4182451f883e)) (q (w 0x1496275875c860b 0x268a299c56910ed 0x12044aa457789de 0x1f6006807c8b4b) (w 0x15c22dac1a30f21 0x142de45718aa2 0x16f6176875e8b73 0x25d205bc501016d))) (q (q (w 0x10842d245bf89d2 0x1f61bf807c8b4b 0x772083c0bb020d 0x3e20eec17d0ff2) (w 0x40409a42a7854e 0x13dc27986848be3 0x1896188878e8c1b 0x1d0c4d682a90b11)) (q (w 0x155414c42a988de 0x13b436146298a8e 0xa7c17085888c57 0x138426f85550a2a) (w 0x11bc2b48743068a 0x97c04b829c8c5b 0x13b434d409785d2 0x18ae279862a8c5f)))))))) (q (q (q (q (q (q (q (w 0x28a413f81790cb1 0x1ea401484028c6b 0xb843d7433f867e 0x21d231bc31904f6) (w 0x1ec09c463b8466 0x4e41d8808e8c7f 0x15a44ac43b180f6 0x1b8414f46418366)) (q (w 0x1b542c182e10a2a 0x15a4237862d0a72 0x18d619986348c5b 0x190e15e82c50bf9) (w 0x17f2322c573086d 0x1c6a325c2bf058e 0x19360bc89690662 0x9fa327c2630139))) (q (q (w 0xaa22f0c2c10bc2 0x103a154c46f0daa 0x103e06c8293007a 0xe0232dc2390395) (w 0x168c51f465f8672 0x5cc0b689408d0b 0xc6417288728d13 0x97c344468b863a)) (q (w 0x9e40b685f88d13 0x1a6e1ee840a8d1b 0x1ade2cf85bb0171 0x102a35ec3df1355) (w 0x102e35b874507be 0x1d6a361c051038d 0x1022363c2ef032e 0x1b4e36a85890fc2)))) (q (q (q (w 0x1b7e05f80cf001d 0x20ca374c0770115 0xbcc30b46ef81b2 0x2a405785ac8c2f) (w 0x97c4e1464b8c96 0x1c6615c89c28e03 0x64a38dc25f11a5 0x14f42044193835a)) (q (w 0x4c421e8138835b 0x13821d8c0790762 0xa3436a42cb8596 0x10263ee86db0d9e) (w 0x10f635b8a231469 0x1282270c6430e11 0x138229ec3c5089a 0x15432d44e190f6))) (q (q (w 0x196e172887e8c87 0x6a36dc2e11209 0x7a200dc08d040e 0x1af435b408d848e) (w 0x1c7e0688400840f 0x114a392c0d10ec1 0x16407342d585aa 0xb1411b831c88a7)) (q (w 0x2ae05585828e8b 0x12723a7c5390daa 0xec23aac469088a 0x44439d4247848e) (w 0x2bc32641118226 0x17ec10d88a88227 0xcda1d8c5bf100a 0x16fe1b7836b0026))))) (q (q (q (q (w 0x264a326c2e30be9 0x18f22dfc5bf0c32 0x15c2db85a307be 0xd1420382ca80af) (w 0xdbc00980568597 0x4e1a689ed06d6 0x18da02bc30713a5 0x13cc35243df814e)) (q (w 0xe541c884bc880f 0x16de279867c872b 0x1ada1f1c3e30f29 0x192c4e14637812a) (w 0x16ac300463d91c6 0x4fc24f423b8476 0x50c33246018792 0xbb42c346658282))) (q (q (w 0xaec13c46a58aea 0xb3c2f581790bea 0xa4406c8373034e 0x1d7612f875b0952) (w 0x13423afc9c1052d 0x50c3e444d189de 0x22b23b2c2b909df 0x148c403477b87d2)) (q (w 0x1d063a083f48efb 0x1afa3c1c19710b9 0x115425145978b2e 0xe940d6445588fa) (w 0x12241b041ad914a 0x13a442843a5882e 0x1fbc2004787865a 0x1e3609e89e28803)))) (q (q (q (w 0x214214fc049053d 0x45c042478f865a 0x45e163817a810b 0x24b21f1c45907c5) (w 0x1bf2294c52906b2 0x1240f846fd85f2 0x155c478404986a6 0x81e103840a8f23)) (q (w 0x31407e810505bd 0xdec1c8852a818b 0x75c4bd80f085bf 0x812078c4af0366) (w 0xe2c0f142058a0a 0x102e210872883c7 0xf842b583a50a3d 0x229445043a5883e))) (q (q (w 0xd0e4788342895f 0x97c05680b513dd 0xedc1de89508a57 0x27da1dec1390ac6) (w 0xd4426b4729815a 0xf6c1fa47a9834a 0xebc1b047ad815a 0x1ebe22e8402875f)) (q (w 0x1f62245c48b0835 0x1f1e10584c30402 0x140e2ad85030f79 0x1eba3e4c4271389) (w 0x55c03e47af884a 0x2d40bd407d8906 0xaec130827904f6 0x1f4e06882828907)))))) (q (q (q (q (q (w 0xffa3ecc05d0a39 0x12ee14388f10976 0xd8e2dc83630d79 0x20542ab84bb0add) (w 0xd0c3f644bb8fa6 0x11b43104343884e 0x1df61ac877c8fa7 0x105c21c83b30cbd)) (q (w 0x1f862b383e1112e 0x159c26d83b90821 0x118422c83808773 0x41e0a581068823) (w 0x49609282dd0255 0x1b64192826b0489 0x11ec485426b85ae 0xb76242865e85af))) (q (q (w 0x1eba0eac25703a9 0x12442cb447b8196 0xdec1bf846489b7 0x206211808088cb) (w 0x15623d7c35d12c5 0x28605084150876 0x2841fe87e107fd 0xff6255856707c2)) (q (w 0xd7a1ffc5670ef9 0x242a1afc3530092 0xc6a21dc55d0846 0x1e400d477d8286) (w 0x168200dc24302b2 0xca43cd45a1814e 0xffe27c83fe8f37 0xdaa055c0ab0b0d)))) (q (q (q (w 0x11c41e085830756 0x1ba602c86e88b0f 0xdac1b8803706ad 0x7760a681dc8fc3) (w 0x1fae23883c10935 0x95c16882d90325 0x237a0c9c05b0012 0x15ac48647ed86ba)) (q (w 0x33e06788088fdf 0x1fc60b2825b0121 0x3da3fbc5670829 0x7cc25c47fd820a) (w 0x134e26985849007 0xc6a1a7c459069d 0x1e2a403c9d7106e 0x90e121824f05a2))) (q (q (w 0xd02127c2e911e9 0x6b2013c0270736 0x18c47941ad8746 0x9a415882828737) (w 0x1ffa051c0a30ffe 0x15a40518559056e 0x7a2051c2690956 0x28c25581b70312)) (q (w 0x1972051c5691366 0x12ac2b481b90fae 0xc14051800f04d2 0x15a41ae8a328147) (w 0x63419e84c2836f 0x28e27c80a28563 0x89215bc65f0979 0x55c22a422584de))))) (q (q (q (q (w 0xdec1be848e860b 0x196c29e85c88747 0x13740d782d288ab 0xac04f88d70cc2) (w 0xae28084ab030e 0x27e14885950525 0x10ea25ec55d0f7d 0x9cc3fe443b890a)) (q (w 0xe6e285839a84e7 0xef2279c4f30efd 0xd641dc43bd891a 0xb7e1cc82de8773) (w 0x90a1a1c0d10685 0x239c455416382c6 0x156627686c88487 0x162c09282010255))) (q (q (w 0x80636b81248257 0x61c140878903a9 0x5420c4c4ab0312 0x13b433f4151814e) (w 0xa06218854283ab 0x12ac145818703dd 0x101405b869c83df 0x16e403a8726816f)) (q (w 0x262412f85f30132 0xf4c3fd407587ae 0x1a04092807104b2 0x11040ab898b00b6) (w 0xfcc0a380a70166 0xe0c19483410e4e 0x189c46c857306f2 0xf5c1f5898900ea)))) (q (q (q (w 0x6fc25680310012 0x139c00481ef098e 0x1b3405b83eb0076 0xfac0f7868f0b22) (w 0x26004803b09ce 0x24038c4f70d0d 0x206c01d40098076 0x2aa004c0090133)) (q (w 0x2de32b837908e6 0x12fc010852f03b5 0xa2c0c381ef0056 0x2da010c1890956) (w 0x3fc0fb402b948a 0x83c0a88127004e 0x1d9c04b81a70572 0x29c0ab84ad0d52))) (q (q (w 0x2cc34083f30882 0x2b405a85a30bd6 0x1d401583290e4e 0x190434e86dd09ee) (w 0x262400484ab080a 0x1a3c26386cd07ae 0x164404c80710042 0x166c1f5803b09ce)) (q (w 0x242ac803a8013 0xae0f281e68013 0x23f203ac8450389 0x43c0f440978186) (w 0xa6413786290e46 0x85c10f84d68133 0x30e0a585f0816f 0x11b416a410f890e))))))) (q (q (q (q (q (q (w 0x2435c412588d2 0x51e21284210d66 0xdc20a8c43b0701 0x73c47c41899022) (w 0x79e193876e83cb 0x7be0808457087d 0x25120fbc14712d9 0x190c3374217819a)) (q (w 0x18340b58687042e 0x19ba0c6c68f031a 0xa1c15c84ef128a 0x33413a8687031a) (w 0x743b2866e831b 0x76343818d00ba 0x4a4099843908c5 0x4a408083808253))) (q (q (w 0x1cec15c83cd07a2 0x29c06480cb0d1e 0x25140a9808b0922 0x1a2442786b88117) (w 0xb9c17182e9026a 0x1d4c00a89eb05c2 0xae4169868f0e76 0x1a1c04980fd0246)) (q (w 0x251402e8063001e 0x4a603b807902a6 0x4ce26d80090d95 0x63636580710075) (w 0xfac20285a11329 0x1afc340859d07ae 0x8b431542178266 0x3c0ec81b50326)))) (q (q (q (w 0x24ec05d80c9052a 0x95c10b815f13d2 0xfac202859d031a 0x1b2c01d84e70266) (w 0x1a3c4fc81da831b 0x29c05d80c9052a 0x4cc35f83d70f3a 0x29c365803b09ce)) (q (w 0xb044de41938d3a 0x6418e82e7070e 0x1c9c0a1877d0962 0x1aa433782a10e16) (w 0x97c12b82590712 0x1b2c01d81330d7e 0x1e7210bc231037e 0x85c347822d8192))) (q (q (w 0x1afc1eb869d0326 0x5ba0c9c0a70266 0x3c4bd82b503f6 0xa4078855882df) (w 0x1bea078c4e702de 0xec0c980f104e2 0xd8a078c18d0d96 0x25fc3d184c90f36)) (q (w 0x5be01d83d701ae 0xfac20280730611 0x1aa409986bf01e2 0x112c2f483f28327) (w 0x36449d814b0d02 0x3c41eb83eb080a 0x1b2c0df816f08d2 0x64c09986bf08da))))) (q (q (q (q (w 0x112c1b283f282df 0x101449d814b0d02 0x3c401d83d707d6 0x4cc35f816f0f46) (w 0x26431540f18d96 0x1a742b28057060e 0x634365803b01e2 0xec038818d0b26)) (q (w 0x23dc35f40578d96 0x1b1204cc0570266 0x266343809909ea 0x1a1c04c84f10d91) (w 0x3c627886868133 0x2cc340814b0255 0xd041cb83f7014e 0x231c1808327005a))) (q (q (w 0xc341eb83eb0a5a 0x4cc35f80571196 0x1b2436280a30d1e 0x1a1c27a869d01e2) (w 0x3c62cc86a88147 0x1a1a051c0570146 0x2244465412b89ea 0x4cc35f82e908de)) (q (w 0x1d24364416f80ae 0x3c409986bf02de 0x1a1c02b812b0d8a 0x26605180990d9a) (w 0x1d641a389670ead 0x3641eb81750b62 0x1be2051c94701ae 0x14542de412b92ce)))) (q (q (q (w 0x6540cb84df0bfe 0x16c402981c7139a 0x3641a283470256 0x1d64051894701ae) (w 0x1664354816f0d8a 0x4cc35f858f0d9a 0x15c27f80990d0e 0x110440940538d92)) (q (w 0x35e053822c8147 0x26402987e90d0d 0x26646a868080a7 0x4ae09986bf0192) (w 0x1b340b7c58f00ad 0x4cc35f805308de 0x5d62cc805680a7 0x4ac3b0418d8d52))) (q (q (w 0x1a74347818d0abe 0x64e02b82db00a6 0x94c03580410111 0x205c0be81bd008a) (w 0x155425586290536 0x1c8416f41fb8abe 0x2004083809110ca 0xe8c1c88477097e)) (q (w 0x9c1a08399072e 0x23142af81fb040a 0x9c425b829a83f7 0x39c0268059001e) (w 0x2cc340815d118a 0x1d341fb866f014e 0x8162af86c51022 0x63409987b30d7d)))))) (q (q (q (q (q (w 0x10140ae81fa842f 0x81410b827507d6 0x1a1c029869d0326 0x6342be83d700ae) (w 0x26409986bf08de 0x14e0c681330d7e 0x63636484350d89 0x14e02b805305b5)) (q (w 0x14c27f85050319 0x14e34380570326 0x4cc35f80bb0131 0xa4073409981ce) (w 0x142c031825903b6 0x1a72014c05700a6 0xa400781b10ece 0x18c1cd81950132))) (q (q (w 0xb6c2cc86a900a6 0xc8424f402980ae 0x11bc01481330d7e 0x15c09986bf05b6) (w 0x112c0a586808053 0x5bc366846f093a 0xa609986bf0052 0x15c014814101e1)) (q (w 0x3a04cc1330d7e 0x14c4dd81b5055e 0x4cc35f81430cde 0xdd404c86810052) (w 0x4cc35f83d708de 0x1b1427486c88133 0xe6c04c82da82df 0x15c02981430cde)))) (q (q (q (w 0x3c401481330d7e 0x18c3d9402980ae 0x1b3423781750d52 0x1afc02b80530b1e) (w 0x4ac36640998266 0x15c014868f0b1e 0x5ba095c1750d52 0x5be0fe8249030e)) (q (w 0x5bc10480730d01 0x1b3423780990256 0x12c0ba86a90b1e 0x15c02980290d1e) (w 0xd0a014c1330d7e 0x1ef448a8549030a 0x136c005850b0cc2 0x5fa025c0290d66))) (q (q (w 0x1b24124886910be 0x11b436683b10af6 0x113424f846708de 0x1afc19084a1088a) (w 0x1b2c33086c503ee 0x23b4337813d0096 0x312029c6810d52 0xa5413687110f2e)) (q (w 0x14e01486b300a6 0x1e5c159802b03d1 0xf9413685b30e22 0x15e0a388e88057) (w 0x12c36580530016 0x2162005c0290d66 0xc8409f849f08de 0xe8c09c404b8cde))))) (q (q (q (q (w 0x164c00d82f500f2 0x6e3c98405077e 0x126c19384410e3d 0xbd43fc405386e2) (w 0x1e4c00d805308ce 0xf9413687110f2e 0x12c02e8059001e 0x1c40aa80e7009a)) (q (w 0xa435980570d7e 0x12ea00dc00b0d02 0x1b2c21380eb0646 0x6e01486b30036) (w 0x12e33783211309 0x8e427780850941 0x3c02c866f0642 0x2c01581410d0e))) (q (q (w 0xae354804d0d02 0x127c25089d10249 0x19bc190814300a7 0x254c007408580e2) (w 0x1341f5808500b2 0x216015810b0d52 0xc8440d811f0801 0xf94271870f0b66)) (q (w 0xac042829500c6 0x192c385402b809a 0x34448b40858ea6 0x3aa04cc6bf084a) (w 0x7c4a640c581a2 0x1f4a067c0d1019e 0x128424f842d089a 0xf0c3aa85c8823f)))) (q (q (w 0x1384173811f078e 0xc7416282bd11ea 0x8e4340813b0132 0x52c068800b0d0e) (w 0x54c33781550d52 0xac3654125818a 0x1c94076855f019e 0x26406881250d3a)) (w 0x67c0c502aa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(4,123703179010133),(5,815244451756802135),(9,31435871731116694447652880),(13,869294244355014743),(14,6678478032545900142657),(16,8560329707623464476841),(19,14228693133),(20,712789),(21,4320628669262245577199838808514647),(29,66527433515093),(35,126457663250575),(36,140203236565127),(37,79171347513373),(41,257520847832596567113278390280),(43,123708011348089),(54,71334740861516989099909265),(56,11275280489),(57,436900846606229533),(58,31434100677034289236590628),(62,123708950937735),(63,8191282198221545406598),(64,136904701567145),(66,2029380564179484909574),(69,47455688615243692905340983),(70,102266461061265),(75,990910679572783251),(76,14295670880),(77,12147925126),(79,88859811125191751070040070),(80,609134811717862121814629720211),(81,564557484106133340316935290973),(85,13503588686185123004494),(91,468430990793498671),(96,118209647976595),(97,122060489080989),(98,118761551470752),(103,118761551470679),(107,815233452680585298),(109,9076843046387410395302),(114,13429698115552707969092),(120,2039872),(123,968371786755506323),(129,8080619758073603588243),(131,122060555919507),(132,10805313564),(134,612542331585208341),(135,140202430939293),(136,418865005472260125),(137,468429890140741637),(138,418870503634346005),(139,722987208338893936035987955716),(140,53332488495121),(143,14942299596702716526621),(148,47455799309220583580377143),(164,1031421083033829512),(168,136903627751628),(173,1148472884252188711),(177,8117436684477601554572),(190,12819292332),(196,1026877895350026248),(200,7121298999746992775313),(212,1581152),(214,468430991934496847),(219,8560329705974398378119),(224,2398355985748178935849),(230,10256777048639016419346),(231,999917878961578119),(232,123709555024007),(234,1035913684323213340),(238,999899734134202513),(241,57180846399558),(242,8191327264457878478980),(243,887264658506293289),(247,9224385468831423414429),(248,140203236565158),(250,1843264),(255,59243416400319521383055493),(256,4462617919213926877172548737597584),(259,28412966872730374338822148),(261,8744747577974843482260),(268,30239925592079),(273,8781713156155114905767),(274,860288146155643045),(276,10804756496),(277,609136625549358428175966994566),(279,1022438075987951764),(285,2140043014223769698320),(287,119311306784854),(289,74357424381469331744358548),(290,12953534641),(291,628941247698933842577433174152),(295,4685909879623900274705),(306,17114325164),(309,869299193835159709),(313,118210050556051),(320,302088200883787143912926838834),(322,571992890495377430),(330,11342594185),(331,12752183462),(334,2028401911310838193864330094723078),(335,9076694405056833142919),(337,69825297096763),(338,33539064520742),(339,1270064577035599899),(340,70126220505421030774784055),(341,3136216737647807332357),(342,3837386691973973835783),(343,11342684293),(344,8707894651364148945029),(347,71335183677961896652873934),(357,4990047236500343779694526687797298),(358,786496),(359,30829305680793252013326340),(360,106115557081245),(362,3431499767861163425820),(363,1108009218089877719),(365,2039934),(366,8449613206687674122437),(377,106115691372716),(379,869291495843684413),(383,140200551833772),(384,129757876101284),(386,1013430327178862800),(389,76774980764688875326275726),(400,9664471121),(405,3837377684776531107872),(409,1819489987679658030),(415,70126147164368727669645445),(423,8080633258976881049740),(425,140203236565190),(426,1819489987813892140),(429,1013428677844263047),(431,1148544913942167758),(441,454899300049502253),(443,6494042131851214160008),(444,224306412503116),(451,722987208486467894123423760388),(455,5719862362221961777610431102353427),(458,1044961022799651021),(466,1035946126090887302),(471,126457864577158),(472,38084963802053049397657676),(474,2361457992901016723484),(476,70126220951342823417462991),(478,1148536116372553888),(485,8117414157133615882380),(495,74355690085702754573393952),(497,140202431127709),(510,571997517233665424539738333316),(511,127008962699471),(515,1026926276277772352),(516,4685941425714630418487),(517,15101255878),(518,252558206272996199300352745478),(519,423386197420032007),(520,121510330744989),(521,122060287959238),(524,468427692124217361),(532,18135842856279375626797062),(533,382838957366747165),(537,52232909922324),(541,16711901399),(542,141571422831291403267050719721793901445126),(547,1035933475532513344),(551,936844940499099784),(552,468422194566078471),(553,87970863521927),(554,2576106207235092433778553963937821),(562,123160135065756),(570,4685936901221664596009),(572,4649007398023202455628),(573,123709353918621),(575,14315123785353289572356),(577,722987209224391705216009207848),(581,1148553159339819206),(596,47832917008403),(599,468430992672677956),(602,3837314625581896466439),(606,16712007895),(608,15503646892),(614,9371648620262064889941),(615,27203708975707367282163756),(616,4464607518428148318249),(617,38387896273771601955930159),(620,9187550532977523703905),(621,2040033),(624,14905261975772418277405),(625,125906229469331),(631,436884902009708561),(633,544991085953859592),(641,136904701550761),(644,468400752277372935),(654,80274080735364),(655,122060220833975),(658,463926291520200745),(660,9408884439714182652111),(661,25995041347460474903633926),(665,1044962122311065775),(670,53331481591837),(678,9408947493957323702462),(684,15436030057),(696,138000991248478),(699,4464575966839121977352),(700,1148553160883396798),(707,4686022491057880162372),(715,2039904),(719,213856219611140),(721,216055242866692),(722,15503990999),(723,218254266122244),(724,414377898519330836),(725,213858904293420),(726,222652312633348),(727,3318039),(728,224851335888900),(729,945855437886095507),(730,468430989786751023),(731,1026906485068472348),(734,69826370822199),(735,2109618216107587199033608698953798),(736,3186967),(738,3252503),(740,3320765255823988736044),(741,3350807),(742,3186971),(745,3318043),(746,3350811),(752,292763115857379348),(753,3252517),(755,3350821),(756,3320796782121629925382),(758,3252519),(759,15101264008),(760,999919526551486621),(762,216057927548972),(763,567508532321394727),(764,217707194990636),(765,216060075294796),(766,222105241501740),(767,224854020571180),(768,53332622417937),(769,3285297),(771,3350833),(773,238715522013962260),(776,3350845),(777,3187007),(779,127006546518188),(780,3252549),(782,3252551),(783,220458121805900),(784,222657145061452),(785,217709342736460),(786,4538191810746502094868),(790,70126220757660545743331415),(791,1035927977974374454),(792,53332690001984),(793,4058752127206894788649),(794,122105234316143551899140102),(795,3099179117818564100100),(796,54429382639636),(797,571992889958408224),(798,30527332525346472761466886),(799,999912929481719953),(801,468410098126192657),(802,4685896383670841393178),(805,2250741493063529701382),(806,14499433610549794291756),(807,3025504733163744821267),(808,3837377668281373466665),(809,85766269542453),(812,18135842856281024290144260),(815,1031444175731146949),(817,7084387493352907702420),(818,702640713217089569),(834,2109623154869799301617614323761156),(836,1764713253186938012756388855562244),(837,14905541204448148529184),(838,119685870012375052243550249),(844,1026920778719633462),(845,51683154124822),(850,69825297080375),(859,3099179116718851145732),(862,51682885427219),(865,468396903785332743),(867,571987392802971689),(871,56631157776466),(872,1148543802752180263),(873,609136323133165828765366542398),(874,69825297276990),(876,106115020243101),(877,860240859504279581),(879,14295408774),(880,1071984270166614182),(881,572017632325853246),(882,34088551882774),(883,9371810785588281720979),(884,936836693155217543),(885,17114521813),(886,14497095816),(887,391843407506776071),(888,1148553160883421371),(889,1008925072914382912),(890,118756383391808),(891,17114259622),(892,468429892758446116),(893,17114259634),(894,118210453495986),(895,123709488275639),(896,454896551404675113),(897,1148553160413659319),(898,104464141992078),(899,387322213545590788),(900,14905261978522136944672),(901,30240126828564),(902,136904768684215),(905,135252212596799),(906,120960709206197),(907,140200484724914),(908,851235858467405865),(909,463901001746030614),(910,118757793104008),(912,9076843046387410083975),(914,135254225903797),(916,1787975784867209222),(917,69825498669118),(918,972895729294057607),(919,12953223304),(920,140200014921894),(921,46733808001044),(922,118209782366374),(923,292763116192899092),(924,292764215905853460),(925,32989040254996),(926,88515048603696),(927,571992890495352870),(928,414377898989232148),(929,572010484829143110),(930,292758717542432797),(931,4095636601008770613294),(933,292763116058705949),(934,53332622712849),(935,13503588675189469765710),(936,463926290647785513),(937,32989040255012),(938,436899197472735261),(941,34088551882790),(942,2069055869756940962659333069717544),(943,1035941177349095607),(944,135252212621460),(945,3837377660034230853670),(947,571992890495377446),(948,436895898602479645),(949,69822679752751),(950,98417364082708),(952,1026926273861558336),(953,140204578291884),(954,135254628827351),(955,454892702174330888),(956,55531511914516),(957,74357424422002278481944713),(960,3837283092687923503141),(961,17531453724441157293981700),(962,140200014921900),(963,59380540940373),(966,292763115588919313),(967,486445941273698389),(968,972894631259168916),(969,106115557138606),(970,1148538865957093533),(972,69825297104947),(973,53332018872397),(975,436900846605959197),(976,1148555359906676919),(978,38387896237737305700835372),(979,30240126844950),(980,495453140528062471),(981,62870636653085369849487502),(982,50583239565331),(983,8523368657785120546951),(984,7674624745369370738828),(986,9224480046622218576019),(987,945853788819980435),(988,117110270566547),(989,113260906021007),(990,136905708339413),(992,8117553784115428565140),(993,14496702599),(994,999887088206897294),(995,567044850418962585529831628948),(996,75263897394257518854242500),(997,68010194893611054185111712),(998,972895731307806868),(999,136904768676053),(1000,1031430430359199909),(1001,14942299601101434576972),(1002,972895730301067411),(1004,9799082121),(1005,38387490413869084560539692),(1006,468430992404308006),(1007,9076870067985174544455),(1008,98531291680774055686422596),(1009,14496825477),(1010,990910679573217413),(1011,972894627433259077),(1013,69825498677327),(1014,1040450275608510599),(1015,118209782268051),(1016,936854835097075848),(1017,118211795779765),(1018,1040457422433992870),(1019,1040453574210543826),(1020,999903582626250897),(1025,3984965149812410785837),(1026,56631627538470),(1027,122106193677446371126640672),(1029,12953510054),(1030,17114259637),(1031,1130533264211607716),(1032,15301517381),(1036,1787980734951243780),(1037,15301812329),(1038,3136320334185749331972),(1040,31131795439656287464644612),(1041,869298093987987519),(1044,53332421550148),(1045,572010485097168925),(1046,572010485097603104),(1048,3837386691973973729321),(1050,69827176046639),(1052,91883048187080092137390096),(1053,490941842641748012),(1057,38387232159441056772317225),(1060,3837386691975785865248),(1061,106115557138460),(1063,14967038078),(1067,69825297129531),(1068,1581182),(1069,1032256),(1072,572024229395554336),(1073,468427692862652424),(1074,108312969494662),(1075,468396903785209861),(1076,1148555359436914878),(1077,382836208453361669),(1078,67707889651730002742575252),(1080,30830929201458765682499590),(1081,1819489987478298665),(1084,53332018831392),(1086,999917878961954963),(1088,116004651442244),(1089,314465183056012789434441646124),(1090,468430992873914404),(1091,8412688192243149996164),(1092,8043753310768959438996),(1093,1824027674583752780),(1094,1783495277937418316),(1095,53332622827552),(1097,1121517267924459668),(1098,14967038156),(1099,1040453574210543748),(1100,66498484090639526938181777),(1101,936844940499099788),(1102,468427692862636064),(1103,4649007398023202480204),(1105,463906499438460975),(1107,7674638254519052542088),(1111,972865490375549061),(1112,855780147206504593),(1113,122602056810576),(1114,74357424381469331744678022),(1115,9076834030941080535174),(1116,9076834030941080019078),(1117,1121522765549723795),(1120,55312193634059060834254911),(1122,87971467501701),(1123,1121526065091354820),(1124,1108004270019092678),(1125,1121527164602982497),(1126,490941842641748005),(1127,468429893161099300),(1128,869299194305134737),(1134,382841706145816605),(1136,14497095828),(1137,454892702778335252),(1138,571992890830938160),(1139,1108004270019068111),(1141,136904097587413),(1142,11342610577),(1143,571992890830938144),(1144,972894631594926228),(1146,436884902143926289),(1149,106115489988780),(1151,571992890495352854),(1153,7563957791726800871560),(1154,436884902144081949),(1156,1107986125593821247),(1157,1108007568822436055),(1159,90719708946482),(1163,15101264020),(1164,14497128581),(1165,136904768659639),(1166,9076653868803640696852),(1167,454893802491289620),(1171,10537312390),(1172,2089249138005804045390101610545156),(1173,136904567349431),(1176,38386715538020300621275180),(1180,1842018980395655174),(1184,16617114660564635238629881849370001412),(1188,1013406682913554568),(1189,972895729294246023),(1195,4649079455616703496238),(1198,292763116192956445),(1202,999917328870719671),(1203,1837521980522930254),(1204,454892702778163205),(1209,495453140528382039),(1211,54432000286740),(1212,8456159284),(1214,954862087519248519),(1215,47832447107091),(1225,1783478785128718412),(1228,454910295165706260),(1229,117661570228361),(1231,55531042127892),(1232,463904850171043881),(1234,436895898468089885),(1235,4095636594410358423596),(1236,87971467427973),(1238,572008833883758630),(1242,1842007985816510510),(1243,572013783833829438),(1248,126457663250599),(1249,454896551270432809),(1251,118761551569053),(1252,572024229798355023),(1253,19647184611749197334495236),(1254,3837377666631099293704),(1258,30829748429675369062522886),(1259,1819524072808636460),(1266,554003234286264358),(1270,468430991934283783),(1271,25994192765705135744663556),(1272,968374535735902355),(1273,1108007568553853107),(1274,436895897461628957),(1276,90713400713236),(1280,441403896880578610),(1283,1843326),(1284,69826371149886),(1294,5922721126927988574507789111590916),(1296,3726535066004918345748),(1307,108862792409223),(1310,1032288),(1315,292763115857453076),(1317,15053115172981817532478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fcc076891903c9 0xf84436843908ca 0x52c06880990922 0x33c35c8715018a) (w 0x22e094808a818b 0x52c067c02b01cd 0x107c35c80d1003a 0x109c3658099061a)) (q (w 0xabc0674125818a 0x109c365809901a2 0x52c062841f0d72 0xc82067c30d024a) (w 0x39c08f812582a6 0x1a1c00e802b09c2 0x344340800b0282 0x264186841f0d72))) (q (q (w 0x33c06284270d96 0xae2c986a88017 0x1f7c36440cf8016 0x26dc0ca85150e86) (w 0xb8414786e30daa 0x33c366826b08de 0x57c2a5825d0aaa 0x2c354801b0db2)) (q (w 0x107c35c809901a2 0x1c9434e400b818a 0x23044db401b8016 0x1564067c34d08de) (w 0x1b3400d85690d92 0x2c34e841f0d72 0x31421386cb0132 0x6c2be89788037)))) (q (q (q (w 0x17e2005c00b04ea 0x842ac401b9032 0x8600584e71036 0xa540c382310291) (w 0x227c250409989c6 0x112c0a080730a7a 0x32406b868107b2 0x31600586b30052)) (q (w 0xa1c07382b90e79 0x138c0c382950132 0x20a444e84788133 0x50c4088879093e) (w 0x23b433783210132 0x1acc0148021018a 0xae405140998016 0x1c2424e81530d02))) (q (q (w 0x188423c866f09c2 0x2044414889d0832 0x21e403886870052 0x198a051c00b0d66) (w 0xfa42d981050182 0x54c22940d184da 0x1542fb81c8823f 0x3c08f866f0472)) (q (w 0x1a1c05184ad01a2 0x15f404c8071003a 0x1ae4406869d0d52 0x7600586b30052) (w 0x19bc34080c10fb1 0x4ec0a1814101ce 0x1acc01486b9003a 0x15f406286a90016))))) (q (q (q (q (w 0x138c0c4401d8d52 0x13403182950642 0x39c00586b30042 0xc844d286808043) (w 0x1acc09d88ed0296 0x245a010c0210016 0x1ae401086bf0842 0x8600586b30052)) (q (w 0x84365850b0979 0x2c35980290d72 0x4ec09284a08043 0x1a0400586b30896) (w 0x3a04cc0210192 0x38406680bd03a2 0x26604c86bf0042 0x1afc00ec5930039))) (q (q (w 0x3bc21186cb0842 0x8405e82950132 0x2c35980290d72 0xf641ed85e88147) (w 0x35c1fc87eb018b 0x1afc22580a30d9a 0xc404c80ef0842 0x2f43408295001e)) (q (w 0x8405380c9019a 0x2c35980290d72 0xfe406283f48043 0x4e43e882868133) (w 0x4fc23386a91096 0x128424d88110286 0xfc33783210832 0x26405380e70fb2)))) (q (q (q (w 0x8403886870fd6 0x1acc018800d0d9a 0xeac1b7403f8016 0x3bc24081ce8147) (w 0x1ae401f86bf0842 0xfe00586b30052 0x1084340844b0d7d 0x1ae407380ef0192)) (q (w 0x2f600586b30052 0x3161a487f50d91 0xd5a068c2690e69 0x188c2f3861d143a) (w 0xcb419780c512ce 0xc8420c836f1022 0xa435c84430892 0x102c35f40c58cde))) (q (q (w 0x104068869d018a 0x2f402687d90086 0x1c43438275007e 0x1ae4018800d0042) (w 0x3600586b30052 0x13cc362850f0561 0x154c1c080e9009a 0xd6420a890b019a)) (q (w 0x210c3648567112e 0xa435c8413068a 0x1acc01080710d0e 0x13e4362403f8016) (w 0x1b1205ec04d09e6 0x2f427984dd0956 0xa435c85670a2a 0x154c20b40bd809a)))))) (q (q (q (q (q (w 0x3a405e834509ca 0x67c28a86c90ace 0x119c4d68589032a 0x26c01486b9007e) (w 0x1acc0108687001a 0xfe36682e90016 0x11c431d874508a9 0x22a039c0730282)) (q (w 0x30400787d900ce 0x1cac33780730d02 0xfc21086bf049e 0x3404d80290d72) (w 0x2c35980210d0e 0x3a01fc6cd05d2 0xa1c06080e7003e 0xa435c86811096))) (q (q (w 0x3404d800b0d66 0x1e4c18f87f8803f 0x12c3ec826d0506 0x3404d844b01ce) (w 0x7c233800b0d66 0x7c02b86be803f 0xfc354800d0136 0x2f41d58870803f)) (q (w 0x67c0ce879b0d92 0x26b436a8589032a 0x1a02039c0290e56 0x2c359844b04d6) (w 0x7b40e4408b8d7e 0x2c42d3819d038e 0x7a444d80650236 0x17242e881eb01f6)))) (q (q (q (w 0x1912032c6230c3e 0xae403280f307b2 0x304082868111a2 0x1f6404983e90b66) (w 0x126c1df8321078a 0xb84177808b0fd6 0x39c35f804d00e6 0x1aa400f86a500ae)) (q (w 0x1acc01486b9007e 0x26c36680710016 0x7e0108687001a 0x7c34e856b0ec1) (w 0xa435c800d0136 0x74006c00b0d66 0x3600685910d7e 0x22ca00ec5051021))) (q (q (w 0x1a040e783210896 0x3bc064809b00b2 0x108c26d86bf01d6 0xa435c800d0d96) (w 0xdc2006c00b0d66 0x19bc1908055003a 0x34010868702a6 0x12f427384db0d7e)) (q (w 0x2c35980290d72 0x112c025401d8d96 0x52c0a986bf0d02 0x2c359800d02ae) (w 0x267c1c6881c8017 0x732006c32d07f2 0xf6c1bc89310b96 0x218a00fc54107b2))))) (q (q (q (q (w 0xcec2014021868e 0x12e129808c807f 0x15e1bd837f08c5 0x1664cd87210455) (w 0x2aa032c46d111d 0x1ec2038c6210caa 0x31c457407380d6 0x23617385aa8117)) (q (w 0x11a04dc50f0a69 0xe9c4984047876e 0x1cec36a8583058e 0xfe429c83d9070a) (w 0x112c24d80b30ed2 0x1d60cb80748163 0x81a05ec44b0d65 0x107c07540c1881e))) (q (q (w 0xb440b18376818b 0x33622c87c08193 0x346132848d026d 0x53408e88b105a1) (w 0x38617d82d081af 0x1ae4079c0290d65 0x416193852481f7 0x88208dc47d03dd)) (q (w 0x86428c81a30b6a 0xeec098411d85de 0x10414b411f826a 0x130412883248083) (w 0x1854178412585f2 0xccc34541298bea 0x108c07d412b8c76 0x17c2099c70d1236)))) (q (q (q (w 0x18840954137890e 0x4f620887e48257 0x4ce34e84ff0265 0x51e074808b0a39) (w 0xfea0a4c4690d35 0x221a0b1c3e1083a 0x104401f413d827a 0x8443ae403f8702)) (q (w 0x36400a85ac82df 0x9e413d837306aa 0x97c3ad829312fe 0x5d628186b281b3) (w 0x9f40bfc0390a55 0x97c17482850ece 0x61e1f580fa830b 0xa3a040c08102ea))) (q (q (w 0x5d612f829102fe 0x97c03a86ef0c79 0x16438e417f82e6 0xa242ad84d90a46) (w 0x13fc2cb80810266 0x197c050800e80b3 0x224c19f87ed0772 0x15b411f83e102c6)) (q (w 0x28627d84ab0ab6 0x1ba20c4c1730df1 0xba416d418d82a6 0x1b120c9c0f10266) (w 0x65e2cb85231196 0xadc1f0839d0f91 0x165c24880a10cbe 0x1acc20284fb0956))))))) (q (q (q (q (q (q (w 0x19aa050c6c5032e 0x1b8c3564197849e 0x3c42c786cd05d2 0x4cc2cb88cb0a2a) (w 0x13ec2ad80a10f7a 0x13ec25e81870d8a 0x1b8c35c40a18d8a 0x3c42c786cd05d2)) (q (w 0x1b142cb88cb0a2a 0xff41a041878266 0x12fc463802d10ca 0x108c1f387ed0a5a) (w 0x12ac27d88cb030e 0x165c050837d0d8a 0x2862918150805b 0x3c1c080bb0205))) (q (q (w 0x1aca081c7ed11ce 0x5460b984f5119e 0x31c0a881e70f99 0x15542a984a50206) (w 0x13fc2ad80a109b2 0x97c078895d0d02 0x7434781730266 0x204343802d0ada)) (q (w 0x22240a840a18b2e 0x542081c553094a 0xf8409e41519412 0x40c26c851502a2) (w 0x257434084ff095a 0x64c078858f0d9a 0xb40b9813304be 0x40e2cb80810d0e)))) (q (q (q (w 0x29c06589990d65 0xdec1be8102827b 0x2574340813d0142 0x74347817304be) (w 0x3c401686870ada 0x221a050c1330102 0x8a402c808b0aa6 0x1ae4237874d0cde)) (q (w 0x1a0409e80a101f6 0x165c2c786cd12ba 0x4cc12f84ad01e2 0x15b400e868f02e6) (w 0x760408687005a 0xb624f842d05a9 0x3ea02cc72b0b91 0x7600e8423084e))) (q (q (w 0x25a040c3291261 0xb8c046408b88ba 0x25e0a688c4811b 0x18fa050c0cb0189) (w 0x10c1d740c5891a 0x11c03587ab0112 0xf0424980708113 0x1784267827a80e3)) (q (w 0x40e18c831d0426 0x63a06ac27501a9 0x9d44be413384ea 0x54613a8200827b) (w 0x25a2005c00b0d1d 0x3720c3c3350e66 0xaac13f418f8b8e 0x31c0ff4193816a))))) (q (q (q (q (w 0x6d607e800e8347 0x5d43a9808d08fd 0x87c3ad41cf816a 0x117435f41d18436) (w 0x151c2a641e58ca6 0xde01b85b083cf 0x1d4a0f7c4611131 0xf141b541f783da)) (q (w 0x2cc3a041fb8652 0x20d410889e483fb 0x15ac1f4841a83ff 0x1d6c01c86e48403) (w 0x2cc1618740840b 0x8263948098840f 0x61a108c9d71209 0x7e44014187816a))) (q (q (w 0x14dc03887e083f3 0x17ec3c784b30c36 0x191a038c4491076 0x12cc1a5850d0e52) (w 0x161c1e0853706d6 0x1422038c44900e2 0xb9c326421789ee 0x25404f86e50bd6)) (q (w 0xda002c25f000a 0x461b8836b0022 0x1a0201bc0fd01ed 0x2434a4095817a) (w 0x1c12004c6970d26 0x27e0a5811f0f76 0x1a1a05ec1530c7d 0x95c34340f783b6)))) (q (q (q (w 0x16e02d868683b7 0x22ea10cc50b0d0d 0x1a1a10fc423003a 0x5bc3ad41d783ae) (w 0xb9411b85fe82df 0x18ec4da8319063a 0x836128820c8443 0x814115c0150c6d)) (q (w 0x1dc098422d8dca 0x17242f384828263 0x8fe221844912ce 0x9260ba82050131) (w 0x1e1a128c56b1211 0x9dc1fb400d801a 0xd5425c80e50632 0x2274310883b0c92))) (q (q (w 0xdcc196882910f2 0x158c24540e584be 0x95e2a589f284a7 0x68a01fc0d3007d) (w 0x554092405d80ba 0x35e07080d681a7 0x322070c21503fd 0x5740a340c982b2)) (q (w 0x51e37387b6824b 0x1a1a0acc1710d11 0x93434341718496 0x6060c086868347) (w 0x1a1a0ffc2550d0d 0x13f434342158a0e 0x93628086868497 0x1a1a12ac2590d0d)))))) (q (q (q (q (q (w 0x18c34342418482 0x186030868680c7 0x1a1a02fc05f0d0d 0x6bc34341ab8356) (w 0x6ce0d98686835f 0x1a1a0c1c1830d0d 0x74c34341b18362 0x7660ec868683a7)) (q (w 0x6f20ddc1bf0375 0x6fc09941bd837e 0x6fe28c84d28267 0x272a0ddc2270375) (w 0x6ac168422780a2 0x96617c8297064a 0x3a11dc8350475 0x242134c0610fde))) (q (q (w 0x17e034817100be 0x7a2034c5690e05 0x1d8a120c1a30482 0x89e27a8777044e) (w 0x3742ef800302f5 0xaec16085af0b56 0x69413d827d0666 0x97c14781750522)) (q (w 0x80c01281328007 0x3a012c4c30742 0x271a020c0ef0082 0x155436940dd884a) (w 0x6cc14b829b05c2 0x540bd41338ad2 0x80e05d800e834b 0x3ac135c7e31296)))) (q (q (q (w 0x9d602d86ec84db 0x1d7a141c1b1052d 0x15ac1f088c911ce 0xa2e45a88c8850f) (w 0xa3e20980470271 0xa2a148c3b31381 0x10c464428b87c2 0x741f088b70087)) (q (w 0x6cc13442938aba 0xa6c11281d8852b 0x6ac0f44225852e 0x1e1417f826f052e) (w 0x228c0b7829c8543 0x70410283170952 0x7620b7c2e704be 0x1c2a0ecc1b3049a))) (q (q (w 0x75a00bc019002e 0x12bc4664019844a 0x75e2538787110a 0xa52112c9f903a5) (w 0x21f2155c1d900b6 0x36a148c7d50522 0x7f206dc24d035e 0x203a0d7c6810ca6)) (q (w 0x62e289818b067a 0xabe0c185110601 0x18602d8061001d 0x12bc00642b184e2) (w 0xc253832d030e 0x5d412f88a3001b 0x2b41f88010830f 0xb8410281868567))))) (q (q (q (q (w 0x20a40eb86c4856b 0xbc07b8327042a 0x3c063806f0302 0x1c5c141827100c2) (w 0x1a0418382a10346 0x1a7443c89f50d92 0x95c37d402f8016 0x1a04337884f0112)) (q (w 0x3ec15081a30afa 0x4ec0a181410d3a 0xe02017c559005e 0x7b40e7406f9206) (w 0xec3a9873b063a 0xfc40bd86388113 0x8fc44e8849065e 0x954031806e8303))) (q (q (w 0xc841708137077a 0x128408c82290006 0xaec2fc85e30302 0x39445180890582) (w 0x237407d86c90d02 0xbc005803b04be 0xef409b83808007 0x9540318903056a)) (q (w 0xec36486810cde 0x50c09d802f01f6 0x156400580030282 0xbe2178a008007) (w 0xb5417181150c69 0xdcc01785c90c42 0xc359402f84be 0x38c4f840038d52)))) (q (q (q (w 0xc35f406f80c2 0x1ec1c040038b22 0xe2c980028113 0x54c08780c50701) (w 0x38e0a08754818b 0x94a08ac1ff0321 0x4de29483590aa6 0x6dc0d982950031)) (q (w 0x6d20c0c24b0956 0x1dcc1c081350316 0x1a04434810f0296 0x1d6c46e82e1109e) (w 0x124087c57d0d3a 0x158425580db07fe 0xc0f881b3032a 0x6cc37087348317))) (q (q (w 0x11040ba87788323 0x3141f3879505c2 0x18c12a89030702 0x4ec0a1866f026e) (w 0x1afc40d868101ca 0x64434e88dd0d8a 0x1014001824d0a42 0xe07d802b0316)) (q (w 0xa072c3cf0701 0x242001c00b0b22 0x4de0a6806b02e2 0x2e4116808d0b75) (w 0xc359408d802a 0x2e60d082168007 0x1e020b8c7290cb1 0x150a0c5c27907e2)))))))) (q (q (q (q (q (q (q (w 0x2120c8c26707b6 0x10203ac25f00ea 0x13dc00140418fc6 0x149c02281bc839f) (w 0x153c2ab858d0e62 0x11c12941bd8ac6 0x52c09c8069037a 0x15f4427869d0d02)) (q (w 0x50418e406981f6 0xb8403482c30d7e 0x15f442d800b0006 0x26e1ca809a837b) (w 0xd9c24f83ad0c65 0xc441fb896706d2 0x1c1c0b883db0f5a 0x5b42fc85ff1252))) (q (q (w 0x1c6c0cf8033038a 0x21ac17382e30aee 0x143c111403384be 0x13e41c08395021e) (w 0x1b441ff804903e2 0x213c362857903ce 0x15f401986c90a42 0x6f414482e10006)) (q (w 0x1e0a019c563080a 0x247c3b18373015a 0xc019825f10d6 0x73c00581bd05c6) (w 0x164435f802b01f6 0xc6c0a080688067 0xac01980030d7e 0x5d4471815a821f)))) (q (q (q (w 0xec005825f0eb6 0x43c019c0330006 0x56e183869c821f 0x1442f4410f821e) (w 0x7c402481ba833f 0x1644019810e8093 0x1a2019c00309ee 0xc1c35f800313ea)) (q (w 0x1a6015800b0d3a 0x4d404b80310369 0x19bc340817102a6 0xb8c18785f9109e) (w 0x8e42be89a105c2 0x21ac01982370466 0x2c364800311ba 0xae015806901f6))) (q (q (w 0xffc2bc809b0701 0xc27c84ab0092 0x14842b080330462 0xae03482890056) (w 0x1c0448f830f02e9 0xcc01586c50016 0x3ec00180690076 0xc27b857d10b6)) (q (w 0xa1a001c6b30b22 0x1bac001402b883e 0xb601684a08067 0x21a40f380db0ee5) (w 0x57448140698a42 0x1ad44fa86828137 0x133435a410f8d56 0x6ee0d9880a836b))))) (q (q (q (q (w 0x1841b783450401 0x3844da41bd809a 0x17844eb83190636 0x73e17c8282838b) (w 0x1b320c8c4cb0321 0x14ec11d41d78066 0xcb418d8235070e 0x275c15d8333065e)) (q (w 0x7142f081030fc2 0x21e441683790566 0x6440d341c58942 0xa942de81cd040a) (w 0xb2449881e10aea 0x97c385873b03e6 0x76c12c869c8323 0x6440f3c6a9034f))) (q (q (w 0x183c15981c50296 0x17142f185ed0c3a 0x1014446888b06f2 0x11c443c882d0216) (w 0x5ec2d441c58942 0x9220bdc7790bc2 0x8a407341f185d2 0x1844f88666842b)) (q (w 0x29c0f8821500c6 0xf24085840502f6 0x223410480010bc6 0x714249847110f2) (w 0x7a405d827282f7 0x95409b88a7089e 0x42c114866900c6 0x10140c881a6826f)))) (q (q (q (w 0x17b42e284710216 0x646445860f111a 0x41c07e805700fd 0x29c397806300c2) (w 0xc40bd81370322 0x20b4248888d0412 0xefc238846710f2 0x7141e482290926)) (q (w 0x220a02bc1d70216 0xab203fc621100e 0x14ec29f80ab06a2 0x24e41f881ed04f2) (w 0x1fc16085e1063a 0x188432a8379093a 0x21e4416849f0782 0x1c2c1da873a80ff))) (q (q (w 0xbcc112869c820f 0x4840078115008a 0x1ac07380a70176 0x18c3f8808f00ce) (w 0x4dc0ed815f0cde 0x1fc24f83bf008b 0x75c02b849f0792 0x26c044808e80af)) (q (w 0x15e02b86b28113 0x1282044c14d0111 0x45c3a0408f812a 0x1a0405987790b52) (w 0x23c24982090002 0x21e4310888d0bca 0x15c0eb846b08e2 0x43cf86808003)))))) (q (q (q (q (q (w 0xe02000c6b300ae 0x9544818089079a 0x25c10180e680af 0x103439d408f80c6) (w 0x16240ba818703a2 0x6143b382e90072 0xe642b825f11fe 0x9c403089a9001d)) (q (w 0x26e2b582830532 0x6cc0d8808f0cd9 0x39c48781d2811f 0x1f6c04787ef00c2) (w 0x1e642c4824103d6 0x26c17082fd02fa 0x112442b80390d3a 0x4ec20284950886))) (q (q (w 0xc4007408f8286 0x29c05d80c70132 0x39c03780ea822b 0x10140f881150d3a) (w 0x75c04787eb0276 0x3f4030408f8002 0x1c2c0f982c8822f 0x48630882b30e76)) (q (w 0x4de17781d10b11 0x4047813b03cd 0x1c0c787a682f7 0xdac1a4834b059e) (w 0x41c05680b507e2 0x1a940908967026e 0x101424c849502f6 0x23c00081d70216)))) (q (q (q (w 0x2d60de80e6800f 0xd14052854b0835 0x1841b783e901fa 0x2d4348872f009a) (w 0x29609d8467092e 0x126c1df83c90089 0x1fac08a80a5008b 0x45c09a40a583ae)) (q (w 0xcb41f78280822f 0x24e400887a90652 0x184073401184be 0xb8409a80fd0243) (w 0x4ec20284670492 0x75c02287eb022a 0x23c0008007014a 0x11617c809a800f))) (q (q (w 0x170c1fc80170b45 0x97c10281cd02ea 0x4dc08340178f5a 0x1aca047c4950d4a) (w 0x1f6c33f4007800e 0x14e419481810b0a 0x19f418881f30576 0x1d041fa83f90b52)) (q (w 0x50424a846b0ef2 0x18c07380a70ad6 0x1622052c13b0cca 0x247208ac5830c4a) (w 0x5ee0f582c102fa 0x1f6c33f825503b1 0x18c0a084430892 0x61e08a88570cca))))) (q (q (q (q (w 0x1d041fa83110da9 0x29c052817b030e 0x19cc031856b01ce 0x75c09d81410cca) (w 0x1dc40c086a6814b 0x2f41b0417b8ad6 0x5ec0dd82f90cda 0xdbc027803509aa)) (q (w 0x2641ea8965068a 0x4f44bb83f507f2 0x119c09d80b5014e 0x125424b869d08e2) (w 0x1c00081d7014a 0x1b541388712806b 0x29c01183f501aa 0x15ac03180e70122))) (q (q (w 0xc82011c66904aa 0x6ac00781e900be 0x73c14b827104de 0xefc01182f90dfa) (w 0x4ec04a849b0792 0x75c05280350d3a 0x5a011c001000e 0x43c1748039092a)) (q (w 0x40198405061a 0xc9201ac023000e 0x19c415c82e103fe 0x43c09f842b002e) (w 0xcc2028683036a 0x13439740398276 0x23c05383f106e2 0xd408884990cea)))) (q (q (q (w 0x400380230072 0xf641638080806b 0x1da4215824907f2 0xca400f404f8166) (w 0x10140278680803f 0x8c01c803508e2 0x1a0201ac001000e 0x8c01c80350162)) (q (w 0x63598001000e 0x249a003c5670301 0x15ac00c80e70362 0x249c1f481468047) (w 0x8c181805b00c2 0xcc0a5869d0136 0x8e186800109ce 0x15ac2038181088d))) (q (q (w 0x83401384c4806b 0xb4447d85110306 0x159c013c4ab01b6 0x1a64317869103b6) (w 0x57c022403989ce 0x8c0008039006a 0x75400386728047 0x1562003c9f50b6e)) (q (w 0x1a7401a81db0556 0x1e0008023000e 0x86c18d84950229 0x156426389d50ed6) (w 0x61439d81f30576 0x1d9c102801702ea 0x420281d705d2 0x27a011c6a9000e))))))) (q (q (q (q (q (q (w 0x9c40d403581fe 0x15642b381db09ce 0x1a02000c0010046 0x55417b402391ba) (w 0x1aa400b842b03b6 0x101401180950d02 0x635980070002 0x1e12e82510f31)) (q (w 0x172200bc2b3148d 0xdbc21983a9043a 0x20c13b82bb0582 0x1541e4874d10f2) (w 0x8e427788f50c86 0x8844b340238286 0x259a013c471092a 0x110c28b87db002e))) (q (q (w 0x62c4f240178892 0x160c08a83110a76 0x215c24c80170b12 0x2e200bc02700fe) (w 0xe63a08099062a 0xdc41b783510bd1 0xe405380e7009a 0x4aa01cc7ad0942)) (q (w 0x11623583c5092e 0x13e1b5819f06dd 0xe202dc5e91101 0xe63f5846b008a) (w 0x188c43980b90411 0x8242e7405f8c42 0x10dc18980f50172 0x17c1ec85730e56)))) (q (q (q (w 0x1fc42b849b078a 0x5c3d687eb0072 0x19ba01cc0230452 0x272011c0010046) (w 0x14ec10b85e901be 0x1d3c3f085c90436 0x3e452381150156 0xacc32a88730c36)) (q (w 0x18842fd85d50b96 0x215c224844312ce 0x17e013807f0932 0x169c06f80f90c9d) (w 0xfb402885af0ba6 0xdbc2fe85f9065e 0x4541d5851b06d6 0x1ca43464081948e))) (q (q (w 0xd2c29d82eb0622 0xacc1b585871496 0x126402f808107e2 0x1124013807f10ae) (w 0x5ac02e405f8886 0xc401e800f038e 0xfcc19385e906ce 0xd1420d820107aa)) (q (w 0x119c2358045009e 0x5b444140458ad6 0x85c02881990396 0x188431188730412) (w 0x5b40e5405d90ae 0x20a43d2831306d2 0xf1402e85730e56 0x1fac022807f0936))))) (q (q (q (q (w 0xe4011805f0f5a 0x75c08584050002 0x5b416440238d3a 0xd2429b84d08073) (w 0x71a022c9c90a2e 0x9ea02ec0510342 0x37c131809d054e 0xcbc1f683510b62)) (q (w 0x110c02a841906de 0xf2415985cb0baa 0x64c05c817080bf 0x77c0f082a3047a) (w 0x35c3ec80c88103 0xbe437e832504e2 0x17c33786a904b6 0x101422089670296))) (q (q (w 0x114011869d0216 0x106a02fc00103ae 0x16e1a2835100b6 0x1740f680e10479) (w 0xf2430282090172 0x7ec027888b111a 0x114233846b00b6 0x2dc178404f8f5a)) (q (w 0x824395808106a2 0x176c2fd86130c06 0x5142ec85d70bba 0x126c24e83c9078a) (w 0x4022805f009e 0x1a742b581d70216 0xb44069404f8046 0x13e4354805b8a66)))) (q (q (q (w 0x17636286c90956 0x259c24982b31332 0x9ec01c827c80bf 0x7240b688388073) (w 0xdb401e8419038e 0xe41f8893900a2 0x17c055853b0aea 0x188430886070caa)) (q (w 0x1124221810b12ce 0x1ac1e5800e807b 0x185c0db82d9012e 0x1aa436484ab09f2) (w 0x1c40fc865080bf 0x1c6221832d1332 0x17342cf80df071d 0x15d401c86090b82))) (q (q (w 0xeac1a585830a76 0xdbc19783f107da 0x17c33780550832 0x127c09d80710d8a) (w 0x110c01e84710782 0x42c20280010882 0x13c011869d03ae 0x8c02e869c8073)) (q (w 0x401c8189009e 0x216a01cc0950047 0x6ba01ec68313ea 0x1b22027c0390046) (w 0xafc06985c9037e 0x14e41ec83290572 0x1da41fc874112ee 0x1a0435480b30c16)))))) (q (q (q (q (q (w 0xe4027869d0fd6 0xcc0008023007a 0x1d1c24c80a28047 0x5c2c481c300fe) (w 0xba43b38027030a 0x420281d70d8e 0x5e22484430046 0x2684102881d0501)) (q (w 0x23c2ba82ed10c2 0x110c435825f020e 0x1b0a013c6c70892 0x259c0b685b1033a) (w 0xe622484431262 0x51402887290bb5 0xe41e0889d06e2 0x2b40ba83f10832))) (q (q (w 0x216c4358071004e 0x8c0008405002e 0x1fac0f840178216 0xa92013c40503ae) (w 0x1cec0838099033a 0x15fc00883788073 0x1fac24d846b0b02 0x4620c83c90652)) (q (w 0x40407e87d90111 0x48c0438088809f 0x4d403c848505a2 0x14612d804f0e0a) (w 0x126c1c084670185 0x1441df83cd07a2 0x44354866f029e 0xe4053817505c2)))) (q (q (q (w 0x1b1c3f587ad080a 0x5c013810b10b6 0x47a008c0230002 0x4404a401781fe) (w 0x1da400f83f8804f 0x1a043f580b30c16 0xcc2028027007a 0x4600880010046)) (q (w 0x52c077401f8d66 0x15a011c21f00c2 0x108c0114027829a 0x1b2c10c87cf012a) (w 0xe624482dc8047 0x1b2201ec42304d9 0x19ba028c6cb003a 0x29c10f8419024a))) (q (q (w 0x4140b140578846 0xe40b1405d8d66 0x17435986c511d6 0x14436580230882) (w 0x17e39988e280bb 0x163c34e84750d99 0x15c02f40719256 0x1c436284eb1022)) (q (w 0x14402e83eb012a 0x8e2cb80230d96 0xf9c16b85450235 0x8e01186ca80a3) (w 0x8c02bc0f10d95 0x17605f80608047 0x1e6202fc6ed11c2 0x27ba038c25d0e26))))) (q (q (q (q (w 0x1e612f80a9015e 0x1fe0a082c311dd 0x3bc07580bb00c1 0x20e210835a8103) (w 0x16e25584f900b5 0x21e24082e1051d 0x19bc340815d0079 0x8642b7403d8d3a)) (q (w 0xa1a044c4230aba 0x1a02047c0ef025a 0x23c34e80918e72 0xe0447880a70196) (w 0xf84475829311ce 0x3c4211855d003a 0x2684364408f8876 0x74366869d05d2))) (q (q (w 0xf200ec0f10112 0x1acc14482070232 0x165c078808f003a 0x7601186cb0b1e) (w 0x6e0bb81790035 0xc9412d80350489 0x8e0af82f9052e 0x6cc14d82b10031)) (q (w 0x1b7a00cc569049a 0x1ee4090403580ee 0x91a01ec0cb0296 0x14c407b40778606) (w 0x154415087a10346 0x2262b283070532 0x3a2013c063004d 0xd4075408f822e)))) (q (q (q (w 0x109412a80631292 0x174077403582ae 0x10940ab891700bb 0x10940458124812b) (w 0x192c13e408b8196 0x20844e1409984f2 0x1b7c075409d939a 0x109c33781530f86)) (q (w 0x1ae4237874d0d96 0x15e3598057003a 0x16fa04fc2db0d95 0x15c04f40a38926) (w 0x11a423683b080af 0x1afc26d86ca813f 0x7435c802900ae 0xa610289d4803b))) (q (q (w 0x15e00e80110d69 0x1ad436080110d75 0x1ae2001c01d0006 0x1ac2052c6cd0066) (w 0x72055c01d0022 0xcc35040ad803e 0x223c31040b18d56 0x50429e882b1116)) (q (w 0x2392059c2c30422 0x1cea05ac2c103ee 0x9ea05bc753034a 0x1d9a05cc261057e) (w 0x160a014c2e90052 0x2f628c819b13ca 0x2fe34180330cf1 0x1b2435c85a50d7d))))))))) (q (q (q (q (q (q (q (w 0x97c03c87368187 0xc1203cc2e9040a 0x25435f40c9884a 0x25400c8008812b) (w 0x2600e80c3080a 0x32c093812f011d 0x194c0f284670616 0x83c0b781370572)) (q (w 0xba4362875d02ae 0x1094144857d061a 0x1afc0fa80c30d7e 0x3cc06140098012) (w 0x2635f8a070012 0x23e05380cb0121 0x79423d80cb02a1 0x814254829d0ca6))) (q (q (w 0x97c1748157006a 0x1afc15780190d3a 0xc3400480c3095a 0x3aa004ca3d059a) (w 0x24079403580ba 0x1a0a004c6c90186 0x1bdc14b86530db6 0x6434e403d807a)) (q (w 0xecc13280688033 0x15841a9835f055e 0x1f4a02ec4050d9a 0x52400d81410a7a) (w 0xa341aa82e3011a 0x9ec06c875d000a 0x97c1b9816f04f2 0x129416540058012)))) (q (q (q (w 0x194016832b03c6 0xc840a181190e9a 0xf8c12680270cde 0x158400282c30ca6) (w 0x174366881b0d8a 0x741f584c70012 0x74052801904be 0x107c1f087f6800b)) (q (w 0x9e4115827a8037 0x119c00d86b8804f 0xaec014821b0b12 0x2d439f8205004e) (w 0x131c00486e500fe 0x64174825f07d6 0x9341544029800a 0x2400282e90052))) (q (q (w 0x3da002c019098e 0x216a00cc06303fe 0x540604029800a 0x5612f827b04f2) (w 0x9340ed88230551 0x55423780150572 0xa4354800907d6 0x21200ac4c7000a)) (q (w 0x64154816b05de 0x24237825f081e 0x1804337824d098e 0x54263800908de) (w 0x5601480050d52 0x11bc00a81330d39 0x5601484c70012 0x1aa200cc41f00bd))))) (q (q (q (q (w 0x6435c4005800a 0x3ec002c015000a 0x131c00480050002 0x7b405b4005803a) (w 0x178c4da8753063a 0xf1404f899306f2 0x11b412f88a3092e 0x129c017400988d2)) (q (w 0xdac08c838b0146 0x27b423680090026 0x261a6825f1146 0x4c0d683c512ad) (w 0x1b3c4b9874d07ba 0x1b2435488a30012 0x97c1f580050ab2 0x1ae442c8a3d003a))) (q (q (w 0x20140ca803c8013 0x18423380888027 0x65413881830fba 0x1b1401e86fb0542) (w 0x1aa404a86cd0026 0x142ac86c90d3a 0x1ae442c801d0012 0x1afc21289168013)) (q (w 0x23c17489b708de 0x14364869d0d52 0x11bc20440138012 0x1afc2128034802b) (w 0x1b2434e8155002a 0x2400280130ab2 0x33c04a4013803a 0x156436480130012)))) (q (q (q (w 0x2635c801d000a 0x3ea009c4ed019d 0x740eb80098012 0x1842a58036802b) (w 0x1a040a580e90486 0x1e41f0841f011e 0x540028009080a 0x2200ac69d0d52)) (q (w 0xa600a801d0002 0x101435981750019 0xba408e8009040a 0xa4061801504be) (w 0x1aa434e8009080a 0x24202801d014a 0x1b24276801c801b 0x2006c00d000a))) (q (q (w 0x7400680090032 0x11c3e28060802b 0x102c47084810bde 0x55400480050d7e) (w 0xa621086be8033 0x3400a80090032 0xac096851e801b 0x14000841f006a)) (q (w 0x56004800d003a 0x15ac002877b00c1 0x74a00cc009001a 0x249c0d887350eda) (w 0x28435780e7021a 0x340a580810842 0x1bc004402b8012 0x68c015402d801a)))))) (q (q (q (q (q (w 0x26c040817d005a 0x2400a800d0296 0x3b409d83de8057 0x24006856b01de) (w 0x1cb445c8060805b 0x1a8c33d82c3005a 0x24006856b000a 0xb2015c02b002a)) (q (w 0x3bc37a81090586 0xa400a802b0032 0xe9200ac009002a 0x1400e800104ea) (w 0xa600a800d0012 0xae00a830d0de5 0x1cb4030829104d1 0x3400280290056))) (q (q (w 0x6407740058012 0x16002801502d2 0x107c21080010d7d 0x600e8009000a) (w 0x19cc33a84750cfd 0x65c34f40058002 0x1fc34f40098d26 0x1a7a006c6770d26)) (q (w 0x2ac008869308ea 0x28200ac01d0002 0x1d1405940198296 0x400c80050282) (w 0xdb200cc6a9002a 0x13409d849d0fce 0x3b40758467068a 0x1b7c2b3801b1192)))) (q (q (q (w 0x6600c83e10fda 0x57407587c3124d 0x640088009001a 0xcc366801d0002) (w 0xd7451b4019803a 0x16bc0e68093001e 0x25c0ca81c10666 0x97c3b386c705d2)) (q (w 0x1a4c34f8009001a 0x107c0088057002a 0x101400086bf0032 0x1c72004c01d0066) (w 0x4b414f400d8196 0x232428f82430f22 0x239c3ba83810516 0x9ea008c56b07c2))) (q (q (w 0x3400880a70ca6 0xa2c4e08043000e 0x15ac1f088e71192 0x3a003c51f08ce) (w 0x222200ac7b9007e 0x1c3d786df0eea 0x242b583e111ce 0x2e40948058800f)) (q (w 0xe0c05386750c16 0x11444a8011001a 0xa2c3538043017a 0x15ac00e80010512) (w 0x1c004851f08ce 0x1b7c4788894800f 0xf8428f80070f5e 0x52003c0ad0012))))) (q (q (q (q (w 0x1dd41f0804311ce 0x1c35f400d8ad6 0x1ad40da81fc800f 0x1ad40da87408023) (w 0x3a40068002802b 0x2400384050296 0x3647388888007 0xb0c008856b07c2)) (q (w 0xcc3608003017e 0x7420280b10eea 0xe004856b000e 0x10a2008c14b04d5) (w 0xc418c831d0426 0xb0c05380010dbe 0x2fc0a082c3002a 0x1b0400180a70022))) (q (q (w 0xcc20280070162 0x2b2001c009003a 0xe35f8003083e 0xc0b0842101d5) (w 0x1f2c07284a2800f 0x26240840b0842 0x20c028838108be 0x1c05d80c7001e)) (q (w 0x1e001842102c2 0x1a72008c78d0001 0x10142d2800500f2 0x1aca002c003000e) (w 0xb5c0048441035e 0x1084002856b0dfe 0x2940018157000e 0x13dc354801d080a)))) (q (q (q (w 0x1b12001c001003a 0x1600086c90ea2 0x1b7c24d818d0641 0x1f34220839f0726) (w 0xe435f838107f6 0x119c2408489090a 0x144d082e1051e 0xc0aa80010d92)) (q (w 0x21c4d0400787c2 0x405686c90d7e 0x1e003800302aa 0x107c21080ad0d7d) (w 0x1e34e80070013 0x1b7c2b387750019 0x107c00383e10fda 0xc0d4801d003e))) (q (q (w 0x9c40048040800f 0xc17c81550dfa 0x7400084f7000e 0x1b8c01089a68007) (w 0x39c02680030d72 0x9c11480cb0576 0xba41278681033a 0x1fc05a8767050a)) (q (w 0xfac00086c708ea 0x219c35b400784be 0x20c40ac86390132 0x228c1a6897f05c6) (w 0x1436486d11342 0x97c00186b90dde 0xedc09c40058002 0xd7c1a98049091a))))))) (q (q (q (q (q (w 0x342004c0030002 0x1bc4039804b009e 0xe0424683cd00f6 0x190c15c866f03de) (w 0x2436281730e02 0x1584047814b07c6 0x1a7435480050a42 0x2502002c00107d6)) (q (w 0x5bc17180a9015e 0x241439b874500ea 0x1a04329817f0282 0x1ae436686ef000a) (w 0x1a74354800704be 0x1a02002c0010006 0x70407582c30196 0x55c503800105d2))) (q (q (w 0x1aa400286bf084a 0x26421e40058d3a 0x1af40ac87530e16 0x97c377846f0d4a) (w 0xc3435c80010d8e 0x1442c800307d6 0x1600281a90d3a 0x98c19884b50d6d)) (q (w 0x270c328827f0a82 0x3ea003c00102e6 0x1ae2002c003000a 0x5c0f440098006) (w 0x1ec1e6807302fa 0x3340f78380801b 0x5f4098800e802b 0x4041a7806b00ce)))) (q (q (q (w 0x8bc3e3400f8f72 0x3c247865f03ba 0x1f6403b800d0822 0x1d343dc814b0cde) (w 0x32c00286cd08de 0x3e00480030d7e 0xc840a1805500a5 0x24000803b0cde)) (q (w 0xce40364017803a 0x31423083d10a1e 0xa24007801702b6 0x3e35f8681000a) (w 0x5e00081730c85 0x543ec80770019 0x57400180cb0f72 0xc0ad80c48007))) (q (q (w 0x57400382b903de 0x3c36280170cde 0x2401d80050512 0xe00e86810196) (w 0x1b141a683010d91 0x1540b5817306da 0x19bc0a8820b0c86 0x24065830d0002)) (q (w 0x11ec193845d02c2 0xe34080030116 0x216c009805b0d91 0x2400180050d52) (w 0x1a006c6bf003a 0x1aa2003c0230572 0x1c362400f8006 0x1400e80090076))))) (q (q (q (q (w 0x1e340800d001e 0xc00380dd0d51 0x1c2cd8674801b 0x1142001c00d0006) (w 0x9842d889c3066e 0x172430c80af0152 0x8cc1bc86230206 0x1d2c29e874500ca)) (q (w 0xec07182c30282 0x2435f80030002 0x363548007803a 0x1c35f86310011) (w 0x39c3da87d8801f 0x18b40dc86df0ae2 0x1b242b484f90956 0x19bc0b280050026))) (q (q (w 0x1afc001800f0c02 0x56006801d0012 0x15a406980710e31 0x4c00a86c90d8a) (w 0x1afc000800f10b6 0x1400680070012 0x154c0124007803a 0x197c22d850f07f6)) (q (w 0x3621280010702 0x3403e86df122d 0xf4c21280c90216 0x1c00180110cde) (w 0x13404e8684801b 0x9840748227096a 0x270c05380a90a82 0x1b140b981131442)))) (q (w 0xb0c3378167001a 0x400282890022 0x2400384250006 0xec359800703ea) (w 0x7427b801d0012 0xb0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h64 h75 h76 h79 h92 h100 h120 h122 h126 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1107 85),(R Z2168 u122 122),Z3545⟩,⟨(R Z377 u136 136),(R (R Z1336 u92 92) u122 122),(R u79 Z2415 79),(R (R Z3959 u62 62) u126 126)⟩,⟨(R u79 Z648 79),(R u79 Z1595 79),(R u120 Z2680 120),(R u79 Z648 79)⟩,⟨Z921,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3231,Z921⟩⟩,⟨⟨(R u65 Z65 65),(R Z1154 u151 151),(R u76 Z2256 76),Z3663⟩,⟨(R u65 Z440 65),Z1447,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4069⟩,⟨Z714,Z1646,(R u120 Z2837 120),Z714⟩,⟨Z946,Z1957,Z3318,Z946⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1215 120),Z2329,Z3773⟩,⟨Z491,Z1511,(R Z2591 u122 122),Z4140⟩,⟨Z793,(R (R Z1760 u97 97) u100 100),(R u57 Z2928 57),Z793⟩,⟨Z990,(R u36 Z2016 36),Z3422,Z990⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1242 57),Z2373,Z3871⟩,⟨(R u76 Z604 76),Z1553,Z2644,(R u76 Z604 76)⟩,⟨(R u76 Z816 76),(R (R Z1814 u97 97) u100 100),(R u121 Z3036 121),(R u76 Z816 76)⟩,⟨(R u21 Z1050 21),(R u121 Z2093 121),Z3489,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3598⟩,⟨Z400,Z1341,(R u79 Z2426 79),Z4033⟩,⟨(R Z669 u69 69),(R u79 Z1599 79),Z2688,(R Z669 u69 69)⟩,⟨Z927,(R u37 Z1908 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z927⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R u76 Z2268 76),Z3670⟩,⟨Z465,(R u21 Z1456 21),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4077 u62 62) u126 126)⟩,⟨Z721,(R u36 Z1723 36),Z2849,Z721⟩,⟨(R Z962 u17 17),(R u37 Z1969 37),Z3322,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),Z1219,Z2340,Z3816⟩,⟨(R u76 Z497 76),(R Z1524 u62 62),Z2604,(R (R Z4152 u62 62) u126 126)⟩,⟨(R (R Z800 u12 12) u15 15),(R u36 Z1771 36),(R u121 Z2937 121),(R (R Z800 u12 12) u15 15)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z2029 36),Z3428,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z285,(R u121 Z1265 121),Z2383,Z3903⟩,⟨(R u76 (R Z613 u75 75) 76),Z1560,(R u36 Z2650 36),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u76 Z822 76),(R u36 Z1831 36),(R u121 Z3040 121),(R u76 Z822 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),Z3498,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),Z2217,Z3604⟩,⟨Z405,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2435,Z4050⟩,⟨Z684,Z1609,(R u120 Z2792 120),Z684⟩,⟨(R Z932 u81 81),(R u101 Z1932 101),(R u128 (R u120 Z3298 120) 128),(R Z932 u81 81)⟩⟩,⟨⟨Z88,Z1182,(R u37 Z2284 37),Z3746⟩,⟨Z477,(R u85 Z1475 85),Z2557,Z4117⟩,⟨(R u79 (R Z771 u75 75) 79),(R u36 Z1728 36),(R u128 (R u120 Z2890 120) 128),(R u79 (R Z771 u75 75) 79)⟩,⟨Z970,(R u101 Z1986 101),Z3327,Z970⟩⟩,⟨⟨(R u36 Z151 36),(R u120 Z1223 120),(R Z2353 u62 62),Z3822⟩,⟨(R u76 Z501 76),Z1529,(R (R Z2615 u59 59) u179 179),(R u76 Z501 76)⟩,⟨(R u79 Z807 79),(R u36 Z1775 36),(R u121 Z2941 121),(R u79 Z807 79)⟩,⟨Z1031,(R u120 Z2053 120),Z3446,Z1031⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1277 121),Z2390,Z3917⟩,⟨(R (R u76 Z617 76) u92 92),(R Z1574 u15 15),(R u36 Z2657 36),(R (R u76 Z617 76) u92 92)⟩,⟨Z897,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3105,Z897⟩,⟨(R u21 Z1080 21),Z2135,Z3505,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1141 21),(R Z2221 u75 75),Z3635⟩,⟨(R u1 Z417 1),(R (R Z1390 u75 75) u92 92),Z2450,Z4057⟩,⟨(R Z692 u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2824,(R Z692 u142 142)⟩,⟨Z942,(R u101 Z1937 101),(R u128 (R u120 Z3308 120) 128),Z942⟩⟩,⟨⟨(R u1 Z102 1),Z1199,(R u101 Z2304 101),Z3756⟩,⟨(R Z481 u12 12),Z1500,(R (R Z2567 u58 58) u178 178),(R (R Z4131 u62 62) u126 126)⟩,⟨(R u79 (R Z775 u75 75) 79),Z1755,(R u57 Z2924 57),(R u79 (R Z775 u75 75) 79)⟩,⟨Z982,(R u101 Z1998 101),Z3385,Z982⟩⟩,⟨⟨(R u76 Z172 76),(R u120 Z1227 120),Z2362,Z3854⟩,⟨Z532,Z1540,Z2630,Z532⟩,⟨(R u79 Z811 79),Z1808,(R (R u121 Z2945 121) u122 122),(R u79 Z811 79)⟩,⟨(R Z1040 u92 92),(R u57 Z2070 57),Z3470,(R Z1040 u92 92)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3951⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1585 79),(R u120 Z2674 120),(R (R Z642 u5 5) u15 15)⟩,⟨Z903,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3143 121),Z903⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3521,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1108 85),(R Z2169 u122 122),Z3548⟩,⟨(R Z378 u136 136),(R (R Z1337 u92 92) u122 122),(R u79 Z2417 79),Z3960⟩,⟨Z651,(R u79 Z1596 79),Z2682,Z651⟩,⟨Z922,Z1905,(R (R (R Z3232 u59 59) u64 64) u191 191),Z922⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1156 85),(R u76 Z2259 76),Z3665⟩,⟨(R u65 Z441 65),(R u21 Z1449 21),Z2483,Z4070⟩,⟨Z718,(R u128 Z1648 128),(R u120 Z2838 120),Z718⟩,⟨Z954,(R u37 Z1959 37),Z3319,Z954⟩⟩,⟨⟨(R u65 Z118 65),Z1216,Z2330,Z3774⟩,⟨Z492,Z1512,(R Z2592 u122 122),Z4141⟩,⟨Z797,(R (R Z1761 u97 97) u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z797⟩,⟨Z992,Z2020,Z3424,Z992⟩⟩,⟨⟨(R u76 Z184 76),(R u57 Z1245 57),(R Z2376 u126 126),Z3872⟩,⟨(R u76 Z606 76),Z1554,Z2645,(R u76 Z606 76)⟩,⟨Z817,(R u36 Z1819 36),(R u121 Z3037 121),Z817⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2096 121),Z3491,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3601⟩,⟨Z401,Z1355,(R u79 Z2427 79),Z4035⟩,⟨Z671,Z1601,(R u120 Z2691 120),Z671⟩,⟨Z928,(R u37 Z1910 37),(R (R Z3237 u59 59) u191 191),Z928⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),(R Z2270 u100 100),Z3690⟩,⟨Z466,(R u21 Z1461 21),(R u121 Z2516 121),Z4078⟩,⟨Z723,(R u36 Z1724 36),(R Z2858 u117 117),Z723⟩,⟨Z967,(R u37 Z1970 37),Z3323,Z967⟩⟩,⟨⟨(R Z139 u75 75),Z1220,Z2342,Z3817⟩,⟨(R u76 Z498 76),(R Z1525 u62 62),Z2607,(R (R Z4165 u62 62) u126 126)⟩,⟨(R u79 (R u76 Z804 76) 79),(R u36 Z1772 36),(R u121 Z2938 121),(R u79 (R u76 Z804 76) 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2035 u56 56),Z3430,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z287,(R u121 Z1268 121),Z2385,Z3907⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),Z1562,Z2651,(R (R u76 (R Z614 u75 75) 76) u92 92)⟩,⟨Z883,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z3041 121),Z883⟩,⟨Z1076,Z2117,Z3500,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1131 21),(R Z2218 u75 75),Z3606⟩,⟨Z406,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2437,Z4054⟩,⟨Z687,Z1614,Z2798,Z687⟩,⟨(R Z934 u81 81),(R u101 Z1933 101),(R u128 (R u120 Z3299 120) 128),(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),Z1187,(R u37 Z2287 37),Z3747⟩,⟨Z478,(R u85 Z1481 85),(R (R Z2562 u58 58) u178 178),(R (R Z4122 u62 62) u126 126)⟩,⟨(R u79 (R Z772 u75 75) 79),Z1729,(R u128 (R u120 Z2900 120) 128),(R u79 (R Z772 u75 75) 79)⟩,⟨Z971,(R u101 Z1995 101),Z3328,Z971⟩⟩,⟨⟨(R u36 Z157 36),(R u120 Z1224 120),(R Z2354 u62 62),Z3823⟩,⟨Z503,Z1532,(R (R Z2616 u59 59) u179 179),Z503⟩,⟨(R u79 (R u76 Z808 76) 79),Z1782,(R u121 Z2942 121),(R u79 (R u76 Z808 76) 79)⟩,⟨(R Z1036 u92 92),(R u120 Z2057 120),Z3447,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1280 121),Z2394,Z3945⟩,⟨Z618,Z1580,(R u36 Z2661 36),Z618⟩,⟨Z898,(R u37 Z1873 37),(R u57 Z3117 57),Z898⟩,⟨(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3506,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1142 21),(R Z2222 u75 75),Z3644⟩,⟨(R u1 Z420 1),(R (R Z1391 u75 75) u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4058⟩,⟨(R Z696 u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2826,(R Z696 u142 142)⟩,⟨Z943,(R u101 Z1938 101),(R u128 (R u120 Z3310 120) 128),Z943⟩⟩,⟨⟨(R u1 Z103 1),(R Z1205 u56 56),(R u101 Z2316 101),Z3757⟩,⟨(R u76 Z486 76),Z1501,Z2583,Z4132⟩,⟨Z777,Z1756,(R u57 Z2925 57),Z777⟩,⟨(R Z983 u81 81),(R u101 Z1999 101),Z3412,(R Z983 u81 81)⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1228 120),Z2366,Z3866⟩,⟨(R (R Z533 u12 12) u15 15),Z1543,Z2641,(R (R Z533 u12 12) u15 15)⟩,⟨(R u79 Z813 79),Z1809,(R u121 Z3027 121),(R u79 Z813 79)⟩,⟨(R Z1041 u92 92),(R u57 Z2074 57),Z3471,(R Z1041 u92 92)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2409,Z3952⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1587 79),Z2675,(R (R Z644 u5 5) u15 15)⟩,⟨(R Z906 u17 17),(R u101 Z1889 101),(R u121 Z3144 121),(R Z906 u17 17)⟩,⟨(R u85 Z1103 85),(R Z2164 u122 122),Z3522,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1109 85),Z2170,Z3550⟩,⟨(R Z379 u136 136),(R (R Z1338 u92 92) u122 122),(R u79 Z2421 79),Z4026⟩,⟨(R u79 Z656 79),Z1597,(R u120 Z2684 120),(R u79 Z656 79)⟩,⟨Z923,(R u37 Z1906 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z923⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),(R u76 Z2262 76),Z3666⟩,⟨(R Z455 u75 75),(R u21 Z1452 21),Z2488,Z4071⟩,⟨Z719,(R Z1653 u92 92),(R u120 Z2839 120),Z719⟩,⟨Z956,(R u37 Z1960 37),Z3320,Z956⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1217 120),Z2333,Z3810⟩,⟨Z495,Z1514,(R Z2593 u122 122),(R (R Z4146 u62 62) u126 126)⟩,⟨(R (R Z798 u12 12) u15 15),Z1765,(R u121 Z2935 121),(R (R Z798 u12 12) u15 15)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z2022 36),Z3425,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z247,(R u57 Z1248 57),(R Z2379 u126 126),Z3896⟩,⟨(R u76 Z609 76),Z1557,Z2646,(R u76 Z609 76)⟩,⟨(R u76 Z820 76),(R u36 Z1821 36),(R u121 Z3038 121),(R u76 Z820 76)⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),Z3495,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1128,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3602⟩,⟨Z403,Z1358,(R u79 Z2428 79),Z4041⟩,⟨Z681,Z1606,(R (R (R Z2777 u53 53) u56 56) u62 62),Z681⟩,⟨Z929,(R u37 Z1913 37),Z3263,Z929⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1169 85),(R u37 Z2278 37),Z3742⟩,⟨Z469,(R u21 Z1462 21),Z2541,Z4114⟩,⟨(R u79 Z760 79),(R u36 Z1726 36),(R u128 (R u120 Z2887 120) 128),(R u79 Z760 79)⟩,⟨Z968,(R u37 Z1972 37),Z3325,Z968⟩⟩,⟨⟨Z141,(R u120 Z1221 120),Z2344,Z3820⟩,⟨(R u76 Z499 76),(R Z1526 u62 62),Z2610,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u79 Z805 79),(R u36 Z1773 36),(R u121 Z2939 121),(R u79 Z805 79)⟩,⟨Z1018,(R u120 Z2047 120),Z3441,Z1018⟩⟩,⟨⟨Z288,(R u121 Z1271 121),Z2387,Z3911⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1566,(R u36 Z2655 36),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨Z894,(R (R (R u36 Z1842 36) u44 44) u164 164),Z3052,Z894⟩,⟨(R u21 Z1077 21),Z2122,Z3501,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1133 21),(R Z2219 u75 75),Z3608⟩,⟨(R u1 Z408 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2439,Z4055⟩,⟨Z690,Z1620,Z2806,Z690⟩,⟨Z936,(R u101 Z1934 101),(R u128 Z3300 128),Z936⟩⟩,⟨⟨(R u1 Z91 1),Z1190,(R u37 Z2290 37),Z3749⟩,⟨Z479,(R u85 Z1487 85),(R (R Z2563 u58 58) u178 178),Z4123⟩,⟨(R u79 (R Z773 u75 75) 79),Z1732,(R u120 Z2908 120),(R u79 (R Z773 u75 75) 79)⟩,⟨Z972,(R u101 Z1996 101),Z3351,Z972⟩⟩,⟨⟨(R u36 Z160 36),Z1225,Z2356,Z3824⟩,⟨Z510,Z1537,(R (R Z2618 u59 59) u179 179),Z510⟩,⟨(R u79 (R u76 Z809 76) 79),Z1785,(R u121 Z2943 121),(R u79 (R u76 Z809 76) 79)⟩,⟨(R Z1037 u92 92),Z2064,Z3449,(R Z1037 u92 92)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1288,Z2399,Z3946⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1582 79),(R u36 Z2663 36),(R (R Z639 u5 5) u15 15)⟩,⟨Z899,(R u37 Z1875 37),(R u57 Z3118 57),Z899⟩,⟨(R u21 Z1082 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3517,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1143 21),Z2252,Z3645⟩,⟨(R Z429 u137 137),(R (R Z1392 u75 75) u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4063 u62 62) u126 126)⟩,⟨Z705,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2829 u53 53) u56 56),Z705⟩,⟨Z944,(R u101 Z1939 101),(R u128 (R Z3313 u126 126) 128),Z944⟩⟩,⟨⟨(R u1 Z104 1),(R Z1206 u56 56),(R u101 Z2317 101),Z3765⟩,⟨(R u76 Z488 76),Z1503,(R Z2588 u122 122),Z4133⟩,⟨Z791,Z1757,(R u57 Z2926 57),Z791⟩,⟨(R Z985 u81 81),(R u101 Z2000 101),Z3415,(R Z985 u81 81)⟩⟩,⟨⟨(R u76 Z178 76),Z1235,Z2368,Z3868⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1548 u126 126),Z2642,(R (R Z534 u12 12) u15 15)⟩,⟨(R u76 Z814 76),Z1811,(R u121 Z3028 121),(R u76 Z814 76)⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),Z3472,(R u21 Z1044 21)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3953⟩,⟨(R u79 Z645 79),(R u79 Z1591 79),Z2677,(R u79 Z645 79)⟩,⟨(R Z908 u17 17),(R u101 Z1891 101),Z3211,(R Z908 u17 17)⟩,⟨(R u85 Z1104 85),(R Z2166 u122 122),Z3524,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1110 85),Z2188,Z3551⟩,⟨Z380,(R (R Z1340 u92 92) u122 122),(R u79 Z2424 79),(R (R Z4032 u62 62) u126 126)⟩,⟨(R u79 Z657 79),(R u79 Z1598 79),(R u120 Z2686 120),(R u79 Z657 79)⟩,⟨Z924,(R u37 Z1907 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z924⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R u76 Z2265 76),Z3668⟩,⟨Z459,(R u21 Z1455 21),(R u57 Z2490 57),Z4072⟩,⟨Z720,Z1712,(R u120 Z2841 120),Z720⟩,⟨(R Z959 u17 17),(R u37 Z1961 37),Z3321,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1218 120),Z2336,Z3813⟩,⟨(R u76 Z496 76),Z1517,Z2594,Z4147⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z1770 36),(R u121 Z2936 121),(R (R Z799 u12 12) u15 15)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2026,Z3427,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z284,(R u57 Z1251 57),Z2382,Z3902⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1558,Z2647,(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨(R u76 Z821 76),(R u36 Z1822 36),(R u121 Z3039 121),(R u76 Z821 76)⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),Z3496,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3603⟩,⟨Z404,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2429,(R (R Z4048 u62 62) u126 126)⟩,⟨Z683,Z1608,(R u120 Z2791 120),Z683⟩,⟨(R Z930 u81 81),(R u37 Z1914 37),(R u128 (R u120 Z3295 120) 128),(R Z930 u81 81)⟩⟩,⟨⟨Z87,(R u85 Z1171 85),(R u37 Z2281 37),Z3745⟩,⟨Z476,(R Z1470 u157 157),Z2551,Z4115⟩,⟨(R u79 Z764 79),(R u36 Z1727 36),(R u120 Z2889 120),(R u79 Z764 79)⟩,⟨Z969,(R u101 Z1985 101),Z3326,Z969⟩⟩,⟨⟨(R u36 Z148 36),Z1222,Z2347,Z3821⟩,⟨(R u76 Z500 76),Z1527,Z2613,(R u76 Z500 76)⟩,⟨(R u79 Z806 79),(R u36 Z1774 36),(R u121 Z2940 121),(R u79 Z806 79)⟩,⟨Z1027,(R u120 Z2051 120),Z3445,Z1027⟩⟩,⟨⟨Z290,(R u121 Z1274 121),Z2388,(R (R Z3916 u62 62) u126 126)⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z1571,Z2656,(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,⟨Z896,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z3102 u92 92) u122 122),Z896⟩,⟨(R u21 Z1078 21),Z2126,Z3503,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1140 21),(R Z2220 u75 75),Z3613⟩,⟨(R u1 Z414 1),(R (R Z1388 u75 75) u92 92),Z2444,Z4056⟩,⟨Z691,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2823,Z691⟩,⟨Z941,(R u101 Z1936 101),(R u128 (R u120 Z3307 120) 128),Z941⟩⟩,⟨⟨(R u1 Z92 1),Z1193,(R Z2299 u173 173),Z3752⟩,⟨(R Z480 u12 12),(R u85 Z1488 85),(R (R Z2565 u58 58) u178 178),Z4130⟩,⟨(R u79 Z774 79),(R Z1737 u33 33),(R u57 Z2923 57),(R u79 Z774 79)⟩,⟨Z980,(R u101 Z1997 101),Z3352,Z980⟩⟩,⟨⟨(R Z162 u12 12),(R u120 Z1226 120),Z2359,Z3825⟩,⟨Z528,Z1538,(R (R Z2619 u59 59) u179 179),Z528⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1791 u33 33),(R u121 Z2944 121),(R u79 (R u76 Z810 76) 79)⟩,⟨(R Z1039 u92 92),(R u57 Z2067 57),Z3469,(R Z1039 u92 92)⟩⟩,⟨⟨(R u79 Z331 79),Z1305,(R Z2406 u15 15),Z3950⟩,⟨(R (R Z640 u5 5) u15 15),Z1584,(R u36 Z2667 36),(R (R Z640 u5 5) u15 15)⟩,⟨Z901,(R u37 Z1879 37),(R (R Z3129 u53 53) u62 62),Z901⟩,⟨(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3519,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1144 21),(R u76 Z2253 76),Z3661⟩,⟨(R u65 Z437 65),(R Z1393 u75 75),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4068⟩,⟨Z707,(R u128 Z1636 128),(R (R Z2830 u53 53) u56 56),Z707⟩,⟨Z945,(R u101 Z1940 101),Z3317,Z945⟩⟩,⟨⟨(R u65 Z115 65),Z1213,Z2325,Z3769⟩,⟨(R u76 Z489 76),Z1506,(R Z2589 u122 122),(R (R Z4139 u62 62) u126 126)⟩,⟨Z792,Z1758,(R u57 Z2927 57),Z792⟩,⟨Z989,Z2011,Z3420,Z989⟩⟩,⟨⟨Z179,(R u57 Z1239 57),Z2370,Z3870⟩,⟨(R (R Z537 u12 12) u15 15),(R Z1550 u126 126),Z2643,(R (R Z537 u12 12) u15 15)⟩,⟨(R u76 Z815 76),(R (R Z1813 u97 97) u100 100),(R u121 Z3029 121),(R u76 Z815 76)⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),Z3488,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2413,Z3954⟩,⟨(R u79 Z647 79),Z1592,(R u120 Z2678 120),(R u79 Z647 79)⟩,⟨Z920,(R u101 Z1895 101),Z3227,Z920⟩,⟨(R u85 Z1105 85),(R Z2167 u122 122),Z3525,(R u85 Z1105 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
