import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s1865165 : Store4 := (node (node (node (node (node (lf 57349) (lf 6376087635) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 135255904026855) (lf 4362346513) (lf 4362346513)) (node (lf 1540277) (lf 9445881521099733975230) (lf 1540277) (lf 1540277)) (node (lf 125908377247941) (lf 3318163) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 11342585993) (lf 53332690034775) (lf 11342585993) (lf 11342585993)) (node (lf 30239724216359) (lf 1941733) (lf 30239724216359) (lf 30239724216359)) (node (lf 16510279830) (lf 3187075) (lf 16510279830) (lf 16510279830)) (node (lf 5436448837) (lf 3342715) (lf 5436448837) (lf 5436448837))) (node (node (lf 46732801122323) (lf 17114587343) (lf 46732801122323) (lf 46732801122323)) (node (lf 163831125229612) (lf 67076786634802) (lf 163831125229612) (lf 163831125229612)) (node (lf 12953559221) (lf 3227941) (lf 12953559221) (lf 12953559221)) (node (lf 1712209) (lf 100066832859176) (lf 1712209) (lf 1712209))) (node (node (lf 10738647188) (lf 55531981545509) (lf 10738647188) (lf 10738647188)) (node (lf 35737416605737) (lf 8523833403) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738221944865) (lf 3293509) (lf 35738221944865) (lf 35738221944865)) (node (lf 120960574963860) (lf 123158187999296) (lf 120960574963860) (lf 120960574963860)))) (node (node (node (lf 1409359877) (lf 1810525) (lf 1409359877) (lf 1409359877)) (node (lf 1843361) (lf 66527500755045) (lf 1843361) (lf 1843361)) (node (lf 1499191) (lf 17249067233) (lf 1499191) (lf 1499191)) (node (lf 1468229558850871302) (lf 3178861) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 1216014783430647814) (lf 69825498701903) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 10847144907794660253702) (lf 1648378493358686254) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8254890043) (lf 3252619) (lf 8254890043) (lf 8254890043)) (node (lf 7315628109) (lf 1376296) (lf 7315628109) (lf 7315628109))) (node (node (lf 46732801122309) (lf 436900847076114464) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094009381) (lf 16712130775) (lf 4094009381) (lf 4094009381)) (node (lf 35738356211759) (lf 3326247) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101206673) (lf 126455112319016) (lf 15101206673) (lf 15101206673))) (node (node (lf 1786011) (lf 468429893160960036) (lf 1786011) (lf 1786011)) (node (lf 12953460881) (lf 140754267504860) (lf 12953460881) (lf 12953460881)) (node (lf 35738289045536) (lf 3227975) (lf 35738289045536) (lf 35738289045536)) (node (lf 52232641372183) (lf 117661971955796) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 4630814725) (lf 53332555767885) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 15638257893) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638307581975) (lf 2105593) (lf 34638307581975) (lf 34638307581975)) (node (lf 15637995657) (lf 3285391) (lf 15637995657) (lf 15637995657))) (node (node (lf 26940249612297) (lf 123710025195735) (lf 26940249612297) (lf 26940249612297)) (node (lf 468396903785332744) (lf 16040960233) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 4501284810151336230938) (lf 3350935) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 7449747535) (lf 1736788) (lf 7449747535) (lf 7449747535))) (node (node (lf 47832446984211) (lf 1153045214564942032) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 16577781975) (lf 7449485359) (lf 7449485359)) (node (lf 11732696719620923932718) (lf 3326251) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 14430150867) (lf 123157382692916) (lf 14430150867) (lf 14430150867))) (node (node (lf 4093911061) (lf 15839568068) (lf 4093911061) (lf 4093911061)) (node (lf 3959873587) (lf 2089087) (lf 3959873587) (lf 3959873587)) (node (lf 1153027620096835744) (lf 3162443) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 51682885550102) (lf 139653278580836) (lf 51682885550102) (lf 51682885550102)))) (node (node (node (lf 4764917767) (lf 14832853205) (lf 4764917767) (lf 4764917767)) (node (lf 55528894341157) (lf 2040041) (lf 55528894341157) (lf 55528894341157)) (node (lf 34088551759894) (lf 17248821441) (lf 34088551759894) (lf 34088551759894)) (node (lf 647245) (lf 3187075) (lf 647245) (lf 647245))) (node (node (lf 3422724115) (lf 14967070935) (lf 3422724115) (lf 3422724115)) (node (lf 15570698409) (lf 1007667) (lf 15570698409) (lf 15570698409)) (node (lf 35738221977645) (lf 3211543) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449862223) (lf 1884262) (lf 7449862223) (lf 7449862223))) (node (node (lf 1761431) (lf 1153045214430625952) (lf 1761431) (lf 1761431)) (node (lf 7449468943) (lf 16712122600) (lf 7449468943) (lf 7449468943)) (node (lf 17114325175) (lf 3244351) (lf 17114325175) (lf 17114325175)) (node (lf 50583239802948) (lf 105565330604086) (lf 50583239802948) (lf 50583239802948))) (node (node (lf 414364153214615564) (lf 495453140528414790) (lf 414364153214615564) (lf 414364153214615564)) (node (lf 32988906012708) (lf 69827176415294) (lf 32988906012708) (lf 32988906012708)) (node (lf 1459212463857246212) (lf 3342667) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1108003719927611542)))) (node (node (node (node (lf 155653) (lf 4501428942933745877018) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 130857454854342) (lf 6509830161) (lf 6509830161)) (node (lf 12617949332) (lf 9445881521099197104318) (lf 12617949332) (lf 12617949332)) (node (lf 1630279) (lf 3195235) (lf 1630279) (lf 1630279))) (node (node (lf 1187977) (lf 69825498701915) (lf 1187977) (lf 1187977)) (node (lf 30239321546759) (lf 1941709) (lf 30239321546759) (lf 30239321546759)) (node (lf 135252682399894) (lf 3195139) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241787981) (lf 1179664) (lf 6241787981) (lf 6241787981))) (node (node (lf 3556941829) (lf 1843297) (lf 3556941829) (lf 3556941829)) (node (lf 3288703013) (lf 2056439) (lf 3288703013) (lf 3288703013)) (node (lf 1564735) (lf 3309861) (lf 1564735) (lf 1564735)) (node (lf 1513262256791076940) (lf 105564391079976) (lf 1513262256791076940) (lf 1513262256791076940))) (node (node (lf 10067542152) (lf 59930162274341) (lf 10067542152) (lf 10067542152)) (node (lf 26941055115281) (lf 1702429936633724986) (lf 26941055115281) (lf 26941055115281)) (node (lf 292768064666468384) (lf 3342661) (lf 292768064666468384) (lf 292768064666468384)) (node (lf 117112082825364) (lf 125357211287616) (lf 117112082825364) (lf 117112082825364)))) (node (node (node (lf 4630585349) (lf 53332555817045) (lf 4630585349) (lf 4630585349)) (node (lf 15100813457) (lf 57731273498665) (lf 15100813457) (lf 15100813457)) (node (lf 34638307680295) (lf 17249067201) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430101703) (lf 3309933) (lf 14430101703) (lf 14430101703))) (node (node (lf 13892722831) (lf 69825364451415) (lf 13892722831) (lf 13892722831)) (node (lf 10847144912193109417990) (lf 1648386740299874350) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4228341811) (lf 3293443) (lf 4228341811) (lf 4228341811)) (node (lf 14832771277) (lf 1474612) (lf 14832771277) (lf 14832771277))) (node (node (lf 14295670933) (lf 53332622934048) (lf 14295670933) (lf 14295670933)) (node (lf 7315365933) (lf 17114783975) (lf 7315365933) (lf 7315365933)) (node (lf 69823350956087) (lf 3195179) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728595) (lf 139649252048936) (lf 1728595) (lf 1728595))) (node (node (lf 2214813717) (lf 486445941139210276) (lf 2214813717) (lf 2214813717)) (node (lf 3691421747) (lf 140754267504828) (lf 3691421747) (lf 3691421747)) (node (lf 35738154827808) (lf 3260743) (lf 35738154827808) (lf 35738154827808)) (node (lf 51682885648454) (lf 125359358771296) (lf 51682885648454) (lf 51682885648454)))) (node (node (node (lf 1543577607) (lf 6510321749) (lf 1543577607) (lf 1543577607)) (node (lf 29139809902597) (lf 1908967) (lf 29139809902597) (lf 29139809902597)) (node (lf 34088551858214) (lf 17249018049) (lf 34088551858214) (lf 34088551858214)) (node (lf 127557309087940) (lf 3309935) (lf 127557309087940) (lf 127557309087940))) (node (node (lf 2951695242168969052172) (lf 140202833862871) (lf 2951695242168969052172) (lf 2951695242168969052172)) (node (lf 468400752277372936) (lf 15906709681) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 1548349) (lf 3178761) (lf 1548349) (lf 1548349)) (node (lf 6375989319) (lf 1753174) (lf 6375989319) (lf 6375989319))) (node (node (lf 47832446984199) (lf 1153045214564941984) (lf 47832446984199) (lf 47832446984199)) (node (lf 7449468967) (lf 16577781943) (lf 7449468967) (lf 7449468967)) (node (lf 12953575607) (lf 3227955) (lf 12953575607) (lf 12953575607)) (node (lf 14698586323) (lf 125356405981236) (lf 14698586323) (lf 14698586323))) (node (node (lf 6241394709) (lf 1892455) (lf 6241394709) (lf 6241394709)) (node (lf 3691405331) (lf 69827243532351) (lf 3691405331) (lf 3691405331)) (node (lf 1613893) (lf 3195211) (lf 1613893) (lf 1613893)) (node (lf 1108007568553951430) (lf 139653412798566) (lf 1108007568553951430) (lf 1108007568553951430)))) (node (node (node (lf 4765048839) (lf 15101305045) (lf 4765048839) (lf 4765048839)) (node (lf 55528894275589) (lf 1908905) (lf 55528894275589) (lf 55528894275589)) (node (lf 12752183446) (lf 17249018049) (lf 12752183446) (lf 12752183446)) (node (lf 745549) (lf 3195259) (lf 745549) (lf 745549))) (node (node (lf 1220629) (lf 17114587355) (lf 1220629) (lf 1220629)) (node (lf 15570641032) (lf 811091) (lf 15570641032) (lf 15570641032)) (node (lf 4362575925) (lf 3293463) (lf 4362575925) (lf 4362575925)) (node (lf 14966972615) (lf 2031736) (lf 14966972615) (lf 14966972615))) (node (node (lf 14429905047) (lf 6913040483) (lf 14429905047) (lf 14429905047)) (node (lf 1450033) (lf 17181909224) (lf 1450033) (lf 1450033)) (node (lf 1581121) (lf 3350935) (lf 1581121) (lf 1581121)) (node (lf 50583239802900) (lf 123157516910646) (lf 50583239802900) (lf 50583239802900))) (node (node (lf 855771900466610318) (lf 495453140528414758) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 32988906012692) (lf 69826371108926) (lf 32988906012692) (lf 32988906012692)) (node (lf 1459221259950268420) (lf 3342673) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1108007568553853078)))) (node (node (node (node (lf 155655) (lf 14967087323) (lf 155655) (lf 155655)) (node (lf 6510092321) (lf 135255501365446) (lf 6510092321) (lf 6510092321)) (node (lf 1482900) (lf 9445881518900173848766) (lf 1482900) (lf 1482900)) (node (lf 56630687948871) (lf 3309923) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1384585) (lf 53332690001999) (lf 1384585) (lf 1384585)) (node (lf 56628540153895) (lf 15906676941) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228358203) (lf 3219847) (lf 4228358203) (lf 4228358203)) (node (lf 6241755205) (lf 92368640737296) (lf 6241755205) (lf 6241755205))) (node (node (lf 5704425477) (lf 53332690051105) (lf 5704425477) (lf 5704425477)) (node (lf 4094042157) (lf 2023635) (lf 4094042157) (lf 4094042157)) (node (lf 35738356244535) (lf 3326245) (lf 35738356244535) (lf 35738356244535)) (node (lf 1513254010252525584) (lf 123156577386536) (lf 1513254010252525584) (lf 1513254010252525584))) (node (node (lf 10738647176) (lf 486445941139456068) (lf 10738647176) (lf 10738647176)) (node (lf 35737416572945) (lf 2089211) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738289143856) (lf 3162439) (lf 35738289143856) (lf 35738289143856)) (node (lf 990909030104334484) (lf 126456722931776) (lf 990909030104334484) (lf 990909030104334484)))) (node (node (node (lf 2483200005) (lf 6510321755) (lf 2483200005) (lf 2483200005)) (node (lf 15101075617) (lf 66527500754985) (lf 15101075617) (lf 15101075617)) (node (lf 34638307680279) (lf 17249067233) (lf 34638307680279) (lf 34638307680279)) (node (lf 15503909063) (lf 3342701) (lf 15503909063) (lf 15503909063))) (node (node (lf 13825605775) (lf 69825364418639) (lf 13825605775) (lf 13825605775)) (node (lf 26940786663461) (lf 17114718439) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228341787) (lf 3318163) (lf 4228341787) (lf 4228341787)) (node (lf 14832738501) (lf 1490998) (lf 14832738501) (lf 14832738501))) (node (node (lf 14228553877) (lf 53332622835744) (lf 14228553877) (lf 14228553877)) (node (lf 3288719399) (lf 17114783959) (lf 3288719399) (lf 3288719399)) (node (lf 69823350956079) (lf 3244331) (lf 69823350956079) (lf 69823350956079)) (node (lf 5839167571) (lf 100067638165556) (lf 5839167571) (lf 5839167571))) (node (node (lf 1812111373) (lf 129757943210180) (lf 1812111373) (lf 1812111373)) (node (lf 3959857203) (lf 140754267373756) (lf 3959857203) (lf 3959857203)) (node (lf 869299194305052832) (lf 3293511) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 51682885648406) (lf 139653010145376) (lf 51682885648406) (lf 51682885648406)))) (node (node (node (lf 4764803079) (lf 6241820749) (lf 4764803079) (lf 4764803079)) (node (lf 55528894308389) (lf 15638257833) (lf 55528894308389) (lf 55528894308389)) (node (lf 34088551858198) (lf 2105569) (lf 34088551858198) (lf 34088551858198)) (node (lf 127557309087880) (lf 3342703) (lf 127557309087880) (lf 127557309087880))) (node (node (lf 7674638256168252850316) (lf 15101321431) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 468400752277356552) (lf 1007715) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 4362575931) (lf 3211535) (lf 4362575931) (lf 4362575931)) (node (lf 7449731143) (lf 1835104) (lf 7449731143) (lf 7449731143))) (node (node (lf 1252030384766599174) (lf 9445746397716005126304) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4228243471) (lf 16577650871) (lf 4228243471) (lf 4228243471)) (node (lf 140200686117047) (lf 3309875) (lf 140200686117047) (lf 140200686117047)) (node (lf 1744981) (lf 126455917625396) (lf 1744981) (lf 1744981))) (node (node (lf 6241296397) (lf 56631493189671) (lf 6241296397) (lf 6241296397)) (node (lf 11289668611578937106450) (lf 69827176546398) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 55531042086981) (lf 3244363) (lf 55531042086981) (lf 55531042086981)) (lf 999917328870719638))) (node (node (node (lf 1122313) (lf 14832804045) (lf 1122313) (lf 1122313)) (node (lf 10773348923201055662084) (lf 1941613) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 16510337207) (lf 17248821441) (lf 16510337207) (lf 16510337207)) (node (lf 181425459019852) (lf 3219847) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 3556941843) (lf 14967038159) (lf 3556941843) (lf 3556941843)) (node (lf 385069) (lf 811059) (lf 385069) (lf 385069)) (node (lf 4362575917) (lf 3178789) (lf 4362575917) (lf 4362575917)) (node (lf 16040714439) (lf 2080894) (lf 16040714439) (lf 16040714439))) (node (node (lf 87970997764232) (lf 194620404039779) (lf 87970997764232) (lf 87970997764232)) (node (lf 35737416622121) (lf 2056315) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738356260913) (lf 3178821) (lf 35738356260913) (lf 35738356260913)) (node (lf 46734747664404) (lf 125356540198966) (lf 46734747664404) (lf 46734747664404))) (node (node (lf 999887088542466190) (lf 468430992672604198) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 29140413874196) (lf 9445881521099734106334) (lf 29140413874196) (lf 29140413874196)) (node (lf 14295867589) (lf 3211615) (lf 14295867589) (lf 14295867589)) (lf 6376104027)))) (node (node (node (node (lf 141838207991812) (lf 14698569883) (lf 141838207991812) (lf 141838207991812)) (node (lf 1581217) (lf 1908841) (lf 1581217) (lf 1581217)) (node (lf 12617949332) (lf 2105599) (lf 12617949332) (lf 12617949332)) (node (lf 56630687883271) (lf 3342691) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1671309) (lf 69825498701911) (lf 1671309) (lf 1671309)) (node (lf 56627600613383) (lf 1957999) (lf 56627600613383) (lf 56627600613383)) (node (lf 4094124083) (lf 3227907) (lf 4094124083) (lf 4094124083)) (node (lf 5167947789) (lf 98965710602256) (lf 5167947789) (lf 5167947789))) (node (node (lf 5704687637) (lf 53332622934096) (lf 5704687637) (lf 5704687637)) (node (lf 7315267629) (lf 16779231442) (lf 7315267629) (lf 7315267629)) (node (lf 69823350956091) (lf 3309863) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843409) (lf 125355600674856) (lf 1843409) (lf 1843409))) (node (node (lf 1269787) (lf 486445941139456036) (lf 1269787) (lf 1269787)) (node (lf 12953460905) (lf 2056411) (lf 12953460905) (lf 12953460905)) (node (lf 35738289143840) (lf 3211591) (lf 35738289143840) (lf 35738289143840)) (node (lf 1761367) (lf 139650862661696) (lf 1761367) (lf 1761367)))) (node (node (node (lf 4630683653) (lf 6241869909) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 66527500738601) (lf 29140078370853) (lf 29140078370853)) (node (lf 30239992635415) (lf 141304358772929) (lf 30239992635415) (lf 30239992635415)) (node (lf 126458200178887) (lf 3211631) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 1187857) (lf 12913288357932669026382) (lf 1187857) (lf 1187857)) (node (lf 468400752277372964) (lf 17114718415) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 8254906427) (lf 3326211) (lf 8254906427) (lf 8254906427)) (node (lf 5436465223) (lf 1572928) (lf 5436465223) (lf 5436465223))) (node (node (lf 1237015) (lf 53332488618016) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 17114783927) (lf 4228259887) (lf 4228259887)) (node (lf 69823216672815) (lf 3309867) (lf 69823216672815) (lf 69823216672815)) (node (lf 6107603027) (lf 105565196386356) (lf 6107603027) (lf 6107603027))) (node (node (lf 6241345557) (lf 15839592677) (lf 6241345557) (lf 6241345557)) (node (lf 3557187603) (lf 140753327849660) (lf 3557187603) (lf 3557187603)) (node (lf 1153027620231151776) (lf 3342663) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 47834259308566) (lf 126459138850916) (lf 47834259308566) (lf 47834259308566)))) (node (node (node (lf 2617434119) (lf 15101305051) (lf 2617434119) (lf 2617434119)) (node (lf 55528088969221) (lf 1908965) (lf 55528088969221) (lf 55528088969221)) (node (lf 30239925518358) (lf 2105537) (lf 30239925518358) (lf 30239925518358)) (node (lf 127557309071496) (lf 3252619) (lf 127557309071496) (lf 127557309071496))) (node (node (lf 1543675923) (lf 17114603743) (lf 1543675923) (lf 1543675923)) (node (lf 11812544648) (lf 1007699) (lf 11812544648) (lf 11812544648)) (node (lf 4094124085) (lf 3244303) (lf 4094124085) (lf 4094124085)) (node (lf 5302181903) (lf 1867876) (lf 5302181903) (lf 5302181903))) (node (node (lf 1499287) (lf 1153045214564843680) (lf 1499287) (lf 1499287)) (node (lf 7449600047) (lf 17181909238) (lf 7449600047) (lf 7449600047)) (node (lf 17114341567) (lf 3211583) (lf 17114341567) (lf 17114341567)) (node (lf 51132995510293) (lf 139650057355316) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 6241624085) (lf 61029808136231) (lf 6241624085) (lf 6241624085)) (node (lf 1482805) (lf 69827176546366) (lf 1482805) (lf 1482805)) (node (lf 55531042021381) (lf 3293515) (lf 55531042021381) (lf 55531042021381)) (lf 1108007568553951382))) (node (node (node (lf 1188959098322862084) (lf 1826911) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10773348927599370608644) (lf 200118431744044) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 135252682399894) (lf 3162371) (lf 135252682399894) (lf 135252682399894)) (node (lf 14631420108) (lf 3309947) (lf 14631420108) (lf 14631420108))) (node (node (lf 5704425491) (lf 17114587351) (lf 5704425491) (lf 5704425491)) (node (lf 483373) (lf 679987) (lf 483373) (lf 483373)) (node (lf 4094074925) (lf 3195173) (lf 4094074925) (lf 4094074925)) (node (lf 14966972559) (lf 98967321215016) (lf 14966972559) (lf 14966972559))) (node (node (lf 87970997764232) (lf 59930162520101) (lf 87970997764232) (lf 87970997764232)) (node (lf 26941189333009) (lf 8523833435) (lf 26941189333009) (lf 26941189333009)) (node (lf 35738356162593) (lf 3227973) (lf 35738356162593) (lf 35738356162593)) (node (lf 120960574963908) (lf 139650191573046) (lf 120960574963908) (lf 120960574963908))) (node (node (lf 1318945) (lf 495453140528185382) (lf 1318945) (lf 1318945)) (node (lf 32988905898004) (lf 9445881521099734106302) (lf 32988905898004) (lf 32988905898004)) (node (lf 15369674949) (lf 3277151) (lf 15369674949) (lf 15369674949)) (lf 8255152219)))))
set_option maxRecDepth 65536 in
private def p1865165 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd60c2822503d5 0xbe21fbc1cd03d9 0xae408a43f9856e 0xff617282e887f7) (w 0x7da1ffc1cd03b5 0x7ea0fbc059059a 0xf4a0fac1f5058a 0x22403241fb8542)) (q (w 0xb9418582ec858b 0x100e0e681ea8803 0xdca202c2a107f9 0x71c1284407873a) (w 0x1ee0ab807a84a3 0x47a204c1410801 0x9b2205c2cf02b2 0x1ea0bfc17f0542))) (q (q (w 0x5f40ef407b810e 0x103619c805482fb 0x962207c29905b5 0x3ac07e4411838e) (w 0x105615082ee8827 0xdda196c32d0675 0x3040ce834f0702 0x105e0a082ec8677)) (q (w 0xd46060833106a1 0x7da20cc2bd04d1 0x2341e741f7847e 0xa74177441b87a2) (w 0x107e14d80ba883b 0x67a1a7c34f0181 0x9640dd8205035a 0xfe40f641ad84ae)))) (q (q (q (w 0x96602c83b2840b 0x10861d682d50241 0x3ea211c13b01f5 0x8c02f442581d6) (w 0x109e0a581128047 0xe3a214c22703d5 0x5aa203c19d080e 0xb9417e442b8276)) (q (w 0x10be1cb8326885b 0xdd2218c007069a 0x10be0ce8007085e 0x1032219c0110161) (w 0xc960038323064a 0x44a206c39706e9 0x254134443581d6 0xcbe198832e886f))) (q (q (w 0x76a198c2e7058d 0x10ee1098439808e 0xc9e1948327000d 0x302194c4310181) (w 0xdd40ce434d869a 0x9be150826e86eb 0x1a218c2b905f1 0x76a18fc321063e)) (q (w 0x84c1ff43218426 0x10fe109824a887b 0xbfa0f8c04f03e1 0x11c21e42ff85ca) (w 0x110e02380fa8883 0x78a222c0850495 0xaf413341e383a2 0x8dc180444781fa))))) (q (q (q (q (w 0x112e15d827c8893 0x10820cbc1c7032d 0xec081405b80b6 0x112c0f7410383ba) (w 0xb3c0aa811c8843 0x9a60b98268823b 0x1a225c2ad05f9 0xb2c140432f865e)) (q (w 0x9ee12d827a8503 0x9f2226c2a104e1 0xb3c08f444f84b6 0x42402d415582aa) (w 0x674206835e80b7 0x15c205410982f6 0xc0c161830486bf 0xc1619580068607))) (q (q (w 0x302003c323000d 0xd4c07a40c18696 0x3d61aa80f48647 0x672195c3710339) (w 0xddc0ce434b86e6 0x6761bc819c86a7 0x9721aac38704b9 0xe1412e43718706)) (q (w 0xdce1d082e284bb 0xb8a1bbc39b05c5 0xe641b242e3873e 0xcae1cc832a86cb) (w 0x1a19fc39d067d 0xe740604007873a 0xd2e1ce834a8183 0xdda1b8c39d06e1)))) (q (q (q (w 0xe5c1a04377873a 0xda61cb83688683 0xdaa191c3970645 0xe041b0436b8722) (w 0xdb61c0836c86c3 0xd4a182c3810609 0xd6c1a243538702 0xd261ad8348868b)) (q (w 0x9aa1adc095088d 0x106407c4379812a 0xa6c0ca4381812a 0xa5405d4195838e) (w 0xe0e1728300852b 0x4521c2c0a504f5 0x82c0ec438781e6 0x88e111824a8723))) (q (q (w 0xf7a11fc23f0705 0x88a1cbc15302ae 0x8740be420d841a 0x88e051811682fb) (w 0xb020b6c15302d9 0x8f40fa439981e2 0xcac1c4829e8737 0x3c135432b818e)) (q (w 0xe76063829e8713 0x3c0bc832f06c5 0x5660ac838282f3 0xaf413e4383860e) (w 0x33c0668118873f 0x102e00c827c8743 0x103606880cd04f5 0x99a083c141020d)))))) (q (q (q (q (q (w 0x6e413c441984b6 0x5c20544478366 0xe2604b83888817 0x9aa228c1410201) (w 0x7820d4c1a50352 0xd441c641e183a2 0xb8417c426b873a 0xc5c1f34351828e)) (q (w 0xc1c11f4453860e 0x6c417a423f859a 0x2c2114c229049a 0xc1c1764455801a) (w 0xb8417b445785ca 0x116e1ca82a888b3 0x117606e80e1069d 0x76222fc13502cd))) (q (q (w 0xe4c1544461839e 0xe140da827c88c7 0x1196052825b0516 0x67a0e7c1cf0721) (w 0x8741fe43318662 0x111c12642a38546 0x6c40d782788723 0xc6c16d41b18722)) (q (w 0x9c01a42798532 0xd6042843e804f 0xba203ec02d00f9 0xa84174431b862a) (w 0x5c415982ea8723 0xc4c16b42b38266 0xc7c1ae817a85af 0x111e0e3825685d7)))) (q (q (q (w 0x8060fe820103b5 0x952233c2270069 0x112a0e4c3150392 0x2140b342558596) (w 0xe6609483988897 0x182211c0470845 0x940314469810e 0xabc120830280c7)) (q (w 0xabe0a581648483 0x94a0bec1d102f9 0x1052235c319011a 0x17a236c3190282) (w 0xc6420b405f8076 0x110e075844288df 0xba220ac3150829 0x11c617282a1060e))) (q (q (w 0xe0a239c04b0209 0x940324383859e 0x11de097816488eb 0xc9223cc12f02cd) (w 0x3fc07580ef0022 0x7ba23dc1d701f6 0x11f602981170036 0x81223fc1af0311)) (q (w 0xbfa102c14b044e 0xc0217fc2ad0596 0x4cc20e43018596 0x1206012805c883b) (w 0x120e044823704a5 0x8a40d782b70851 0xbfe18382fe8453 0x1062227c289089d))))) (q (q (q (q (w 0xa2c1c244858512 0xa3414783ee870b 0x121e04a841287df 0x82e10582110339) (w 0x10de144825b086d 0x49401b840b0651 0x2bc07e80f9019e 0x2940758435022e)) (q (w 0x2bc06280f88653 0x31605280eb0652 0x3ac062800901f9 0x26c07e40c58162) (w 0xca6184842c8137 0x562188c311081d 0x49c0894159859e 0xc2c1804127824a))) (q (q (w 0xdf4117430185ca 0x3cc08b440b8696 0x30c04f440f80a2 0x11260ab8448885b) (w 0x62217bc3fb05ed 0x8b419d43fb86de 0xc240ac44898456 0x9340d1824a8917)) (q (w 0x123614b817e8347 0xcca010c021016d 0xc141a140b7863e 0x51422e409d813a) (w 0x1a2199c16702d6 0x8841ba4069840e 0x3441544207844a 0x123e01d841281a3)))) (q (q (q (w 0x12461ba83690311 0xfea249c0a50165 0x60c0f843fb865e 0x10c408941238246) (w 0x79613481e483e3 0x113c134c1e90231 0x2941cf8426892b 0x7e05b801e873f)) (q (w 0x2de0c380530841 0xc9202fc04f00bd 0x9a40f840418082 0x9a6052814b073e) (w 0x76207cc09501f1 0x38405a4421839a 0x61c22744278122 0x50c18140a7814e))) (q (q (w 0x5340a3834e830f 0x101e20380d0828f 0x67224bc07302cd 0x940ca4499836a) (w 0x126e042824e832b 0x31604a825b0189 0x62400a801b0165 0x5ac09e8146893b)) (q (w 0x2404b80b4827b 0x122e11b848a812f 0x1c60b4807102c9 0x6740bd81fd08c1) (w 0x6d4155436386c6 0x1214056827b089e 0x10341c68395073a 0x8b40688458889f))))))) (q (q (q (q (q (q (w 0x11861a680d1828e 0x127e052840f085d 0xf841ec848b07cd 0x3d609580f48943) (w 0x2c405a80cd0155 0x33611684a08157 0xc02095c01b0161 0x5040b6430182ae)) (q (w 0x12860d0824e82db 0x9a408c80a307f5 0x7340f781b30296 0x124c21680b08947) (w 0xc141fd8343014a 0x102620483de894b 0x10b6058842d0165 0xbaa0a8c0d702a1))) (q (q (w 0x4f40b444a78016 0xa7a254c45d027b 0xe9a065c0ff0196 0x7fc24c41c98392) (w 0xc140a382f905f6 0x6241b68462874f 0x126604880ae88c7 0x224255c3150821)) (q (w 0x1214056827a895b 0x64a195c32b0556 0x120a257c293038e 0x82425644838612) (w 0xed40e681db0963 0x12d625783d48967 0xf5c1e983090809 0xcb402a44b787a2)))) (q (q (q (w 0x12e604f80ae865b 0x129c052843305d5 0xc740a081708867 0xb0c2374171811a) (w 0x10240aa812107da 0xf5c0aa83cc8243 0xd840bd41218242 0x8dc23541558686)) (q (w 0xcbc1d3431d87ae 0xe9e24c834c86c3 0xd4c24883930655 0x4a423b432b81ba) (w 0x2b4133440985c6 0x3c40988113056a 0x58622e815f02c2 0xd3c0b281290581))) (q (q (w 0x284088810f04c2 0xa7c0b080b3016a 0x84c2594161884e 0x10ba0b2c1cd03b6) (w 0x99e022820f042a 0x115214fc4b107c1 0x11419244278012 0x2400680b488ab)) (q (w 0xbec0da826688df 0x7ac00c80370296 0x117223bc3f7039a 0x6401b846f065a) (w 0xd4423b832d864a 0x640b28037053e 0xa7e1fb81cd03d6 0x8dc186825307c1))))) (q (q (q (q (w 0x8241f083e70112 0x6401b8454846f 0xc361fb81cd03d6 0xd5222ac4ad07d9) (w 0x99c1a68091030a 0x44417180af0582 0x58c0a28149021a 0x83c03b8073039a)) (q (w 0x1141828327065e 0xcca057c019006e 0x114182807700e6 0x7340f58019006e) (w 0xa7c11b830d07ee 0x504081410d82ca 0x59408681cd03ae 0x58e00c83248207))) (q (q (w 0x1174038429f83d6 0xa7c1d783510296 0x7640078037060a 0x7340f580190206) (w 0xa7a081c16507ee 0xd3214fc3f7039a 0x114408140df81be 0x23c09c80fe8207)) (q (w 0x2d40ae8430811f 0x2c00880fd01fe 0x106024804082bb 0x23c0d2815d06c1) (w 0x64196408f83ba 0xfea0aec351006e 0xbec0ec81b5001e 0x5740a5826908ee)))) (q (q (q (w 0x40c0b283cf006e 0xfdc0e681eb0032 0x6d416f819c82bb 0xf8a16fc2fb05f2) (w 0x2540998423082a 0xa7c07780fd01f6 0xcb60e681db0412 0x144209809505d5)) (q (w 0x6941fb81eb0032 0xd560e681db03ba 0xf8404780ef0845 0x7ac00c8355065a) (w 0xcb60e681db07ee 0xf841f181330829 0x24c0bb808f01fe 0x774104832d0006))) (q (q (w 0x7340f5801903b6 0x11c0ae408f87ee 0x182047c15d011e 0x5761fb803b009e) (w 0x64e0e382970325 0x5940ad841b02b9 0xd6a047c103011e 0xd52065c0950196)) (q (w 0xeda081c4130126 0x2540aec133082a 0xa7c07780fd01f6 0xa5e0e681db0412) (w 0x24c0bb815d01fd 0x76c10481dd052e 0x7a081c103039a 0xa5e05a815d8066)))))) (q (q (q (q (q (w 0xed404780470205 0x6bc0d081c4811f 0xdec0ec82470106 0x641978213087e) (w 0xfdc01b81cd03d6 0xbec0da84068207 0x73c08880a50422 0x3423780b103b2)) (q (w 0xc340818009001e 0x7340f583f702ca 0x49417c408f811e 0x122c1f8410385c2) (w 0x37a092c3dd07d6 0x64c1f140df81c6 0x12bc1f240e387c2 0x12d41e8419387c2))) (q (q (w 0xad409841c582e6 0x2ce0ae80b28263 0x5920aec0370649 0x69417541cf861a) (w 0xdca14fc1db03ba 0x104a094c1ff0252 0xa7a024c0490126 0x12602481cd090e)) (q (w 0x122049c0d50051 0x1260298051008e 0x684059807f00b9 0x29400e81d905d6) (w 0xfec252802904ce 0xec0e681eb009e 0x14c0288327066e 0xb2c224402987ee)))) (q (q (q (w 0x82416e82e880bb 0x98c12f81d90582 0xa740e6801f016a 0x1d4039803281ab) (w 0xfdc02f81648067 0xaac1c2401d803a 0x17e197839507f6 0x4be089812f0581)) (q (w 0x7fe1f0810707a1 0x97e1fd840d00bd 0xa405280bd0971 0xbac0cc81a707f6) (w 0xc141a181cd03d6 0xa61fb805300a2 0x27c16080bf06e5 0x2cc14b825d021e))) (q (q (w 0x99c0d781b7030a 0x76403a820f00e6 0xcbc0e681eb0052 0x14c02883050686) (w 0x664175402987ee 0x7c08684a503b2 0x14c028815b01ca 0x7ac02481650052)) (q (w 0x23c0e783f7039a 0x44c0968078813f 0xc406f80f1024e 0xfec25280a5003e) (w 0x75c1758199034e 0xc3c02e4031864e 0x6141eb83d505ca 0x76411b826702e2))))) (q (q (q (q (w 0x36c04f81ff0062 0xec02980510052 0x7340f5804902ca 0xa60e7808f07ee) (w 0x2cc15c806d0405 0x70c06b80d90226 0x294197837b00be 0x7403f83fb070a)) (q (w 0x14c1fd8493093e 0x7ac0b281d700a2 0x23c0e783f7039a 0xe9a00ec02902ea) (w 0x1c40888149028a 0x174234819280bb 0x13c0b9801d030a 0xa4193803b0306))) (q (q (w 0x14c0e681eb02ca 0x760e783f700a2 0x3541a6813104c9 0x284088810f0122) (w 0xcc059829708a6 0x2bc13381af036e 0x1dc03a806f00e6 0xa4193801d03b2)) (q (w 0x7340f5808f02ca 0x73c1fb805100a6 0x59c0358160803b 0x117400f8145026a) (w 0xcbc1c6830501ca 0x64c0b881c48067 0x97c0c2803303fe 0xec0c1817302ea)))) (q (q (q (w 0x23c02481650052 0x14402981cd03d6 0x7406d81cf07ee 0x7fc0b8831c8053) (w 0x1dc0398333046e 0x36c01481d90412 0x594182803b003a 0x14c0e6808f0092)) (q (w 0x1140e783f700a2 0x8ec0cf401d82ca 0xce220801c8053 0x572022c2130039) (w 0x7a024c019001e 0x68425282490106 0x6402482eb0332 0xdc0ec81eb001e))) (q (q (w 0x59400e81cd07ee 0x32a024c0450066 0x5dc077832f071a 0xdbc23f824680bb) (w 0x7640bb8019065e 0x59401b81eb008a 0xfdc0e6801d0092 0xc0c0df802c80d7)) (q (w 0x41c1eb815700f6 0xae41d7820300ce 0x35c00f8113005e 0x29402f8493054e) (w 0xfd4227849f070a 0x23c229816300d6 0x74222804f0076 0x7640bb832f02ea)))))))) (q (q (q (q (q (q (q (w 0x7ac00c8049008a 0x5941fb8037039a 0x54095401d8066 0x5c00980b0805b) (w 0x111a016c02d03de 0xeda017c089062a 0xc5c1f04033889a 0x5cc0194045862a)) (q (w 0xce0e6804703ba 0x77407e81a900b9 0xb4023809503b6 0xce0e68033012a) (w 0x126185830907c1 0x9fa02ec44d07c5 0x10141de405f814a 0xc1c18a83ec80cf))) (q (q (w 0x19e104812500ce 0x4f2035c31507a1 0x1162036c0e50102 0x38422e8277028e) (w 0x2ac05a80b103de 0xc008800b00aa 0xd2c19c8109068e 0x7411681cd06a6)) (q (w 0x741008067034a 0x19e0e681db03ba 0x4c00b81550859 0x4e00081b303de) (w 0x47a00bc0010212 0xc6c0a980570586 0xf441e681fb079e 0xf6c23683d880df)))) (q (q (q (w 0x694084407387ba 0x7340ee820103b6 0x1cc043816c80eb 0x36c0c180e300de) (w 0x2c02a80b503de 0x5cc03a80030022 0x69400b834b0672 0x77410081db0412)) (q (w 0x69400b8067039a 0xcc0ee820103b6 0x332001c1cd003a 0x8b40f7804f0242) (w 0x5c03380030366 0x7741008209034a 0xcc00e81cd03b6 0x1ac2234003887a))) (q (q (w 0x1561e88089043e 0x99a033c00f0211 0xec082406b807e 0x18202ac05500df) (w 0x15400e407380ae 0xf3202ac0030066 0x89c10f83d70706 0x19c0d0849a80eb)) (q (w 0x19e0eb8221044a 0x19c03cc21303b1 0xd7c1f34067839a 0xc2c0b7407b820e) (w 0xf7c1cb8141010e 0x1d4033807b07b2 0xc02a82270076 0x722001c033003a))))) (q (q (q (q (w 0x12dc116835300da 0xf44104821f0112 0x76c0ee81a50402 0xbcc1604055839a) (w 0x1b623583ce80cf 0x82410f83d100aa 0xeda02ac1cd03b6 0x1d618382e50722)) (q (w 0xa8403dc29104d9 0x17c03a83f107e6 0x23e20581b30372 0x117204fc051070d) (w 0x2c05a80e101a2 0x6741c9832f0022 0x27c116801706a6 0x5cc047814b04d2))) (q (q (w 0x3cc033809e8157 0xba415083e280cf 0x43c0f740af882e 0x4400580b10312) (w 0x97403382c1065e 0x2c205ac22d039a 0x103c19780110016 0x11602280ae8017)) (q (w 0x2c05280b505ba 0xd4c1a5819d06ce 0x23c11681cd002e 0x82410080550156) (w 0x76c0ee81a502e6 0x542164055839a 0x7ba047c0a3002b 0x1c02980a3002a)))) (q (q (q (w 0x2940c44007867e 0x23c0058365002b 0xd8c0bd834506ba 0xbaa055c00f0336) (w 0x2ac0f7803700a6 0xcc00e81cd0336 0x540f740ab801e 0xdac0028051081e)) (q (w 0x8bc1be837f000e 0xcc00e81cd0156 0xdc1754015801e 0x6640d9801303de) (w 0x1540e6800f002a 0x4e00e80330006 0x764104807508a9 0x128a009c1cd0026))) (q (q (w 0x118200ac14b013e 0xc1403880dd01c2 0xe3c00a8053064e 0x27c0e6800f000e) (w 0x125a00ac2690296 0x52c00a81d900ee 0xc0098055039a 0x1ea00ac01d0066)) (q (w 0x1c61e983d503f6 0x19c12e836d0311 0x1b41e84067800a 0xdc029826680db) (w 0x8b4019805503de 0xc0ec801d0026 0x42c17b4075839a 0xe4c16e82a90582)))))) (q (q (q (q (q (w 0xd9c1b6804506e2 0x11bc0c480b10742 0x60008009001a 0xd041d080c30699) (w 0xb4047849d01e2 0x1c1fd836708fa 0x824009822d0002 0x1d40f481cd03b2)) (q (w 0xcc0018055002a 0x4c1168067003a 0x7403a81cd0006 0x7340ec820900da) (w 0x7400a8033043e 0x26083805c8003 0x1c4006c1730076 0xc02a800102e6))) (q (q (w 0x600e80150066 0x5cc01d80150011 0xc00e803300aa 0x106c18c84468013) (w 0x87c00483d1079e 0x2600e80150066 0x2dc004806b03b1 0x4c1168001014a)) (q (w 0xcc00e81cd00aa 0x3c409740018006 0xf5c18083d48013 0xcc0068013879e) (w 0x740008227043e 0xaf406b8112801b 0x29402f827d0556 0x46404980b2802b)))) (q (q (q (w 0x20c00a81e90062 0x6740d081a7003e 0x41108227044a 0xcd40058395003a) (w 0xcf421681cd000e 0xcc20780b7063e 0x34001800f014a 0xc8400081cd00f2)) (q (w 0x672006c001039a 0x3c19780850942 0x93c0af849c802b 0x5c0f781190342) (w 0xd9c00a80530146 0xc01981cd000e 0x3400e8221044a 0x1e00781d70002))) (q (q (w 0x7e1b883770581 0x51400f83670311 0x14401c809f03de 0xc0e68007000a) (w 0x41108227044a 0xb02003c00d003a 0x117417181690216 0x1c03c401f8732)) (q (w 0x2a003c001039a 0x5c12e8333003e 0x914108820b06a6 0x73400381db03ba) (w 0x89c11280030066 0x4006801d0442 0x93c0d082ea800f 0x109c109808503b2))))) (q (q (q (q (w 0x7741088432802f 0x103c05b801703b6 0x40068007014a 0x7ba000c1cd0006) (w 0x4741d640038312 0x114403983cc800f 0xec01983af010e 0xa006c1cd03b6)) (q (w 0xe0028051093e 0x24424e80cf069d 0x29c0f780f10232 0x14c23e80a3005a) (w 0xd4c1b48003064e 0xe1128221040e 0x29400481510929 0x4a004c25b070a))) (q (q (w 0x73400483af08a2 0x4e1ac8009843e 0x33c06083570011 0x46404881b3093a) (w 0xb405381ef01e2 0xc9c029847d0146 0x5dc01f801306d2 0x40e681db03b2)) (q (w 0x2600e8033001a 0x464048814f0911 0x11f4051802d01e2 0x8b41ba832700a6) (w 0x5d401f80090456 0x340ed81d902ee 0x26000801d039a 0xebc228846b07a1)))) (q (q (q (w 0x7410f80330426 0xb02004c0090412 0xcac248825b0812 0x57400a81ef0072) (w 0x4d423c400d86a6 0x3d422f401385c6 0x21400982c10646 0x34002802d04c2)) (q (w 0x5dc0ba820706a6 0xcc0e681db03b2 0x88411382250002 0x161098009003a) (w 0x7640bb81750005 0x14000801d039a 0x7340bb80028013 0x8440028001003a))) (q (q (w 0xe741c4400d8012 0x340ee8003012e 0x2410883530716 0x7341128221000a) (w 0x942000c001003a 0x1bc0ed40038612 0x41da4005839a 0xa9c0c384948003)) (q (w 0xba004c385014a 0x6000801d043e 0x65a006c0eb08f9 0xeaa009c0250536) (w 0x41d44015808e 0x7603f8480802f 0xb1200fc2750151 0x540ed402f804a))))))) (q (q (q (q (q (q (w 0x84c002c1cd000a 0x87c00183b4802b 0xe00a80050412 0xed2018c1fd0815) (w 0x122c1e04033802a 0x7e00f82c08073 0x1410a80150061 0x13c01783ec800b)) (q (w 0x73400281b303de 0x5400180010796 0x1602783f68007 0x63c0dd81bd05f9) (w 0xec00e824a802b 0x20c1d2401d87fe 0xf0c12580870046 0x84c0e681db0076))) (q (q (w 0xc00083f7009e 0xfdc027801c8047 0x98409482c0803b 0x84c00e4031865e) (w 0xc200ec0030046 0x77407e80fb0136 0xc01a801c8047 0xec03183a8803b)) (q (w 0x7341fb804f03b6 0x4a018c0030002 0xec01ac1dd02e6 0x7341da83a9020a) (w 0xf4201fc01d0002 0xc4104803f0906 0x741da4031803a 0x1160238030807f)))) (q (q (q (w 0xf0a002c00508e9 0xa5400a4007800e 0xb3c0f38025032a 0x124172808d07b2) (w 0x1c0028001000e 0x8c04e40058002 0x76c0ee80110192 0xfdc028841301f6)) (q (w 0x11400280eb001a 0x740018001039a 0xd2002c03f0062 0x4ec23d4007839a) (w 0x40038038802b 0x272003c045007e 0x3ec01180110272 0x1c07580510826))) (q (q (w 0x6402281db03ba 0xc400283f703d6 0xef40018001039a 0xbcc0a7801e8007) (w 0xeba002c115022e 0x116a003c3ab08a2 0x6c00ec0a90692 0xbdc08c827701a6)) (q (w 0x52c11681cd03de 0x7200dc0010006 0x7c40da827701a6 0x64000814b05f6) (w 0xc1fb81cd03d6 0x7e01783b4803b 0x89c1d6802380ae 0x7a018c0170006))))) (q (q (q (q (w 0x89c018801b009e 0x6e00b8003000e 0x13c011802f07b5 0x6c00b846707ee) (w 0x6c00e8003000e 0x60c0ca4007800e 0x5e01881cd03d6 0x1c0e6843b0769)) (q (w 0x1040ee4017802e 0x7ac00c8007002a 0x5601883f7039a 0x541e1808d0955) (w 0x5600080170412 0x1c00a804103b5 0xfdc0e681eb0032 0x10ec1e240158062))) (q (q (w 0x5c00381cd002a 0x9d40c440158002 0xd1c179836d0582 0x7a40028117022a) (w 0x442174005845a 0x5e0ee80fd034a 0xc9c1a6814f05bd 0x40c00880c9065e)) (q (w 0x14402380168023 0x8ac116800503de 0x73400680eb0002 0x600a80070006) (w 0x3f407d81a50021 0x14402380eb03ba 0x34000840307ee 0x540038003039a)))) (q (q (q (w 0x600381cd0872 0x6b400940038776 0x1604481c7032a 0xde2003c0990675) (w 0xe02006c2ef053a 0x10741ad40118266 0xc44001401381fe 0x5618883ba8007)) (q (w 0xea4147826f076d 0xe00a8003050e 0x2ea00bc0e70171 0x5041d54019804a) (w 0x5e00b83a88037 0x108200cc0190751 0x106200ec1730426 0x15c1d640238516))) (q (q (w 0xc6063826a805f 0xfbc1e382890791 0xe61568280806b 0xa1201fc2890771) (w 0x10616984290306 0xe18a80050005 0xeda002c0390779 0xc0194039807e)) (q (w 0x4e04a80128007 0xce152818104e1 0x50c15381230505 0x10415b83f905ea) (w 0xd3a01fc2d3044e 0x10d2020c137027e 0x88a022c14f0142 0x86c208404780a6)))))) (q (q (q (q (q (w 0x1460448049862a 0x10401e80430609 0x8640e981de807b 0xac421b80188083) (w 0xff41818173076e 0x86411d804108e2 0x55c120819f0772 0x12020c3af0546)) (q (w 0x1602082f10526 0x2e155800b0729 0x1060e582bb03c9 0x6c2008219033d) (w 0x6e0ab82a30482 0x2340244043877a 0x104c023803c8093 0x31201ec0eb008a))) (q (q (w 0xb41824045814a 0x3b4077800f08ba 0x3e41c080ff057e 0x4ec215828f012a) (w 0x10c1f3400f810a 0x11e02581068087 0x8a410683530951 0x5e4104800c8097)) (q (w 0x3600181a30496 0x42002c0050779 0xb401b800d02f2 0x4c01d804103da) (w 0xc0d1824b0412 0xf3a006c095051e 0x1600280430036 0x10c07b801b075d)))) (q (q (q (w 0x3e2002c00501ee 0x4604a80eb007a 0x1040f6804f0235 0x25414780130076) (w 0x3a401580268027 0x67c04181c10746 0x82410c821d048e 0x1fc1d681530026)) (q (w 0x441d78227001a 0xebc02383aa801b 0xedc00283a9001a 0x2c1324005876a) (w 0x29c052838508ca 0x52417f83b904b6 0x4cc225828f0286 0xef41fe8457053a))) (q (q (w 0x241dc400b8752 0x1114172821f04aa 0xea400583bd0412 0xa9c01483028013) (w 0xee401180ad04f6 0x5ac0a182ff0482 0xff414e828f02ce 0xa8c17282ed0266)) (q (w 0x5641d6400b810a 0x824042824b043e 0x241d483bd0016 0x6d42314009800a) (w 0x44c214827701a6 0x14c1fc82fb0862 0x2e11382050296 0x96c24281b1000d))))) (q (q (q (q (w 0x36149803e800f 0x3401a80070791 0x59c0b5814d0062 0xf041a8813b041a) (w 0x21411381a30016 0x11cc1df4007801e 0x9340d1804a8017 0x2c113800d86a2)) (q (w 0x140048085000e 0x1624683b5076e 0xeba003c1010755 0x261218005062e) (w 0xef2005c0850019 0x161218005060e 0x261d480090016 0x1600482270009))) (q (q (w 0xeaa004c0210745 0x9420f400b88e6 0x1441da8005001b 0x3e10b8250800b) (w 0x14008c0030761 0xeca00dc3b30027 0xb34194402180b6 0x3e118800e8047)) (q (w 0xc640468235088d 0xb440c68284804b 0x74416340278766 0x8e11980228053) (w 0x95c12981ab033d 0x3e184808b001e 0x4c013c293004d 0xa3400c402b8772)))) (q (q (q (w 0x4e00980148033 0x67c0c582590735 0xecc0be81e10432 0xb5421283ac805b) (w 0xd60c583308063 0x7cc01bc23d033d 0xc401482e7006a 0x5f409d802d0076)) (q (w 0xecc1d881d1075e 0xb6143817e8053 0xa61d880290015 0x1f2018c28d073d) (w 0x7dc0de8069001e 0x60c01883bd0046 0x16411a808903ea 0x3e01583ad075e))) (q (q (w 0x50c0a5823f0779 0x3c1da808502ce 0x3e09983ad075e 0x1a011c1050755) (w 0x7a007c3b3001e 0xb1c0e582590642 0xa401d82cd05ca 0x204004401f8766)) (q (w 0x52c157816701b6 0x1c099801f077a 0xeb41d7800f0752 0x3e14380188013) (w 0x5400980090045 0x2600983b300b6 0xa4221813b075d 0x4c0048021075a))))))))) (q (q (q (q (w 0x3dc02680608013 0x75412c8009010e 0x6623a83a88027 0xb64032819103f1) (w 0x7e0e880870592 0x86139802d0071 0x5fa011c239006d 0xcc01181f50322)) (q (w 0x8e004808700ca 0x8c1db80450031 0x7c1dd8021010e 0x96400983b10012) (w 0xacc07d40138766 0xc4c16b82db0586 0x24030803b01d6 0x2404380050776))) (q (q (w 0x1600283ba8033 0x5a00fc0130532 0x7c0048117014a 0x4c0758019009e) (w 0x540078000802f 0x600980170762 0xeb40a9802f0235 0x1a000c0090002)) (q (w 0x2400083ab0282 0x1e00183b28003 0x1c024801107d1 0x41dc4007804a) (w 0x1c0044001804e 0x1c00e83b4800f 0x12003c0010762 0x4003800904f2)))) (q (w 0xeb424781e2800b 0x2541dd801b00b6 0x11341db800b04f2 0x341d883a9000a) (w 0xc00040058012 0xa 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1865165 : (runProg 5 (evenMask 217) (s1865165,get4 s1865165 0) p1865165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h62 h64 h76 h79 h81 h92 h100 h108 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u36 := (R u100 Z1818 100)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1865165 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z2287 37),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u14 Z791 14),(R (R Z2642 u83 83) u113 113),(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z3260,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1755,Z3756,Z1755,Z1755⟩⟩,⟨⟨(R u76 Z184 76),Z2383,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z941,(R u126 (R u120 Z2790 120) 126),Z941,Z941⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z3318,(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1906 37),Z3872,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z469,(R u79 Z2428 79),Z469,Z469⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u126 Z1539 126),Z3491,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2011,Z4018,Z2011,Z2011⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z2551,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1193,(R u57 Z3118 57),Z1193,Z1193⟩,⟨Z1620,Z3639,Z1620,Z1620⟩,⟨(R (R Z2166 u108 108) u122 122),Z4070,(R (R Z2166 u108 108) u122 122),(R (R Z2166 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2329,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 (R u76 Z810 76) 79),Z2649,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1341,(R u126 Z3293 126),Z1341,Z1341⟩,⟨(R (R Z1788 u33 33) u36 36),Z3810,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z2390,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨(R Z959 u17 17),(R (R Z2829 u53 53) u56 56),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u21 Z1456 21),Z3322,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z1913 37),(R u81 Z3982 81),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z479,(R (R Z2457 u44 44) u176 176),Z479,Z479⟩,⟨(R u21 Z1081 21),(R u121 Z3028 121),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1558,Z3506,Z1558,Z1558⟩,⟨(R u120 Z2057 120),Z4027,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨(R (R (R (R Z669 u69 69) u73 73) u78 78) u93 93),(R (R Z2565 u58 58) u178 178),(R (R (R (R Z669 u69 69) u73 73) u78 78) u93 93),(R (R (R (R Z669 u69 69) u73 73) u78 78) u93 93)⟩,⟨(R u120 Z1228 120),(R u126 (R Z3205 u122 122) 126),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3645,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2188,Z4114,Z2188,Z2188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2340,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z896,(R u120 Z2674 120),Z896,Z896⟩,⟨Z1358,(R u126 (R u120 Z3301 120) 126),Z1358,Z1358⟩,⟨(R u100 Z1854 100),Z3823,(R u100 Z1854 100),(R u100 Z1854 100)⟩⟩,⟨⟨Z370,Z2409,Z370,Z370⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2886 120),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R Z1470 u157 157),Z3328,(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R u37 Z1961 37),(R u81 Z3996 81),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z528,(R Z2482 u108 108),Z528,Z528⟩,⟨(R u21 Z1133 21),(R u121 Z3039 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R Z1577 u15 15),Z3525,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2093 121),Z4041,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u14 Z683 14),(R (R (R Z2592 u82 82) u113 113) u122 122),(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u57 Z1248 57),Z3211,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1658 u92 92),Z3661,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R (R Z2195 u44 44) u59 59) u171 171),Z4147,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 Z2361 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z901,(R u120 (R u100 Z2690 100) 120),Z901,Z901⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u126 Z3306 126),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1873 37),Z3866,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u1 Z414 1),(R u79 Z2421 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u57 Z2925 57),(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1511,Z3424,Z1511,Z1511⟩,⟨(R u37 Z1972 37),(R u81 Z4004 81),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z2487 u108 108),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u21 Z1145 21),(R (R (R Z3102 u92 92) u108 108) u122 122),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R u79 Z1598 79),Z3609,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R (R Z2138 u44 44) u58 58) u170 170),Z4050,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R (R u14 Z695 14) u142 142),(R (R Z2615 u59 59) u179 179),(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3670,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,(R Z2220 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z2299 u173 173),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u14 Z792 14),(R (R Z2643 u83 83) u113 113),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3261,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z1765,Z3767,Z1765,Z1765⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z2385,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z944,(R u126 (R u120 Z2793 120) 126),Z944,Z944⟩,⟨(R (R Z1393 u83 83) u89 89),Z3319,(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R u37 Z1907 37),(R u81 Z3899 81),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u14 Z476 14),Z2435,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u21 Z1077 21),(R u121 Z2935 121),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1553,Z3495,Z1553,Z1553⟩,⟨(R (R Z2032 u36 36) u56 56),Z4019,(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z2560,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1194,(R (R Z3129 u53 53) u62 62),Z1194,Z1194⟩,⟨(R (R Z1627 u28 28) u160 160),Z3641,(R (R Z1627 u28 28) u160 160),(R (R Z1627 u28 28) u160 160)⟩,⟨(R (R Z2167 u108 108) u122 122),Z4071,(R (R Z2167 u108 108) u122 122),(R (R Z2167 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2330,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z821 76),Z2651,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1352,(R u126 Z3294 126),Z1352,Z1352⟩,⟨(R u100 Z1796 100),Z3816,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u79 Z335 79),Z2394,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z962 u17 17),(R (R Z2830 u53 53) u56 56),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u21 Z1458 21),Z3325,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u101 Z1933 101),(R u81 Z3984 81),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u21 Z1085 21),(R u121 Z3036 121),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1560,Z3519,Z1560,Z1560⟩,⟨Z2064,Z4033,Z2064,Z2064⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z2567 u58 58) u178 178),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u57 Z1239 57),(R u126 (R Z3206 u122 122) 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3647,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨(R (R (R Z2191 u44 44) u59 59) u171 171),Z4133,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u14 Z2342 14),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z897,(R u120 (R u100 Z2679 100) 120),Z897,Z897⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u126 Z3303 126),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R u100 Z1865 100) u108 108),Z3824,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩⟩,⟨⟨(R Z377 u136 136),Z2414,(R Z377 u136 136),(R Z377 u136 136)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2898 120),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1500,Z3351,Z1500,Z1500⟩,⟨(R u37 Z1969 37),(R u81 Z3998 81),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z532,(R Z2484 u108 108),Z532,Z532⟩,⟨(R u21 Z1142 21),(R u121 Z3040 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u79 Z1585 79),Z3557,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u121 Z2096 121),Z4042,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R u14 Z684 14),Z2594,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u57 Z1251 57),Z3227,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1712,Z3663,Z1712,Z1712⟩,⟨(R Z2217 u108 108),Z4153,(R Z2217 u108 108),(R Z2217 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 Z2367 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z903,(R u120 (R u100 Z2692 100) 120),Z903,Z903⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R u120 Z3308 120),(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1875 37),Z3867,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨Z459,(R u79 Z2424 79),Z459,Z459⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u57 Z2926 57),(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u14 Z1512 14),Z3428,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u101 Z1995 101),(R u81 Z4012 81),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u76 Z548 76),(R u57 Z2490 57),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1182,(R (R (R Z3104 u92 92) u108 108) u122 122),Z1182,Z1182⟩,⟨Z1606,Z3613,Z1606,Z1606⟩,⟨(R (R (R Z2140 u44 44) u58 58) u170 170),Z4056,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u79 Z771 79),(R (R Z2616 u59 59) u179 179),(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3696,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R Z2221 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z2304 101),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u14 Z793 14),(R (R Z2644 u83 83) u113 113),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z3262,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1782,Z3773,Z1782,Z1782⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z2387,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z945,(R u126 Z2796 126),Z945,Z945⟩,⟨(R u21 Z1449 21),Z3320,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1910 37),Z3900,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u14 Z477 14),Z2439,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u21 Z1078 21),(R u121 Z2937 121),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1554,Z3496,Z1554,Z1554⟩,⟨(R (R Z2034 u36 36) u56 56),Z4025,(R (R Z2034 u36 36) u56 56),(R (R Z2034 u36 36) u56 56)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R (R Z2562 u58 58) u178 178),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1199,(R u126 (R u121 Z3132 121) 126),Z1199,Z1199⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3642,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨(R Z2168 u122 122),Z4072,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u14 Z2333 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z822 76),Z2656,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1353,(R u120 Z3298 120),Z1353,Z1353⟩,⟨(R u100 Z1799 100),Z3817,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z2399,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z990,(R u120 Z2837 120),Z990,Z990⟩,⟨(R u21 Z1461 21),Z3326,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z1936 101),(R u81 Z3986 81),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨(R u21 Z1130 21),(R u121 Z3037 121),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1562,Z3521,Z1562,Z1562⟩,⟨(R u57 Z2067 57),Z4034,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z2588 u113 113) u122 122),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u57 Z1242 57),(R u126 (R Z3207 u122 122) 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1653 u92 92),Z3649,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R (R Z2193 u44 44) u59 59) u171 171),Z4140,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z2193 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u14 Z2347 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z898,(R u120 Z2680 120),Z898,Z898⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u126 (R u120 Z3304 120) 126),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R u100 Z1869 100) u108 108),Z3825,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩⟩,⟨⟨Z403,(R u79 Z2415 79),Z403,Z403⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2923 57),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u14 Z1503 14),Z3384,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u37 Z1970 37),(R u81 Z4000 81),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z2485,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u21 Z1143 21),(R u121 Z3041 121),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1586,Z3560,Z1586,Z1586⟩,⟨Z2117,Z4043,Z2117,Z2117⟩⟩,⟨⟨(R u14 Z689 14),Z2610,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1256 u17 17),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1729,Z3665,Z1729,Z1729⟩,(R Z2218 u108 108)⟩⟩,⟨⟨⟨Z141,(R u126 Z2372 126),Z141,Z141⟩,⟨(R Z906 u17 17),Z2753,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R u120 Z3310 120),(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3868,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u14 Z465 14),(R u79 Z2426 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u21 Z1044 21),(R u57 Z2927 57),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u14 Z1514 14),Z3488,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u101 Z1996 101),(R u81 Z4016 81),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1187,Z3105,Z1187,Z1187⟩,⟨Z1608,Z3632,Z1608,Z1608⟩,⟨(R (R (R Z2141 u44 44) u58 58) u170 170),Z4057,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩⟩,⟨⟨(R u79 Z772 79),(R (R Z2618 u59 59) u179 179),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3258,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1749 100),Z3752,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z2320 101),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 (R u76 Z809 76) 79),Z2647,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u126 (R u120 Z3292 120) 126),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1785,Z3774,Z1785,Z1785⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),Z2388,(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86)⟩,⟨Z946,Z2806,Z946,Z946⟩,⟨(R u21 Z1452 21),Z3321,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u37 Z1912 37),Z3901,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨(R u14 Z478 14),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u21 Z1080 21),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1557,Z3505,Z1557,Z1557⟩,⟨(R u120 (R u100 Z2054 100) 120),Z4026,(R u120 (R u100 Z2054 100) 120),(R u120 (R u100 Z2054 100) 120)⟩⟩,⟨⟨Z618,(R (R Z2563 u58 58) u178 178),Z618,Z618⟩,⟨(R u120 Z1226 120),(R u126 (R u121 Z3137 121) 126),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3644,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨Z2170,Z4078,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u14 Z2336 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,Z2662,Z894,Z894⟩,⟨Z1355,Z3300,Z1355,Z1355⟩,⟨(R (R Z1817 u67 67) u97 97),Z3820,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z353,(R Z2406 u15 15),Z353,Z353⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2840 120),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u21 Z1462 21),Z3327,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u37 Z1959 37),(R u81 Z3988 81),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z512,(R (R (R Z2461 u44 44) u64 64) u176 176),Z512,Z512⟩,⟨(R u21 Z1131 21),(R u121 Z3038 121),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1571,Z3524,Z1571,Z1571⟩,⟨(R u57 Z2070 57),Z4035,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u14 Z678 14),(R (R (R Z2589 u82 82) u113 113) u122 122),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u57 Z1245 57),(R u126 (R Z3210 u122 122) 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1655 u92 92),Z3651,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R (R Z2194 u44 44) u59 59) u171 171),Z4141,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z2358 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z899,(R u120 (R u100 Z2685 100) 120),Z899,Z899⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u126 (R u120 Z3305 120) 126),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R (R u100 Z1870 100) u108 108),Z3854,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩⟩,⟨⟨(R u1 Z408 1),(R u79 Z2418 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R u57 Z2924 57),(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R u14 Z1506 14),Z3385,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u37 Z1971 37),(R u81 Z4002 81),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z2486 u108 108),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u21 Z1144 21),(R (R (R Z3101 u92 92) u108 108) u122 122),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u79 Z1589 79),Z3608,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2135,Z4049,Z2135,Z2135⟩⟩,⟨⟨(R u14 Z690 14),Z2613,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1288,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1288,Z1288⟩,⟨Z1732,Z3668,Z1732,Z1732⟩,(R Z2219 u108 108)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z2382,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z908 u17 17),(R (R (R Z2777 u53 53) u56 56) u62 62),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1390 u89 89) u92 92),Z3317,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3871,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u14 Z466 14),(R u79 Z2427 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u21 Z1046 21),(R u57 Z2928 57),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u14 Z1517 14),Z3489,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u101 Z1999 101),Z4017,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z2548,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1188,(R u57 Z3117 57),Z1188,Z1188⟩,⟨Z1614,Z3635,Z1614,Z1614⟩,⟨(R (R Z2164 u108 108) u122 122),Z4064,(R (R Z2164 u108 108) u122 122),(R (R Z2164 u108 108) u122 122)⟩⟩,⟨⟨Z777,(R (R Z2619 u59 59) u179 179),Z777,Z777⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3259,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1752 100),Z3754,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u37 Z2284 37)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1865165 ok1865165)
