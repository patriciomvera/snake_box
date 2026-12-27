import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 128104447385737) (lf 14832738501) (lf 16040845503)) (node (lf 24740957921293) (lf 106114751766697) (lf 122610110881991) (lf 3293511)) (node (lf 1677910023) (lf 11658617006051033448476) (lf 6308986960) (lf 98966515908636)) (node (lf 2214830097) (lf 11953940561512599404548) (lf 1639370194860736556) (lf 15435874371))) (node (node (lf 2483200005) (lf 1532077) (lf 14966989007) (lf 3187075)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 136903762026649) (lf 3318163)) (node (lf 144128933447761928) (lf 139100905906333) (lf 130307497435301) (lf 1597475)) (node (lf 29140078370853) (lf 14430101703) (lf 16040714415) (lf 16913170516))) (node (node (lf 2617368583) (lf 15906349229) (lf 5839167571) (lf 3227927)) (node (lf 29139004497941) (lf 99517749035156) (lf 9224371956933029675162) (lf 3309947)) (node (lf 972865490711117960) (lf 35738356260913) (lf 1071984270166769830) (lf 126455112319016)) (node (lf 125906229436549) (lf 972891882010476680) (lf 679987) (lf 16643981419))) (node (node (lf 22541666230281) (lf 11745419407) (lf 50583239802948) (lf 3326257)) (node (lf 99516339658901) (lf 8254873627) (lf 1135028616763703452) (lf 10200834072)) (node (lf 423355958903881742) (lf 9445602264933595480224) (lf 136904835899561) (lf 12885450816)) (node (lf 15503515783) (lf 1794255) (lf 1702428286225432634) (lf 15503515783)))) (node (node (node (lf 1106053) (lf 1044928033423917192) (lf 15906480269) (lf 140753462083774)) (node (lf 112709673787525) (lf 11879686289) (lf 999917878962176150) (lf 3244363)) (node (lf 10256777027746147745798) (lf 103916399665309) (lf 6174670880) (lf 116558702215196)) (node (lf 4362346513) (lf 14295801989) (lf 16980484301) (lf 1597547))) (node (node (lf 11074084997) (lf 1417261) (lf 13893165199) (lf 3260675)) (node (lf 10134659219) (lf 1482805) (lf 6241869907) (lf 3195245)) (node (lf 88520954929301) (lf 9298023808193998979228) (lf 1062975421309026468) (lf 15435874339)) (node (lf 55528088969221) (lf 14430036103) (lf 16040960177) (lf 15772336214))) (node (node (lf 10134560903) (lf 4228259887) (lf 5839151123) (lf 3162407)) (node (lf 46732801155093) (lf 12752142502) (lf 6241820749) (lf 9663963152)) (node (lf 120409073885339) (lf 35738289143840) (lf 57731273498665) (lf 16912810024)) (node (lf 1368103) (lf 1044953874766004360) (lf 2056371) (lf 16913465464))) (node (node (lf 92919001325703) (lf 1450033) (lf 119311307530389) (lf 3195197)) (node (lf 117110136316053) (lf 16845873339) (lf 6376087639) (lf 10201096216)) (node (lf 2214830105) (lf 565315) (lf 1908905) (lf 125357211287616)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 2056411) (lf 22542605918217)))) (node (node (node (lf 1597575) (lf 483373) (lf 7449747535) (lf 2105593)) (node (lf 1171471) (lf 7084346957107568115856) (lf 14564384981) (lf 3178833)) (node (lf 118207768879239) (lf 106115557138589) (lf 1053968771944571074) (lf 10469859356)) (node (lf 106113677861009) (lf 125907840311429) (lf 9298226494919463764140) (lf 2064451))) (node (node (lf 11074183301) (lf 4094009381) (lf 1513254010252525584) (lf 3178761)) (node (lf 14161207443) (lf 32988906012708) (lf 4501428942933745877018) (lf 3244399)) (node (lf 119307817394327) (lf 12953575611) (lf 495453140528414758) (lf 2064419)) (node (lf 99517413531813) (lf 14027382981) (lf 1153052362330144944) (lf 15301697636))) (node (node (lf 13355835527) (lf 3154436111) (lf 14698602707) (lf 3326247)) (node (lf 83418980840616371454885892) (lf 104465551376534) (lf 139103053766869) (lf 116557896908816)) (node (lf 3394345040695296950284) (lf 106115691421873) (lf 15638257893) (lf 116560312827956)) (node (lf 10847144907794593103878) (lf 745551) (lf 137454121795762) (lf 10847144907794593103878))) (node (node (lf 9731907717) (lf 35737416605737) (lf 990909030104334484) (lf 3178821)) (node (lf 117110136283269) (lf 1548349) (lf 778319) (lf 125354526933016)) (node (lf 4362346521) (lf 1614019) (lf 909419) (lf 136352327729216)) (node (lf 468400752277372964) (lf 7315529805) (lf 1153060609606910172) (lf 468400752277372964)))) (node (node (node (lf 1409359877) (lf 483363) (lf 5302181903) (lf 141304224751809)) (node (lf 2951623176328392572936) (lf 3959840787) (lf 14564384921) (lf 3342673)) (node (lf 963853893275631750) (lf 139101174472861) (lf 486445941139456068) (lf 11274616867)) (node (lf 319523) (lf 56630687948871) (lf 16040911055) (lf 126458065109076))) (node (node (lf 1006706695) (lf 15906250925) (lf 14027432081) (lf 3293455)) (node (lf 29138736029715) (lf 32988905898004) (lf 14832853147) (lf 3252619)) (node (lf 7969714099905612644488) (lf 12953575599) (lf 128108608413863) (lf 13087604776)) (node (lf 125906229469349) (lf 14027382921) (lf 1153051262549885104) (lf 15435915366))) (node (node (lf 1122313) (lf 12819243183) (lf 1744981) (lf 3309867)) (node (lf 99516339626131) (lf 8254890043) (lf 121510330736797) (lf 15771762704)) (node (lf 8117414157133615890572) (lf 141300197728417) (lf 16712016101) (lf 12080472116)) (node (lf 15503532199) (lf 1679555) (lf 17181909208) (lf 15503532199))) (node (node (lf 10268844169) (lf 106114751783081) (lf 51682885648406) (lf 3293509)) (node (lf 7822230220957885309060) (lf 35738221977629) (lf 122610177982670) (lf 136349643374616)) (node (lf 532513) (lf 1613893) (lf 1958123) (lf 14362001475)) (node (lf 97318121824421) (lf 7315628109) (lf 1153060608667254972) (lf 97318121824421))))) (node (node (node (node (lf 155653) (lf 792726454291169416) (lf 15906480325) (lf 140754267521246)) (node (lf 9887797121270329483268) (lf 97318390276241) (lf 122610110881943) (lf 3342663)) (node (lf 5838675991) (lf 106115557187765) (lf 51683221176352) (lf 105563585773596)) (node (lf 4362346525) (lf 14295867589) (lf 16980484325) (lf 15436636262))) (node (node (lf 4630683653) (lf 1925293) (lf 16040730831) (lf 3195139)) (node (lf 1543675923) (lf 1532083) (lf 16711884953) (lf 3162467)) (node (lf 17593863946260) (lf 7084401006900703232156) (lf 1062977070778040516) (lf 14227767331)) (node (lf 55528357437477) (lf 15503843527) (lf 16040911055) (lf 125358687682646))) (node (node (lf 2617434119) (lf 15906218125) (lf 6107603027) (lf 3244315)) (node (lf 46731190542357) (lf 846776247694688404) (lf 1810525) (lf 3342715)) (node (lf 6107144219) (lf 35738356162593) (lf 1071983720075411622) (lf 11275165736)) (node (lf 810742502202318980) (lf 1044949476048404616) (lf 67076786634802) (lf 16644923512))) (node (node (lf 9739988966106397196292) (lf 16040452263) (lf 50583239802900) (lf 3277107)) (node (lf 117108525703317) (lf 12819341499) (lf 1135028616763637916) (lf 92369177608216)) (node (lf 423372451980984334) (lf 1153027620231053472) (lf 15638241449) (lf 13087801408)) (node (lf 1035923583082487942) (lf 1925327) (lf 2072827) (lf 1035923583082487942)))) (node (node (node (lf 1204357) (lf 1044931881915957384) (lf 1695823) (lf 137454927200446)) (node (lf 95118293082253) (lf 12953460905) (lf 972895731106496662) (lf 3260747)) (node (lf 10268893331) (lf 139100906021045) (lf 6913040483) (lf 117658213859356)) (node (lf 88521223381137) (lf 15369543813) (lf 16980484269) (lf 1925315))) (node (node (lf 13221568645) (lf 3288703013) (lf 16040845519) (lf 3293443)) (node (lf 12013707411) (lf 33538661834773) (lf 8255152219) (lf 3309933)) (node (lf 84122774184073) (lf 1564735) (lf 1062977070777794724) (lf 876579)) (node (lf 55528894341157) (lf 15503777927) (lf 17248919761) (lf 136353804124246))) (node (node (lf 11208302727) (lf 3288719375) (lf 14430150867) (lf 3211559)) (node (lf 46732801187861) (lf 12752142486) (lf 6241820701) (lf 98965710602256)) (node (lf 1286173) (lf 292768064666468384) (lf 66527500754985) (lf 105565196386356)) (node (lf 56628003282983) (lf 647245) (lf 1859795) (lf 56628003282983))) (node (node (lf 10268778631) (lf 35737416622121) (lf 990910679573217476) (lf 3277117)) (node (lf 99516339626117) (lf 12819325083) (lf 778331) (lf 13087473688)) (node (lf 2214830097) (lf 581699) (lf 16712016041) (lf 126456722931776)) (node (lf 26940786663433) (lf 1679437) (lf 2056379) (lf 26940786663433)))) (node (node (node (lf 1597587) (lf 876589) (lf 5436465167) (lf 17249018049)) (node (lf 9961593105863934074886) (lf 1466419) (lf 136903762043093) (lf 3211601)) (node (lf 14429659287) (lf 139101174472885) (lf 1876069) (lf 15771861020)) (node (lf 88521156264080) (lf 125908377182341) (lf 1957999) (lf 2064579))) (node (node (lf 13221666949) (lf 7315365933) (lf 1712335) (lf 3326217)) (node (lf 7748434236364146507923) (lf 32988906012692) (lf 14967087323) (lf 3285391)) (node (lf 119307280507017) (lf 12953575611) (lf 4058752127208773959718) (lf 98967321215016)) (node (lf 95119098552453) (lf 14564253893) (lf 1071986469257216176) (lf 15772450916))) (node (node (lf 11208417415) (lf 7449600047) (lf 14430134419) (lf 3162411)) (node (lf 86321931657363) (lf 4228358203) (lf 121510733455517) (lf 117657408552976)) (node (lf 3394471143134332141580) (lf 106115691421857) (lf 16712016103) (lf 117659824472116)) (node (lf 11745435815) (lf 876623) (lf 2039929) (lf 11745435815))) (node (node (lf 92919001325701) (lf 26941055115281) (lf 990910679573102740) (lf 3195205)) (node (lf 6641530511650192507012) (lf 35738222026805) (lf 6376087639) (lf 126454038577176)) (node (lf 270361) (lf 1630403) (lf 876643) (lf 16913006656)) (node (lf 468396903785332744) (lf 5436448781) (lf 1153060609606910140) (lf 468396903785332744)))) (node (node (node (lf 2483101701) (lf 876603) (lf 7449862223) (lf 17249050817)) (node (lf 6493974569610265067656) (lf 11289668610479358230546) (lf 136903762043033) (lf 3244381)) (node (lf 1253401) (lf 103915996946589) (lf 486445941139456036) (lf 12080021539)) (node (lf 417827) (lf 56630687883271) (lf 16040911023) (lf 14227955796))) (node (node (lf 1543577607) (lf 12684992677) (lf 14027432081) (lf 3178773)) (node (lf 46730922074131) (lf 103915996881045) (lf 14967070931) (lf 3187075)) (node (lf 972865490711134356) (lf 1564859) (lf 1071984270166999238) (lf 116559507521576)) (node (lf 125905424130181) (lf 14027366537) (lf 1007667) (lf 15772467302))) (node (node (lf 13745036271623) (lf 11879702671) (lf 51132995625029) (lf 3326251)) (node (lf 117108525670547) (lf 4228341811) (lf 139103053717661) (lf 136349106503696)) (node (lf 6375858209) (lf 869299194305052832) (lf 1908965) (lf 15772057652)) (node (lf 127004935774343) (lf 1794253) (lf 16712007896) (lf 127004935774343))) (node (node (lf 11342585993) (lf 11879702697) (lf 47834259308566) (lf 3342661)) (node (lf 1237015) (lf 35738221912093) (lf 6376104017) (lf 16912678936)) (node (lf 18143888220177) (lf 55531042086981) (lf 1925347) (lf 14362894422)) (node (lf 92919941079177) (lf 14027432133) (lf 17249034431) (lf 92919941079177))))) (node (node (node (node (lf 548883) (lf 1044931881915957412) (lf 13758931085) (lf 140754267521214)) (node (lf 9887797121271134789636) (lf 11879686313) (lf 122609976533143) (lf 3162443)) (node (lf 47830433718279) (lf 106115557187741) (lf 6308986912) (lf 10469531676)) (node (lf 2214797329) (lf 15369609413) (lf 15906676941) (lf 876611))) (node (node (lf 4630814725) (lf 1532079) (lf 14966972615) (lf 3227907)) (node (lf 3422724115) (lf 1466515) (lf 1117012018962530456) (lf 3309923)) (node (lf 17593863946248) (lf 9298023808194401697948) (lf 1062977070778040484) (lf 14362001443)) (node (lf 29139809902597) (lf 13893165191) (lf 16040911023) (lf 126458199326806))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 5704933395) (lf 3293467)) (node (lf 29138736029701) (lf 103366241058964) (lf 6241869909) (lf 83572547584016)) (node (lf 10404369013426366930962) (lf 35738221944865) (lf 1908841) (lf 15771959336)) (node (lf 1026915284316102788) (lf 1044953874094915720) (lf 2056419) (lf 2064491))) (node (node (lf 9740061023700435124228) (lf 16040583343) (lf 46734747664404) (lf 3309875)) (node (lf 99516071190661) (lf 12685107379) (lf 1135028616360984732) (lf 98966247473176)) (node (lf 423372451980951566) (lf 1153027620096835744) (lf 2040041) (lf 116561118134336)) (node (lf 1384489) (lf 1794243) (lf 16980599003) (lf 1384489)))) (node (node (node (lf 1597573) (lf 1044931881915941000) (lf 5436465223) (lf 2105597)) (node (lf 112711552868493) (lf 11879653521) (lf 999917878962077846) (lf 3293515)) (node (lf 118207768879251) (lf 139100906021021) (lf 106993846205060452603936802) (lf 125354795368476)) (node (lf 106113677893785) (lf 125908377247941) (lf 15906480301) (lf 16643981379))) (node (node (lf 10000375941) (lf 4094042157) (lf 1712209) (lf 3326211)) (node (lf 14161191059) (lf 29140480991253) (lf 6241869851) (lf 3342701)) (node (lf 119307280507029) (lf 4362592315) (lf 1892455) (lf 1925155)) (node (lf 55528894275589) (lf 127008023109831) (lf 15906513073) (lf 16913186902))) (node (node (lf 13355786375) (lf 7449485359) (lf 14698586323) (lf 3227943)) (node (lf 46732801122309) (lf 11946737814) (lf 6241755165) (lf 9664225296)) (node (lf 51129237020685) (lf 35738289045536) (lf 66527500738601) (lf 12080144436)) (node (lf 56627600613383) (lf 630851) (lf 1859763) (lf 56627600613383))) (node (node (lf 11342520455) (lf 26941189333009) (lf 990910679573217428) (lf 3326269)) (node (lf 117108525670533) (lf 16845889723) (lf 6376054863) (lf 116558433779736)) (node (lf 4362346525) (lf 680003) (lf 1925227) (lf 12885778496)) (node (lf 26940786647049) (lf 5436448837) (lf 141304224522429) (lf 26940786647049)))) (node (node (node (lf 106662426886276) (lf 483375) (lf 6375989319) (lf 2105537)) (node (lf 113261375774854) (lf 3959857203) (lf 119311441764505) (lf 3244369)) (node (lf 14429642899) (lf 106115557073053) (lf 55531981545509) (lf 136349911810076)) (node (lf 105563922071696) (lf 8412670172895966150788) (lf 1648378493627121710) (lf 117661971955796))) (node (node (lf 13221798021) (lf 11879686309) (lf 14027448465) (lf 3195149)) (node (lf 1220629) (lf 29140413874196) (lf 14832853203) (lf 3309935)) (node (lf 88520954912905) (lf 12953575599) (lf 468430992672604198) (lf 105564391079976)) (node (lf 125905692598437) (lf 15637995717) (lf 1153052362329948336) (lf 136354743648356))) (node (node (lf 13355901063) (lf 7449468943) (lf 14698569875) (lf 3244331)) (node (lf 99516071190675) (lf 4094124083) (lf 139103053766813) (lf 125353990062096)) (node (lf 3394471143134332092428) (lf 141300197744817) (lf 1908967) (lf 125356405981236)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 140754200363224) (lf 96218610196615))) (node (node (lf 10268778629) (lf 35737416572945) (lf 1761367) (lf 3227973)) (node (lf 7822122132367603810436) (lf 35738222026781) (lf 14967070935) (lf 10201423896)) (node (lf 4362346513) (lf 1728707) (lf 1007723) (lf 14227767363)) (node (lf 468400752277372936) (lf 6241755205) (lf 1153060609606779068) (lf 468400752277372936)))) (node (node (node (lf 4630585349) (lf 10994736881380318609442) (lf 6375989263) (lf 17249018049)) (node (lf 7674566190327676371080) (lf 1482931) (lf 16711885013) (lf 3277149)) (node (lf 18143619768341) (lf 139100905971885) (lf 468429893160960036) (lf 12885426211)) (node (lf 811043) (lf 12027664488512300269574) (lf 1958095) (lf 15772319828))) (node (node (lf 2617319431) (lf 11611185293) (lf 1712273) (lf 3195157)) (node (lf 46732801122323) (lf 103366241173668) (lf 16846151899) (lf 3219847)) (node (lf 972861642219094152) (lf 1564847) (lf 1071984270166999206) (lf 117659019165736)) (node (lf 99517413499013) (lf 14564237449) (lf 811091) (lf 136354877866086))) (node (node (lf 22541666164743) (lf 16040468655) (lf 46734814781461) (lf 3211569)) (node (lf 117110136283283) (lf 8254906427) (lf 139103053652125) (lf 16912613392)) (node (lf 6375563287) (lf 1153027620231151792) (lf 15638241449) (lf 136351522422836)) (node (lf 11745419399) (lf 1925325) (lf 140754200363224) (lf 11745419399))) (node (node (lf 11342651529) (lf 12953460911) (lf 51682885550102) (lf 3211591)) (node (lf 1677910035) (lf 33538661785629) (lf 6376103969) (lf 10469269532)) (node (lf 35736342732825) (lf 55531042021381) (lf 2056427) (lf 15301640259)) (node (lf 128104447402149) (lf 14832771277) (lf 17248936127) (lf 128104447402149))))) (node (node (node (node (lf 9518817198302440767492) (lf 8560081976655523119240) (lf 15906611405) (lf 140754267390142)) (node (lf 86321394720901) (lf 12953460909) (lf 999917878962176198) (lf 3195211)) (node (lf 5838659591) (lf 139101174472891) (lf 6308888608) (lf 13087506460)) (node (lf 4362346521) (lf 15369674949) (lf 15906676909) (lf 1925187))) (node (node (lf 10000343173) (lf 128655344124076) (lf 16040714439) (lf 3252619)) (node (lf 3422740499) (lf 12550824083) (lf 6376104027) (lf 3178861)) (node (lf 17593863929864) (lf 9298023808194401632412) (lf 1044961022799544484) (lf 15301640227)) (node (lf 55528894308389) (lf 15503909063) (lf 17248936173) (lf 14362173526))) (node (node (lf 4765048839) (lf 3288719399) (lf 6107619411) (lf 3227941)) (node (lf 46730922074117) (lf 12819161239) (lf 6241869853) (lf 85771570872336)) (node (lf 120407060603027) (lf 35738289143856) (lf 66527500755045) (lf 136350717116456)) (node (lf 1026919682631049348) (lf 1044953874766020744) (lf 2056403) (lf 2064619))) (node (node (lf 84122371432583) (lf 8781505959783715618958) (lf 50583239688212) (lf 3178813)) (node (lf 117108257235077) (lf 12685107355) (lf 1826911) (lf 105563317338136)) (node (lf 1318945) (lf 1597507) (lf 16712016041) (lf 117660629778496)) (node (lf 26940786663461) (lf 1925339) (lf 16980598971) (lf 26940786663461)))) (node (node (node (lf 1204359) (lf 385069) (lf 6376005711) (lf 17249050817)) (node (lf 112711552835717) (lf 12953460881) (lf 999917328870719638) (lf 3342667)) (node (lf 10268893319) (lf 106115557138605) (lf 15504023779) (lf 126454307012636)) (node (lf 106113677893777) (lf 117111747289221) (lf 139104127590573) (lf 16644595832))) (node (node (lf 11074117765) (lf 7315267629) (lf 5436465169) (lf 3350935)) (node (lf 10403111059) (lf 33538661720085) (lf 8255168603) (lf 3211631)) (node (lf 88520954929289) (lf 4362592303) (lf 495453140528414790) (lf 16643981347)) (node (lf 88253503491431971867082756) (lf 8486466157489704943750) (lf 1153052362330144976) (lf 126459138850916))) (node (node (lf 11208351879) (lf 4228243495) (lf 14295916691) (lf 3309863)) (node (lf 83417800140907063963435012) (lf 12752044182) (lf 12839352759550854397980) (lf 13087408144)) (node (lf 51131384569877) (lf 35738154827808) (lf 15638257893) (lf 13087703092)) (node (lf 10846892702916925472774) (lf 876621) (lf 1728691) (lf 10846892702916925472774))) (node (node (lf 84122371432581) (lf 35737416622097) (lf 972894631594852500) (lf 3350935)) (node (lf 117110136348821) (lf 9224227824150620029082) (lf 778327) (lf 117657945423896)) (node (lf 270365) (lf 811075) (lf 893035) (lf 15772155968)) (node (lf 216195324652584968) (lf 6241787981) (lf 139104127525053) (lf 216195324652584968)))) (node (node (node (lf 1089541) (lf 876591) (lf 7449731143) (lf 17249050873)) (node (lf 44533509398537) (lf 3557187603) (lf 16711885015) (lf 3293521)) (node (lf 14429642887) (lf 139101174472877) (lf 59930162274341) (lf 16912711708)) (node (lf 303139) (lf 1630279) (lf 1958119) (lf 125358553464916))) (node (node (lf 1105927) (lf 12685025453) (lf 1712333) (lf 3326221)) (node (lf 15944596496403) (lf 270245118056103956) (lf 16846135515) (lf 3342703)) (node (lf 720660063086346376) (lf 1581247) (lf 495453140528185382) (lf 11274838056)) (node (lf 99517145063557) (lf 13356277897) (lf 1153052362061512880) (lf 16913301604))) (node (node (lf 13356032135) (lf 11879702695) (lf 8043744303020015894674) (lf 3260715)) (node (lf 117108257235091) (lf 4094124059) (lf 139103053717709) (lf 126453501706256)) (node (lf 121508719763613) (lf 106115557105825) (lf 15638257833) (lf 126455917625396)) (node (lf 11342766215) (lf 1695949) (lf 17181909224) (lf 11342766215))) (node (node (lf 11342520453) (lf 11215908654132681342992) (lf 51682885648454) (lf 3260741)) (node (lf 7822230220957885309074) (lf 35738221977645) (lf 14967038159) (lf 15771828248)) (node (lf 270353) (lf 1859779) (lf 1941739) (lf 14228676692)) (node (lf 468400752277356552) (lf 7315497029) (lf 1139548160517701820) (lf 468400752277356552)))) (node (node (node (lf 1409392645) (lf 1433773) (lf 14027448519) (lf 3162371)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 14564368537) (lf 3293533)) (node (lf 144128933447761928) (lf 139100905971869) (lf 486445941139210276) (lf 548899)) (node (lf 1351717) (lf 12027736546106338197510) (lf 1958063) (lf 136353669906516))) (node (node (lf 4764803079) (lf 15906218149) (lf 1728595) (lf 3277077)) (node (lf 15944596496389) (lf 103366241173652) (lf 14967070875) (lf 3277179)) (node (lf 972865490711134344) (lf 1581121) (lf 1044962122311188646) (lf 125355600674856)) (node (lf 125906229502117) (lf 1044953874766020804) (lf 811059) (lf 16913317990))) (node (node (lf 22541666164741) (lf 12819226791) (lf 51132995510293) (lf 3244337)) (node (lf 86321931657349) (lf 3959840795) (lf 995415378645057692) (lf 85772107743256)) (node (lf 6375858199) (lf 1153027620231151776) (lf 16712016101) (lf 16912908340)) (node (lf 15503581351) (lf 1695939) (lf 8255135803) (lf 15503581351))) (node (node (lf 1155085) (lf 11879702673) (lf 119311441748119) (lf 3227975)) (node (lf 47830433718291) (lf 11658630518499585654812) (lf 6376005665) (lf 92369446043676)) (node (lf 2214830105) (lf 11953868503918561476612) (lf 1941613) (lf 15302418532)) (node (lf 97318121808009) (lf 15906513101) (lf 17248805055) (lf 97318121808009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da2f0c5750bc1 0x48a3e5c39909da 0xa7416547cd8192 0x1f4622084788f9f) (w 0xcce1998339044d 0xaca23ec4ef08f9 0xc4415f47d38192 0x1f5e27b84868fab)) (q (w 0x11e23ecc5cd0a79 0x178c2f847db8b82 0x1f7e22084628fbb 0x1f86078838908dd) (w 0x40c23e47e38b8e 0x1d7c2c1875488fb 0x1f9e285852e8fcb 0x1fa63b8849d0ec9))) (q (q (w 0x1fae251849f0f3d 0x1fac37c849d0dd9 0x178c30785f48fd7 0x1fbe074846c8fdb) (w 0x1f723f8c5650bb9 0x1dcc3b487f38b06 0x1fde18987ec8feb 0x148a378c5630de1)) (q (w 0x127c3b247f98b06 0x1ff62b185228ff7 0x11aa3ffc3a70915 0x178c2f948018706) (w 0x20160d882269007 0x11ca403c281044d 0xa2c1b248098706 0x20362c185f89017)))) (q (q (q (w 0xf5432c86a10d19 0x167c113480f843a 0xb32409c5791023 0xa8415f481583ae) (w 0xa2c1ae481781ba 0x206e1d480149033 0x16c240ec1b10589 0xcac165481f8b3e)) (q (w 0x874317865a9043 0x208e19b82ca8cb7 0xb2a412c1d7059d 0x16fc28e4827854a) (w 0x20ae18f85f49053 0xcec19e858b044d 0x190635c8640905b 0xafa417c4db08d9))) (q (q (w 0xfec1e34831853a 0x8d411343fb878a 0x1e3e3c780149067 0x20d626e85890bf1) (w 0x20de24c84a30f55 0xe0c26c80db08e5 0x20ae2f1882a9073 0xafa41dc2a50029)) (q (w 0x74c167483d863e 0x210619d8226907f 0x17e240dc3731035 0x110423248438afe) (w 0x211e2e782cc908b 0x1192424c5e50981 0x196410e484b8b82 0xeac41d82cc8cb3))))) (q (q (q (q (w 0x51c260483b83b2 0xa14106414788aa 0xa040d8820c8983 0x162c14285b8909b) (w 0x6340708140909f 0x20f614e883c90a3 0x214e2b4828b0415 0x21560c6831906c9)) (q (w 0x202242bc4b70ba1 0x1e409c485989b2 0x10b402c83c890b7 0x217e06f814090bb) (w 0xf22430c3870a4d 0x21961c18863886e 0xaca433c49d0bb5 0x13bc23b48698b82))) (q (q (w 0x21b60bc850490d7 0x1892437c5e30c05 0x1c32a88718d72 0xc2c18e822690e7) (w 0x1c438868890eb 0x2014160487187aa 0x21de35c8688900b 0x89a43cc29d0581)) (q (w 0x1472186c30d0642 0x18bc316487b834e 0x18be15080b28c5b 0x21f623085bd0a31) (w 0x7c243fc2a30ba1 0xa8c1134881834e 0x2216075883c9107 0x118a443c5e50ba1)))) (q (q (q (w 0xad2444c4cb0196 0xcc41af488b833e 0x107c2c683e8911b 0x16361b985b70b62) (w 0x223e2db82390b5d 0xd3a448c5eb044d 0x3ec092489384d2 0x225e0618700912b)) (q (w 0x1a44cc42d0a11 0x118a312c6270c4a 0x95c1ae46278b82 0x189c15a489b84be) (w 0x16dc1ff85908c4f 0x3ec091489d8b62 0x228605a8466913f 0x1742451c29d0579))) (q (q (w 0x21cc10e42ed85da 0x22960df88a290e7 0xf5232ac6550439 0xc0c11346898d12) (w 0xc6c1848226914f 0x22a63b787030613 0x15f42e482e91009 0x201602c812685d3)) (q (w 0xad2455c3fd0b5d 0xc415f48ad9096 0x22c611d82be915f 0x225a459c0c90569) (w 0x163c29248978192 0x22de30b85d6916b 0x22e60c3817f0e05 0x187e310861f000d)))))) (q (q (q (q (q (w 0x1742310c4cb08c5 0x132c3ef48bb8162 0x22fe0818122917b 0x22fa460c4cb0a09) (w 0xcdc30248c382e6 0x22462be8890918b 0x231e0cb819b1165 0xbba464c4e70a09)) (q (w 0x2d409148cb8546 0x233e2f18604919b 0x149a468c167117d 0x31409348d38726) (w 0x235614982ca818b 0xae246bc39308e5 0x57c1a448d9834e 0x113c15285d091b7))) (q (q (w 0x237e0ec873491bb 0x27245ec0cb1179 0x12842ed406f80de 0x238e25185da91c3) (w 0x1412472c0cb0565 0x59c28248e782de 0x23ae225848891d3 0x1ba476c4ef10d9)) (q (w 0x9d41a7406f810e 0x229e18788a6810f 0x1412477c23b064d 0x88419448f189de) (w 0x112c2374325864a 0x23ce2df851a8653 0xffc2d848f5856a 0x98404a48f78b6e)))) (q (q (q (w 0x23ee2b285da91f3 0xaf247ec5590bad 0x8e42f985c9046a 0x240613e836291ff) (w 0x240e00580090231 0x228a482c5a5044d 0x241e14e88af915e 0x242608a84530915)) (q (w 0x229a485c1150f1d 0x89a486c3130f8e 0x89a182c305062a 0x1af4339490f850e) (w 0x176a488c6930ce7 0x71415e49138abe 0xb32110c221053e 0x14f248ac05500ae))) (q (q (w 0x97c0f149178a1e 0x173c42382cb1233 0x24760e485309237 0xb3416589151231) (w 0xb0248cc1130916 0x247e07281410052 0xd8c1b283350609 0x89c182888c9243)) (q (w 0x2236490828704fa 0x217a491c27d114d 0x3ec166485f80ea 0xb8c47749258392) (w 0x243a477c2c1057e 0xd7c1b28331066a 0x243e0ef82c88663 0x17ca493c3370591))))) (q (q (q (q (w 0x96441949298b06 0x24ae026853e9067 0xafc162829f1065 0x3a4237492d86ca) (w 0x24c62cb8602925f 0x14fa316c62d000d 0x229a499c50f0a9e 0x24d61b28363066a)) (q (w 0xc9a420c33d1081 0x7041604937844a 0x24ee2c986049273 0x181449ec2630591) (w 0xb3249fc5e3067a 0x250614e87cf04be 0x14c24a1c5e7044e 0x22c416049458a16))) (q (q (w 0x251e42087ce9163 0x1f3a4a4c50b0a69 0x24fc43a494b866e 0x2244302494d853a) (w 0x25461c381c4929f 0xb224a9c2c108de 0xcd4480495580a6 0x240618b8307044e)) (q (w 0x255e18b8307044d 0x14ea4acc5c90c09 0xac237495b8a1e 0x181c2cf889092bb) (w 0x21dc33a495f8c12 0xcc243bc38107aa 0x17ca198c9351246 0xafc49685c90aee)))) (q (q (q (w 0x712491c31306be 0x23e2017c02f047a 0xdcc1d7423d809e 0x14461bb8510875f) (w 0xe5222bc37508ad 0x15dc2c8439586e2 0x1f5607087d48b23 0x73a2c0c56f0b01)) (q (w 0x6640e841cf8332 0xa6e0cd829a83a3 0xe721c0c3690701 0xdac1cf439d86d6) (w 0x6be0cb81ae873f 0xdfa2cac5710b29 0x15cc286437f86d2 0x1be0c5806e8a1b))) (q (q (w 0x163247cc31d11fd 0xdcc41d42238446 0x18ae31580068b1b 0x1a311c623000d) (w 0x194c10e40078c52 0x87632b821c8c53 0xa6a329c6630535 0x1a141ea429b8cca)) (q (w 0x198e34383d48caf 0xf52332c68b07a9 0x1a3c1ea46858d1a 0x1a1e352850c87ab) (w 0x1782286c6a30a19 0x1b0c2f0468b8d7e 0x178636085e08d1b 0x18a2324c6bb0c91))))))) (q (q (q (q (q (q (w 0x1aec32b46298d76 0x143635d850c8caf 0x18f231ac6bd0c69 0x1af4334463d8d7a) (w 0x1a3e35e86a88cd3 0x198a311c6bd0c45 0x1ae432346638d7a 0x193635c864c8c8f)) (q (w 0x19fa33ac6b90ce9 0x1acc33b467f8d72 0x1e35980068cef 0x199210ec6b30439) (w 0x1a8431c46658d66 0x191635086448c73 0x1a0233cc6a10cf1 0x1a8434b46818d42))) (q (q (w 0x1a7e350869e8d2f 0x1a12315c6a10c55 0x19bc32846858d42 0x18ce33786328ca3) (w 0x18da336c66f0cd9 0x19bc33046378cde 0x19be3c580148cc3 0x521efc3df0029)) (q (w 0xdc400a437586ea 0x1a86390801486e3 0x52351c7890029 0xdcc00a436786ce) (w 0xdde1bb801486e7 0x521ecc3d90029 0x1ce400a43e587ca 0x1aa63bf80148d4b)))) (q (q (q (w 0x52359c7770029 0x1e4c00a46b98ec6 0x1af63bd80148d77 0x5235fc7830029) (w 0x1d3c00a46c18dd6 0x1b3e36780148d87 0xfa200ac7070029 0x341f440138026)) (q (w 0x4600883e8801b 0x14321f4c19d0d0d 0x69c47a450d833a 0x43c08586b88d0f) (w 0x1c1e0d3851e8dd7 0x1c860d388290561 0x21ca39cc2f90e2d 0xf223a7c297052a))) (q (q (w 0x7123b1c55b070e 0x1dde16088b10052 0x3400880130f1d 0x42c1b8477b8f86) (w 0x42c3c7477f821e 0xc9c15f4783821e 0x1e262e485eb1162 0xd3a3c5c8410595)) (q (w 0xfdc407479385f2 0x146c28e856f045e 0x1dfc1b983c49053 0xb0241dc10b021e) (w 0x23fe14e88f5836e 0x24b642381d706e9 0x824164833b1065 0x165c2ab87d90416))))) (q (q (q (q (w 0x24041af493583b2 0xa7c01882bc9203 0x96411382218442 0x248c1b2835f11f2) (w 0xb14017815886bf 0x1114221887082b3 0x25860cf851c91f3 0x118405a85bd058a)) (q (w 0x212c159496388ce 0x72c0e688729097 0x25962f1860690e7 0x7121afc31306bd) (w 0xaf415f8031047e 0x259e2fc85f50b92 0x88614f8221057d 0x141214fc0bf024d))) (q (q (w 0x65c0f8496989d6 0x2494091496b8332 0x15fc401492583e2 0xda41b7877d0a32) (w 0x25a6262896892db 0x2ec4b7c0fd0245 0x25ce261850492e3 0x10ac4bac4f50ef5)) (q (w 0xb0a4bbc8cf12ca 0x25ee05a8979833e 0x119428e897d853a 0xdb41b4836f0efa) (w 0x26062f385f492ff 0x876180821d0cd5 0xdc231fc0070c7d 0xdfa335c3a901ba)))) (q (q (q (w 0x260e28c851b0352 0xafc0cf80b51249 0x11b2492c29d1146 0x261e07789858922) (w 0x17d24c4c0f10d71 0x178c4018977080e 0x1f5e1d087d692ef 0x11b2400c4d71001)) (q (w 0x2dc315498b81e2 0x4400986b8931b 0x183c4b2498f801a 0x264e26184629323) (w 0x40409249958bee 0x146c393499780ba 0x1c0a4ccc197033a 0xdfa4cdc44b130e))) (q (q (w 0x26760fb851f00be 0x1182485c1171215 0x200a4cfc36d06d2 0x10c30f49a18c1e) (w 0x145c09281f30332 0x118403080c70176 0x1a5c221843108c6 0x160435386ab0cae)) (q (w 0x142428283f1081e 0x8bc0b9856f133e 0x268e2c985b48a2f 0x2696109821704ed) (w 0x19844d289690cad 0xcfc21886910d32 0x21c60808870934f 0x26842c5833312c9)))))) (q (q (q (q (q (w 0x49c05a883c9353 0x103c1bd89a700c2 0x26ae05a8126934f 0xa740cf81ed0586) (w 0x85c2b98829135b 0x26be34986630436 0x10c0f9829d12f1 0x2d405d83d50c5a)) (q (w 0x9d409381250eda 0x25e64d7843100c2 0x7ca4d8c29d0585 0x26ce02e81250086) (w 0xc7c4d3896912f1 0xdf41bd8999133e 0x1414207851710fa 0x26ba4d3c1730a12))) (q (q (w 0x26a24d7c31312d2 0x49c06187130c36 0xc4c4d7843100c2 0x5524d7c40f09ce) (w 0x84c38880830186 0x10c434986350cc6 0x49c06187028107 0x20a31ac06104ea)) (q (w 0x18d44cf897905e2 0x103c4d389af12d2 0x267c0b985090a0a 0x21f41be837b1332) (w 0x25a433140838a2e 0x25e63e286358d26 0x4944d3c0fb1295 0x25e42188061135f)))) (q (q (q (w 0x18d42184979881e 0x25e43b982750c6b 0x5cc2848505081e 0x21f41bd80830f8a) (w 0x1972041c99f0a2e 0x145e13b85810d1e 0x197632b86a70b01 0x19724bcc05f03e5)) (q (w 0x26d6117865d8ade 0x1a424dbc0230a3d 0x260a4dcc4310cae 0x1a4c339866306de) (w 0x19844d249bb8862 0x198621889bb0d32 0x16024d2c3a7090d 0x13ac33049bd845e))) (q (q (w 0x10c4349868f137a 0x147a330c33f081e 0x19841f683f1135a 0x18b433d46618626) (w 0x26b61b4802306fe 0x18409380b51061 0x142428283130cc2 0x26ec2b989828cc3)) (q (w 0x1a4c339868f137a 0x124424449bf8862 0x183443749c18896 0x103c27589be9387) (w 0xbc446d8764937f 0x2d407d82c31382 0x7b40938125053a 0xfb41f8851f033e))))) (q (q (q (q (w 0x49a46dc4e7137e 0x3ec4e049bf8046 0x18413a81250eca 0x1424041866111b6) (w 0x19860b9850509ce 0x144246dc5730a35 0x21bc14e85d10b2e 0x271622585e30c1a)) (q (w 0x27124e3c60d12c9 0x21d24e2c7650ede 0x257a4e4c57904c6 0x185419b835d061e) (w 0x45c08a86ba9397 0x12444e087e1139b 0x1e8427389cf8896 0x20c0b985050cc2))) (q (q (w 0x6640cb81f28107 0x1a5e34b84308cc3 0x1e042bf85970b69 0x1d8429985190c2a) (w 0x14ce1b5836906de 0x342488c9110861 0x11429a463f8c7e 0x934123894493a3)) (q (w 0x17c0638126849b 0x2756285851a93a7 0x118c233837b11f1 0xc4c4d449d7933e) (w 0x26a639687310e3a 0x105620a841b0a5d 0x18b220dc05f137d 0x6a409381250146)))) (q (q (q (w 0x27143b949bf83da 0xc4c1888716938b 0x276e189883093b3 0xdfa4e8c04313a1) (w 0x142c28c49dd87da 0x26de0d489b693bf 0x1ab430f89bf12f1 0x3f431149798d4e)) (q (w 0x1d84189896c937f 0xc4c451496d8f22 0x278e14e82cc93c3 0x146c10883f90cb9) (w 0xfe428f49e59052 0x2dc26749e787ea 0x189434e89e98176 0x1d82332c6890cca))) (q (q (w 0x145a34ec7910c36 0x112c4c24517845e 0x2160a6808493d7 0x5364c1845f0a31) (w 0x1ab24c1c3f91369 0x15bc4de89ed8cb6 0x131426380d093df 0x27c64f587a081a3)) (q (w 0x107431b80850131 0x26f44da85170d5a 0x1db2042c4a707f2 0x18fa1fcc7c50fee) (w 0x28c26484cd0202 0x18dc27888708c6f 0x6a409281270146 0x130c1fc82a903da)))))))) (q (q (q (q (q (q (q (w 0x21c24f9c4a709fa 0x28c2538983136e 0x145c00f809890e3 0x117c4d6401f810a) (w 0x147c117801e810b 0x28c438841d010a 0x7e4f38125024e 0xf54332896f0c59)) (q (w 0x17c2788099894e 0x130c1fc801f083b 0x279c27e89b309f6 0x10740f9401f93e6) (w 0x26cc4f3801f048e 0x13f426183f913e6 0x1cc430689a8803f 0x7c34e896c883b))) (q (q (w 0x1dca00fc4e7083a 0x1d9220ec60d0c2a 0x25342fa44fd9336 0x252c3b9876f0bc6) (w 0x92c0b2469d883a 0x225434e41658492 0x20c244ac1ed0986 0x131c27ec4fd13b2)) (q (w 0x13f24b6c4c3098a 0x25b433284c9099a 0x48c02f805d016a 0x133a266c4c3024a) (w 0xdfc05b86750d36 0x147a267c45f010a 0xf4426781650a2e 0x17c02e80610796)))) (q (q (q (w 0xfe40928123099a 0x3ec34e41658986 0x7c44a84c302ca 0x1c7200fc08302e6) (w 0x1d820b2c7310fee 0x59400f87910fee 0x21200fc0830986 0x260c2b98519132e)) (q (w 0x49409380a310e2 0x10f42d94085894e 0x15541d3853a82cb 0x142c4e843f98b2e) (w 0x20c2788084899b 0x21600f818703da 0x26f433185730299 0x18f4339868f01a2))) (q (q (w 0x11c2068c4310d26 0xaa4068414d8896 0x49c05181a904ea 0x13f60c381ed024a) (w 0xcb41a482d702c5 0x145e4cb86250caa 0x141c27e83d30826 0x9c41358083010a)) (q (w 0x49409380a30352 0x18dc00f818703da 0x7b40d48125024e 0x7c0c380830552) (w 0x2642b989e4810b 0x147a04cc9e7094e 0x19cc347837f137a 0x34421880bb0d26))))) (q (q (q (q (w 0x279c4d980990a0e 0x346092805f0246 0x1aac4bc869f13d1 0xf44267851f137a) (w 0x48c02f81eb01a2 0x3464f389b3024a 0x27742b984c50cc5 0x1a3c4de851f0a36)) (q (w 0x279c21886930ce6 0x145a04cc0990a0e 0x13c4283841301fa 0x26cc138809907a6) (w 0x61c13a826b01a2 0x19240e840998552 0x26f428580d18d4e 0x106c0f9851f0a3a))) (q (q (w 0x26cc4f3809900be 0x9ac0c38083010a 0x15fc2f8401f803e 0x2664042c60d0bc6) (w 0x21428c40998e62 0x7c1b4836f0f22 0x7e04184c30132 0x261a041c56f11b5)) (q (w 0x2163ba87050896 0x145c04cc4130a0d 0x61c31683d509e2 0x106e01a837087a7) (w 0x1aa21e9c0fd07a5 0x1f8423683a901ba 0x3ec22584910916 0x48c05a8984894f)))) (q (q (q (w 0x129e26184a70896 0x133e2fc858b0389 0x1744d9897b024d 0x1c9c3d883d289fb) (w 0x145a1e9c9d30efa 0xbc04f809109e2 0x199405d82c3087a 0x4940918059016a)) (q (w 0x1b544e984fd07a6 0x79413a826b04e2 0x1df439387b104d2 0x1c3418f84c50992) (w 0x24614e87b70996 0x278430d8885099d 0x130c0f280910ed2 0x1edc265870d063e))) (q (q (w 0x7c0b984a70f2e 0x1aa424887e08123 0x27042258117022a 0x20b42f943d38f2e) (w 0x178c30682f112ca 0x139c3d9815f0692 0xe52253c1870f6e 0x15541d383c3006a)) (q (w 0xb0c2de85350f5e 0xfac1f6831f08c2 0x1a0c218839d0f6e 0x1894316870d0d2a) (w 0x7ac05a80bb0186 0x494091805900ba 0x1df4393829d094e 0x1164207842d04ea)))))) (q (q (q (q (q (w 0x139c1e9818713a6 0x7ae0c385050a12 0x141427389cb0ed1 0x2440f5817304d2) (w 0x194433d401f803e 0x7da048c99d03a2 0x25ba0f5c1a900be 0x199c3158301016e)) (q (w 0x2421e9c6290cb2 0x8cc0f889e713aa 0x25ac4cb83d30346 0x7ac1a7834d05a6) (w 0xde4248846a8123 0x15cc3cd85190896 0x273c3d043d38ade 0x112c24887fe894f))) (q (q (w 0x145e197834c899f 0x146417d89ed0b01 0xda41b783cd010a 0xaa41e985170122) (w 0xd34169896b0986 0x26fc3254085869e 0x117c09189b303a2 0x8cc0f8851f13aa)) (q (w 0xb4c4b5821d0346 0x170a048c4cb03d6 0x13f430f8123014e 0xa74333845f08b6) (w 0x84c2b983010a32 0xaa4048856f0aea 0x7ac16982f112d6 0x15541e140918996)))) (q (q (q (w 0x178c30685f48347 0x25fc1978090879b 0x2141a7834d05e2 0x19ac2454085803e) (w 0x12443f0846d08d6 0x532048c7650896 0x276c35c87650712 0x5364f88117022a)) (q (w 0x1aea1e9c9890ec9 0x23340a644fd81e2 0x53231bc7cf01f6 0x24408b811507a6) (w 0x243449240918986 0x130c0488637066a 0x1502048c085003e 0x1074415414d8b2e))) (q (q (w 0x130c26587030ee6 0x49c4be81f687a7 0xf4c4ec89248c6f 0x2442658085003e) (w 0x112c0778470810b 0x2160b980848123 0x263a1e9c15f0245 0x189434a463d8ede)) (q (w 0x1844eb84310176 0x21f2324c99f00ba 0xc02335c3ed07e2 0x1db4349834f0cd2) (w 0x1924218821b0426 0xc7c3b9421380c2 0x18dc178834f0e06 0x84e4e982a90426))))) (q (q (q (q (w 0x18431286950861 0x49c222805d0c93 0x19ac10980c308c6 0x267c2848505081e) (w 0x2442109c96b13a6 0x742339c9dd07da 0x1954285868f8c9a 0x7c4041851d049e)) (q (w 0x147c119834d12d6 0x2d433989b1033e 0x57c31b812300c2 0xd3c1a6832d05e2) (w 0x27144cb840f03d6 0x14142738509003e 0x268c2994637810a 0x1474147861503d2))) (q (q (w 0x15fc331836f0d9a 0x19cc21889bb0d26 0x14ce19f842d00c2 0x1a4e2b785730a31) (w 0x147c0cf89e1094d 0x19cc349853307e2 0x7ac27589af00c2 0x1424282840f09ce)) (q (w 0xfc6042801f0c6e 0x129e237840109c5 0xc74275c58b1005 0x21400f82128a3f) (w 0x25c4324421387e2 0x103c4e989af132e 0x267c28485050cd6 0xfc4042801f12d6)))) (q (q (q (w 0x88411340858426 0x2160b980848427 0xd3c17883cd0f6d 0x72416843f1830e) (w 0x18de00983728a67 0x141427389c70f6d 0xd3419583f10986 0x2143b4801f030e)) (q (w 0x1926189892487e3 0x19ce045858b0489 0xfc40b986490f6d 0x123a00fc01f010a) (w 0x21d2042c60b058e 0x18341e688cf04be 0x1ecc0a685970f6e 0x152c3d783a70a8a))) (q (q (w 0x2121f8c01f0a9a 0x14ec2e285cb1192 0xfc4261814d0b2e 0x152c3d783a70a8a) (w 0x7e0b9801f0a9a 0x167c1a4832b119d 0xf34306887505e2 0x2163b387a90f5a)) (q (w 0x19621f8c59f10e9 0x14f2324c26b04e2 0x21234ac59b03be 0xc7c1e64085803e) (w 0x1ea442089648d37 0x1eb4306851f0c1a 0x214261850509ce 0x183428f4085803e))))))) (q (q (q (q (q (q (w 0x130c3fb87ac8d3b 0x272c143895e8d3f 0x139c353c615066e 0x1af234fc69f0a0a) (w 0x1ea4009800d0022 0x1b5619a835c8d57 0x5cc00f869f0109 0x123c2e5853a803f)) (q (w 0x2162aa83a70b2e 0xb1c34fc5c50c15 0x165c0a680850a76 0x22c44a94085874e) (w 0x20ae3f082a101ba 0x20b61d481170915 0x183428f88410c0d 0xfc44bb48718bc6))) (q (q (w 0x183428f8841119e 0x84a1f8c7c90f86 0xfcc0a8421390ea 0x7c1f887aa82a3) (w 0x1854199895e803f 0x9f4199894e87e3 0x150a1f9c615050e 0x15540424543875a)) (q (w 0x15542cb88f6810b 0x18542cb83f310fb 0x124422589a4910b 0x15541d383c6912b) (w 0x10cc21b877a919b 0x24462f385f291b7 0x1892492c40f0a09 0x253e4cb897113a6)))) (q (q (q (w 0x89a4a9c0110835 0x180a143c28704fa 0xcca4b6c5790afa 0xea431b496f8a3e) (w 0x3741b946378742 0x25e622587e092ef 0x25ee1fd83950789 0xefa288c57b0a21)) (q (w 0x11ba015c3c70056 0x125c47d497d81ba 0xf024c2c01f12ff 0x164c4a249878092) (w 0xea408b848c9313 0x265e2cf8604931f 0x266e2c484d70fb9 0x26760778309057d))) (q (q (w 0x7a4c2c9850f59 0x7c4c288b70aca 0x26162b285d6803f 0xd32137c26f0a2d) (w 0x267c3ba4517849a 0x8432381ae9347 0x105620a8506934b 0x14221cec0470739)) (q (w 0x10342974925924a 0x105620a84118822 0x74c4d4c33d0591 0x145e1978516935f) (w 0x15a41d381d90299 0x26ce0e982c89363 0x119a4ddc4f5090d 0x115a4dfc37d018e))))) (q (q (q (q (w 0x126c2ec44578162 0x13941ed84e0938b 0x139624e87f089c3 0xafa4e5c1831181) (w 0x10941d749cf81c2 0x1d4072814093a3 0x27762c185f093b3 0xcdc48049e58bca)) (q (w 0xfce2cb83f29203 0x16e2495c04b1255 0x185c2ec49e78b0a 0x27b6089848893d3) (w 0x255c1ae85a91341 0x17e22d4c8cf0b3e 0x183c48049f18b16 0x27ce30788ce9203))) (q (q (w 0x122a2ecc6190bb1 0x27d60898619908e 0x5024fbc06b06e9 0x25424fcc13b0092) (w 0x19c41c049518712 0x113423849fb8c3e 0xc5618a835a93fb 0x141a1adc5530bad)) (q (w 0x27fe0bc855389de 0x23f2500c43f08f1 0x99449e48fd8c22 0x280e225848a927b) (w 0x255614e89550f9d 0x78a502c42d0b69 0x136c3f64a0780a6 0x8e41ae4a098632)))) (q (q (q (w 0x282e225846a8473 0x157c506c4970bb5 0x283e12b81e28abf 0x24e2452c31b1149) (w 0x3242324a1181d6 0x1742509c36906da 0xcc2364a158a1e 0x159c1064a1788d6)) (q (w 0x286e06081229433 0x132c2334a1d82fe 0x11ca510c0c3143f 0x14ea511c0ed0712) (w 0x153428e4a258746 0x4c0068366944f 0xda40d38a269453 0x8fc0e14a2786de))) (q (q (w 0x28b629787809457 0x4f2517c3190bf1 0x132c4d14a3180fa 0x28ce3ba818d0e0a) (w 0x17d251ac47b0ef1 0x28e63078a378632 0x17da51dc38708dd 0xc5c2f94a3d89b6)) (q (w 0x1224212848a947f 0x11b4200846e9483 0x129e253846c9487 0x1222522c2750699) (w 0xd32523c48700aa 0x14c2454a4982f2 0x173c2f682be9497 0x127c074892f08e6)))))) (q (q (q (q (q (w 0x24be17c82b28bdb 0x200622584911001 0x23a2526c4330791 0x2d451d48e98986) (w 0x29460b88348949f 0x2112529c28b0b71 0xe1c2394a55816a 0x113c2364a5781d2)) (q (w 0x28a60088a2894b3 0x28a2488c5831221 0x9642da4a298f0e 0x29762278a3a94b7) (w 0x150252fc4770ef1 0x35c1b34a61874e 0x299622987fe94c7 0x24a2531c0e714c5))) (q (q (w 0x16da18fc5e3063e 0x108c2d84a678866 0x21742844a698b72 0xe1c1df485d824e) (w 0x29ae1d084330ab6 0xf7a536c1830691 0x127c52b4a6f80d6 0x29c60bc834894af)) (q (w 0xf12505c3871415 0x18dc514890914de 0x287c3ba49098f0e 0x34c06b8a1f8e0a) (w 0xd9c15280b3016a 0x1144244882d097e 0x12fe08983691212 0x12fa484c32b05a1)))) (q (q (q (w 0x1ffc48c44bf90c6 0x1ac1b382a508a6 0x12fe08984bf00fa 0x287a48cc4510911) (w 0x4f405a80df01ce 0x44c1b484bf00ea 0x1b360c586cc897f 0x148a50fc5cb0a45)) (q (w 0x28ae2e585271456 0x29be1b6836b10d5 0x12fe25f8a738ef2 0x4fa52ec0d714b9) (w 0x29de0878a7580d6 0x28d225fc55b097d 0xdac51ac0fb0226 0x153c3c04a7986da))) (q (q (w 0x29f62c3852a94f7 0x178c2c1860d0be1 0x2a0624c8a7294ff 0x125419444bf897e) (w 0x11aa541ca6f0ef2 0x298c026813f11d2 0x122424584e71506 0x1de408984950896)) (q (w 0xcdc16748e994de 0x1f4513873694c7 0x1c1409e883d0e9a 0x119426580b50f22) (w 0x44c1b4836d1346 0x76439b49a38eea 0x289e2a3854d0f02 0x23a44d1c4991345))))) (q (q (q (q (w 0x12fc3be8a6f0ef2 0x126c4f48790897f 0x1de425f878d11d3 0x76416644bf94de) (w 0x2a1607482c09507 0xaca543c3b70279 0x13d452f4a898526 0x139c21584031452)) (q (w 0xdac4b286050be2 0x18342f184bf06da 0x14643be4a5f8f22 0xbc42fb857f0b1e) (w 0xcac42081790692 0xdbc1b4878714be 0x28b228cc7910bc6 0xcac30585930b46))) (q (q (w 0xbe4282834909ce 0x136c51487050306 0x146426184d709a2 0x1e441b7836b0bc6) (w 0x3a445889468a33 0x1e1c28c874d053a 0x28a607489da8a33 0x255c11382391005)) (q (w 0xb2c16782a304c6 0x1d8419b89f30c1e 0x8e63c887870a32 0x14fa28cc4a113d1) (w 0x1e0439b85cd0b1a 0x289c2a3854d059a 0x1e341c383890efa 0x8e42a284bf11c2)))) (q (q (q (w 0x23a4539423994f2 0x163626185f68a7f 0xedc3bc8a550279 0x12fc1b483b3074e) (w 0x165c29d82390eea 0xe2c25f877f0a1e 0xef409b43b7897e 0x1b3225fc4bf0276)) (q (w 0x132c1a6870504ea 0x59c519832b0ec2 0x2d40e484bf059e 0x29e423284610a6a) (w 0xda41b6836b0a96 0x1e3411c877506de 0x2a0409e44bf8a7e 0x28d425f873700fa))) (q (q (w 0xdb41b58465016a 0x1e0411c877506d2 0x6e406a82c08d9b 0xede1db86cc8e0b) (w 0xeda366c2370419 0x12fc53d47818aba 0xede1db87810e6e 0x14fc3c682391345)) (q (w 0x8e653983b70efa 0x14921dbc2dd068d 0x6e443c44bf8b0e 0x1df603883c08a7f) (w 0x4400680130d65 0x9e440347818f3a 0x201e01a81c28f1b 0x238605e80cd0c59))))))))) (q (q (q (q (q (q (q (q (w 0x3400880130d81 0x210446748e98dee 0x90417182269347 0xaca513c5f50be2) (w 0x11444dd474f8e9e 0x110408184789377 0x28ce03c8136945b 0x1f4251ac40d073d)) (q (w 0x1a142f04a5589de 0x29ce30b873094bf 0x25a420683ef14bd 0x170c23b89ff0a0a) (w 0x8640ce819b0882 0x866277872b0e3e 0x82a53cc1d90591 0x39449c456b8ad6))) (q (q (w 0x43c08586a114f7 0x5c40914a81853a 0x2a3619583489517 0x261245dc5111175) (w 0xcd44d94a8f8c22 0x28660138a189523 0x122a471c56511c5 0x3c447a4a938226)) (q (w 0x2a5608b881491eb 0x25e254bc16d0245 0x48c37049798922 0x59c07d80b50252) (w 0x147c49482129533 0x1cb4306894d127e 0x15a439885e3053a 0x147e07288fe8427)))) (q (q (q (w 0x24fe087810b0d41 0x6c44a34a9b8a3e 0x2a7654d872d10f2 0x2a7e06a80e50d41) (w 0x2a6c16681d7153a 0x14441764a9b853a 0x1cb40d881b9044e 0xa7417182bc953b)) (q (w 0x8340be88049543 0xaf445382370e3a 0x1bf454e8aa1044e 0x84c39680ad01b2) (w 0x250405a8a9b0dc2 0xa7416681d90f9e 0x89c11b88ae900b 0x6dc013820d1542))) (q (q (w 0x1f3c0eb88050d42 0xa7439682cd1282 0x9c10448058426 0x6c44204a9d836e) (w 0x2a7435080490412 0x2a4109872d058e 0x2a5c145871c953b 0x3ac01386fd041a)) (q (w 0xb2402986a1036e 0x201407d80a9153a 0x2a6c3708213053a 0x22ec08c4805816a) (w 0xb2c164805303b2 0xbc417483490656 0x11d4402853f053a 0x22ee54d86e102e2))))) (q (q (q (q (w 0xbbc0eb80af0231 0x22ec15f40af8592 0xa744d78805053a 0x1a840db820485df) (w 0x2504164811504b2 0xa7454a821303a6 0x48c06186fc9177 0x6dc39182c50612)) (q (w 0x454350817111ea 0x2a6c370872d01f6 0x1c9445d829d152a 0x23fa4d7c80505de) (w 0x22c41134a9b900a 0x1a8422980b305d6 0x22ec4d787cf1536 0x1cb41778725152a))) (q (q (w 0xafa177c805053a 0x201414e872d114e 0x1c7454882ef0e3a 0x1cc2177c29d05de) (w 0x1484017480593b6 0x10f404f85b30786 0x9d402c83970d92 0x6644b581f30a6a)) (q (w 0x148638c819d032e 0x1c7245dc1df122d 0x9a4109893d0a42 0xb04177871912d6) (w 0x1ca41308805053a 0x148614e89a903be 0x153439488bb0e4d 0xa7449e85210a96)))) (q (q (q (w 0x1c641098a8f0e5e 0x77c4d4452185de 0x5943644917853a 0x25ac4cc82750afe) (w 0x152c19a82590e3a 0x26c36449a98a26 0x1bf4091817b1532 0x3ac01386e1135f)) (q (w 0x77435080e5005a 0x26a4164826104ae 0x245c39480b50426 0xbbc38c8a8f0e5e) (w 0x2a407d829d127a 0x26ba48bc5211282 0x1a8401680eb004e 0x2d4130825703ba))) (q (q (w 0x1b8429080a901f6 0x250448b87271502 0xcd4545871c805b 0x2a04370802d0592) (w 0x250407d89170e4e 0xb629080b5053a 0x153439383a71265 0x1c9c1c384a48a43)) (q (w 0xf0c1e3857f13aa 0x164c364843d0b66 0x9a413a8059072e 0x25ac0f985350a62) (w 0x11d40ce81970332 0x114c4438012922f 0x1494291841b070a 0x14ec2cc87310b06)))))) (q (q (q (q (q (w 0x1cb429083a703c2 0x1ca42a687270a1e 0x163423045218a96 0x89c39185e70882) (w 0x148c0df8379070e 0x1cc443a85830a4a 0xa7439685210e4a 0x1c9c2878213005a)) (q (w 0x1c642a587290a9a 0x1486547872f05de 0x142422183ed1371 0x132c0c1846308ce) (w 0x105c4a5871d04ea 0x1bf439485350a62 0x3a407081e10e46 0x1c7c0ce80b5153e))) (q (q (w 0x14840cc896b0e56 0xa7416682ef0e32 0xd2417882be8887 0x16360b381910e3a) (w 0x1b2413a88050e39 0xcac22181370b1a 0x1644b5829d0f9e 0x14840cb819903e6)) (q (w 0x592221c2ef0e32 0x6740cc85310b26 0x16cc21689fe82cb 0x1b240b287290b2e) (w 0x20c20b2c26904ea 0x15fc0b2871d114e 0x1c9c54f87250a36 0x110c540810f0226)))) (q (q (q (w 0x84c0ce81970e5a 0x1c64290896b005a 0x5cc091402d85de 0x1cc44ed80b502cb) (w 0x110e07d802d0dc2 0x163621e85970b65 0x110c38e89170e52 0x1b244b582690426)) (q (w 0x7cc01686e100c2 0x1c6429081970332 0x1b22221ca8f05de 0x6640f980610b1a) (w 0x1ca44b58269032e 0x1484370871d122e 0x84c1778719005a 0x25cc2fb458d951e))) (q (q (w 0x110c4a5858c8e3f 0x26642c187308887 0x1484221858d8afe 0x1cae28783f88887) (w 0x1ca22c6c5210b19 0x16cc2c9872b0a62 0x9a40ce8199087a 0x163400f85210426)) (q (w 0x18436484430e4a 0x25ac0f9802d0dc2 0xbbc38c81970332 0x184093402d8a42) (w 0x84e2c48802833b 0x22d2177c5cf0581 0x124451d4443837e 0x165c46745218896))))) (q (q (q (q (w 0x1b2621580108b1b 0x49a402c44f1055 0xe1c238417b82f6 0x229e0b988f09057) (w 0x1c6a45ac59d14cd 0x210a478c02d118e 0x3ec52a484385e2 0x24ce03e8917826e)) (q (w 0x4ea4b5c07d026d 0x1d4291893f077a 0x1c9c39485830a1e 0x7cc2a2854d0a96) (w 0x245c0cb819900b2 0x1cbc39889330e32 0x1c720ccc8f10dc2 0x8660b3818d0432))) (q (q (w 0x1c6c0cb819b0569 0x66405a8917805a 0x1b8444486fd0432 0xb438d844111e2) (w 0x66430b89850333 0x136c37e41998e62 0x1c6c17882f90bea 0x167c4ab4219805a)) (q (w 0x1c7419985a89267 0x178c40182190b16 0x66439182f10e5a 0x65c0cd82b10e62) (w 0x1cc4306802d0e36 0x866308835a8333 0x1b821adc187069d 0x66439288c7138a)))) (q (q (q (w 0x24fe539802d0e36 0xbe405a882f0df9 0x66c15882b50e62 0x112c016871b032e) (w 0x1c9449f87230926 0x125c2ee493f8332 0x1c7430e81990e4a 0xf122eec565127e)) (q (w 0x299238ec38b00ea 0x1144364493f821a 0x24ac3ff848d07f6 0x1c7449f86a10222) (w 0x1cb428783a70a76 0x1c921fdc1990e4a 0x1c9a350c1990226 0x1774397854d07f6))) (q (q (w 0x1b26463872287f7 0x20d238ec4990ffd 0x1b24370472d8632 0x66439284990922) (w 0x28c2364c02d0e36 0x1cc23ffc6c90d42 0x1c8c37e844b105e 0x1bf637088f10182)) (q (w 0x66439280b50ffe 0x245c016871b0d92 0x152c1fd87288e63 0x1b242ee872f0a8a) (w 0x4f21fdc7310e32 0x198402c86c90d42 0x1cc438c82b5016a 0x65c016871b0336))))))) (q (q (q (q (q (q (w 0x66c15a80b50dfa 0x1b240cc8725032e 0x293a016c02d0e36 0x23c439189170896) (w 0x15341fd87270dc2 0x1b243988719005a 0x66439285dd0e5e 0x65e11c86e8805b)) (q (w 0x14320ccc36f07d1 0x284c0cb419b86de 0xdbe306858c8473 0x29721f4c4911415) (w 0x126449f43fb893e 0x163630d872c8a1b 0x25122eec5471291 0x151c26646618a8e))) (q (q (w 0xc7e306831e899b 0x1e22350c49114d5 0x151c4ea46c98bc6 0x5d60ba826e8dc3) (w 0xcc2137c41d0fe9 0x18544b743318c2a 0x16a630785a88dd3 0x2e07b800b01f1)) (q (w 0x221207bc2a10e09 0xfbc33540f987ba 0x1bf60898a868cd7 0x1c161e2803312f5) (w 0x1c662a5854d0f5d 0xf5238dc1b113c1 0x21ea391c4c50992 0x2fc4c647258a16)))) (q (q (q (w 0x4c4a94727805a 0x1cb62a387248e53 0x1cbe0e6805d03e5 0x16e2398c02d13f5) (w 0x17423c4c58b0512 0x100c2fc47af8a22 0x1ffe30b89848807 0x21ee22480ff08f5)) (q (w 0x1baa442c5670bad 0x178c2e848c781ca 0x162c18e85f891e3 0x24ae07f8478922f) (w 0x24fe03481d70411 0x11b24a9c0f112ed 0x254c23883b38766 0x25de228848e92df))) (q (q (w 0xb430f863b019d 0x43406a813a819f 0x23d614e88f48c77 0xf941b884e308e1) (w 0x754101497b87b2 0xd5c0ff814083ab 0x263603e820a86af 0xd5e074849f06ae)) (q (w 0x227611382631139 0x1a43c681d5044d 0xa84253897b07ce 0xc4c18183110b9e) (w 0x3a416282c1061e 0x25ea0eac49f11ea 0xf9c44e497b86ea 0xd644bd844f094e))))) (q (q (q (q (w 0x6e447a83130606 0x21440fe81f90362 0x7ec09e80530282 0x20c424f80e903aa) (w 0x1a442941f981d2 0x173c150846f06e2 0x127c47a80e9057e 0x80442941fb83f2)) (q (w 0x7540fc81fb06ae 0x5bc0bb86c683ab 0x7ee2bc890483f3 0x7f602980570919) (w 0x11e2100c3890ef9 0xe7a1abc10309e6 0xa543e943598d06 0x1df62e5847089e7))) (q (q (w 0x1f4e28383ef0a09 0x20a2428c02d10e5 0xb430f4829805a 0x1e01680068c3f) (w 0x23e2311c02d0c45 0xb43164873805a 0x189601686248c5b 0x1962315c02d0c55)) (q (w 0xb432d4659805a 0x195601686548cb7 0x275a314c02d0c51 0xb4407489d805a) (w 0x19260168648901f 0x253a10ec02d0439 0xb433248f9805a 0x18fe016863e8ccb)))) (q (q (q (w 0x27ba482c02d1359 0xb43a7494f805a 0xb601688e08e9f 0x1eaa470c4b309f1) (w 0x1bba4bdc6f9092a 0x12864bd84930942 0x25ee03481d70415 0x11e24ccc6171109)) (q (w 0x24c0b149a981f6 0x146c1fb85808127 0x26b60d3850b0e4a 0x26be11f82350b65) (w 0x194318c61f0c61 0x22742558a5e80cb 0x1a2c2e149d78b86 0x162421b85ae8d17))) (q (q (w 0x27be31683d493c3 0x27ee26e84d511d1 0x27cc259842b11d1 0x26843fb840707e2) (w 0x1a7437b86e90626 0x63e0c783608fef 0xd8622981150911 0x100a505c5830b71)) (q (w 0x179426f44038802 0xad2509c5f30bf2 0x24cc4f94a4f834e 0x82c01482049267) (w 0x297e2e485f094bb 0x29962e781130595 0x22fa475c11311d5 0x8941914a6782e2)))))) (q (q (q (q (q (w 0x4043124225843e 0x216e24c885a94d7 0x1a22539c0a3019d 0x220a540c4ed09d2) (w 0x220e167878b03a6 0x2392543c8410c15 0x127c23948e585f2 0x189a545c38901ce)) (q (w 0x15f42f94a99834e 0xd541a887c70aee 0x1a2433f839e86a3 0x19fe08982cc86ab) (w 0xf9c1f184f912d9 0x4fc054814087c7 0x42c087866e9537 0x2a7e0c28508953b))) (q (q (w 0x119a550c61b0f8d 0x35c3374aa386f2 0x15e41a88604954b 0x4fa1a8c6150afa) (w 0x281c1654aa78226 0x18744c24a078592 0x2aae07381409553 0x15ec2be844b0ba1)) (q (w 0x18b41ac4aad853a 0x1f1c51e871286b3 0x14944038522947b 0x19bc54e8826955f) (w 0x2a762618508904f 0x15f43e384df0bed 0xf762bb83e707ba 0xdca1f3c32b1491)))) (q (q (q (w 0x62c09c80df01a6 0x2a960738aa49563 0x15f417882f91479 0x3ec4844a3d8aee) (w 0x2ace0bc834e9213 0x146a55ac1710699 0x299a55bc2310466 0xbdc32d4ab98192)) (q (w 0x1e41e34abb85e6 0xa5414b8850957b 0x2af624c8abc957f 0xf9a560c1a503ed) (w 0xd461a8876f04d2 0x1f1a1f3c63100c5 0x191c32a46318c1a 0x139c51641af835e))) (q (q (w 0x2b0e08982ce8c8f 0x1812525c0571495 0x15f41a88ac58c62 0xabc1a743518af2) (w 0x2b260648462958f 0x49a45bc8b70f8d 0x159445b4acb82fe 0x2b360d382b0916f)) (q (w 0x18542bc857d1189 0xc40e148c58ede 0x2b460e48660959f 0x2b4e0d4837d0a39) (w 0x7360e6839b0bb9 0x61c28484c30be1 0x15f431885b5085a 0x23141a885770af2))))) (q (q (q (q (w 0x18b237bc7c70dee 0x17e2462c0ff020a 0x15dc2944ad585e2 0x23643d94ad78af6) (w 0xcc3898ad705f2 0x1bdc05a80df0062 0x235e07688d68067 0xc4c51487d507b9)) (q (w 0xf763e3829d0dee 0xf8e23a863107c5 0x236612782530a61 0x14ca514c83d0f8d) (w 0x2b5e15881f10526 0xcac2bc857d1589 0x15e4538876e8af3 0x12641da848a8af3))) (q (q (w 0x69c3d985290a4a 0x15ec2bb82b1033e 0xa4c1f187a90dee 0x29943e782cb0eb6) (w 0xf8c3d486f70226 0x5bc46043b58e8a 0x2b1624c8a308af7 0x177256cc0b50dee)) (q (w 0x158c24587b3072e 0x1bdc45b87c30932 0xf761ee85788f67 0x59c0c688c10e25) (w 0xcdc1da47c38dee 0xa4c41143b58af2 0x1cc3d9820c916f 0x75c0ec88270f76)))) (q (q (q (w 0xd441678a650392 0xadc0cf83370dee 0xf8c3d488b715b2 0x15e41da83dd0eb6) (w 0xf8c3d486f70226 0x1c4c0708a28856f 0x2ab43ce81791182 0x216c36c43b58dee)) (q (w 0xf7637b81670312 0x1d6c1f183b50f51 0x15f421f8994876b 0x126441645798aee) (w 0x34c33785790dee 0x1e7437b80b50066 0xf7438f40338e8a 0xf8c3d485770afa))) (q (q (w 0xcc15b87c705e2 0x1f1c17883e30f52 0xadc51e82f90e26 0x1ea437b8113076a) (w 0x222a019c76f07c6 0x75c54a82030526 0x19bc37b806906a2 0x1bdc05a80df01a6)) (q (w 0xbe438983e30f52 0x10bc40745778ede 0x62c26286d902ea 0x4e428285070fa6) (w 0x15b424c807d07ba 0x1ea42bb86f70f0e 0x1c4c17982f707c6 0xadc51e879d05f2)))))))) (q (q (q (q (q (q (q (w 0x44c019876f076a 0xce1f187a90dee 0xd443e18aa106c9 0xade01982b705e2) (w 0x11ca1a8caa50ded 0x4ec37e816712e6 0x298c2458a4b06a2 0xcc37b84950896)) (q (w 0xf8c3d482b70f3a 0xf8c3d486f70226 0x139c318896c8067 0x62452240338066) (w 0x23942e08888856f 0xed6066862486a3 0x11dc1eec04514e5 0xf8e0cb84410fa2))) (q (q (w 0x6a600c81a903ed 0xa6c16d82d5068d 0xb7e16f84b085b7 0x15d410d86530b85) (w 0x177420b85948437 0x26f437081e7128a 0x105e12686ad0d6e 0x11da255c4ab0b85)) (q (w 0x15cc10d44b1946a 0x103426286888437 0x141c23b87d30a0a 0x19ac284456d8882) (w 0xb7c14d45778e46 0x252c381429b8b76 0x7dc12381d085bf 0x11c0f9457983e6)))) (q (q (q (w 0x16ee2778a2c8afb 0x14222eec3690e61 0x1c8c230863187da 0x19be00e87308ca7) (w 0xf5236cc01d024d 0xbe415c46538ca6 0x160237ec1a70def 0x1c4e15c85818466)) (q (w 0x6ae17b81ab0571 0x18ac316841705b5 0xb6e28585c3014e 0x83c1278301068d) (w 0x9d40f881d1042a 0x18cc28a857900c6 0x1a0c2e186690ca2 0xd641cf80a70cfa))) (q (q (w 0x18e022819705b6 0x165437081e71289 0xcc4a341e7936a 0xb6e03586ba841f) (w 0x1c0c1a3c0e11079 0x1bec34d86de873f 0x130c2dd85158dca 0xe7c3b946338996)) (q (w 0xe640e5880e873f 0x194634786548397 0x1a141aa86b503cd 0x10344ff41e784d6) (w 0x1a3e0cb81e70cd3 0x18c2f082d9076d 0x18e33481970d0a 0xfd4022839f0d1e))))) (q (q (q (q (w 0x13143e8844108ee 0x1d5a1dbc37d0996 0x1f2c03c843d0346 0xe5c13a81e70d96) (w 0x18cc1db874b00c6 0xde42dd819706fa 0x110423b804507ea 0x18e26584c50fa2)) (q (w 0x1da43b9831f0e05 0x9d421841a38e96 0x7401289ff03ee 0x65c32b88770d22) (w 0x19a40f3c4c507ea 0x11dc2dd80630346 0x1bea031c4cb0882 0x28e20d1c6e50fee))) (q (q (w 0x1d7c38083b78bc6 0xb7c14e87d48bc3 0x132c3e880fb067e 0x16ec03181a30bc2) (w 0x1c42031c4cb0986 0x1bd43ac87c5068e 0x118c23284cb00c6 0x1b9a031c5bb0882)) (q (w 0xcc4a1439f873e 0xcc19982ca8bc3 0x15d42b985c28c67 0x5362aa814c8caf) (w 0x1952334c0fb13c5 0xbdc15c426d84da 0x8b415c468f8342 0x1c4c343422d8342)))) (q (q (q (w 0xcc4804691834e 0xe7e1cf874a8d37 0x15e235ac9db0dc9 0x7cc32a81cb0c9a) (w 0x1c4e3e588768397 0x1c7e2a7859712b5 0x65c0d281a70e61 0x7da3a2c04507ea)) (q (w 0x1954324817507ce 0x1140cb86250c56 0xf4425680928eb7 0xd041a281cb0c72) (w 0x7dc123864904ea 0xa543ad801d03e6 0x1a3c3a282b50572 0x24e02283f5032e))) (q (q (w 0x268a1fac5810e41 0xcc42044ad8066 0x9b6139826c8b03 0x9ce2c1855b0a55) (w 0x195231cc3e70af1 0x58a347c32d065e 0x58a128c24f04a2 0x9440f8824b0492)) (q (w 0x9c417d834e8497 0x9540b5816284a3 0x7d44a283e704a6 0xf440a1835910a2) (w 0x5ae0cb86250caa 0x94e3d88a7f0f89 0x1c443b683b70f89 0xbcc0cd868a84ab)))))) (q (q (q (q (q (w 0xe0415986710cee 0x79c00182970f96 0x1f4422084770126 0x94c22f84c9098a) (w 0x19bc56040938986 0x1c4c0cc419b8e62 0xbfc16c86570b86 0x19ec33c81a10cda)) (q (w 0xa5c1c082b3056a 0xcdc16841a18006 0x72412381cb0eda 0xad40f98293052a) (w 0x19bc0cd81a5045a 0x117c04981a10e62 0x11444480fb032e 0x13143e8844108ee))) (q (q (w 0x5e42b640938992 0x65c05180cd0c4a 0x94c2208477008a 0x24c23284c30fa2) (w 0x92c0e8419b8882 0xa54156814503e2 0xb8416e81628343 0x6860d085c30d1a)) (q (w 0x74415682150d15 0x5dc1f381f503ee 0x189432180070342 0x65c05186230c96) (w 0x18ac3e584190332 0x65c23b80450146 0xab413686388343 0x188c3258625052a)))) (q (q (q (w 0x5dc13b41cb832e 0xb74108821502c6 0x72c2e1868d05c2 0x18ac0cc86250cbe) (w 0x10640d081970146 0x66c12a87230f96 0x24c23280cd005a 0x22240cb84c3098a)) (q (w 0x1f442208477008a 0x1cc41f685008127 0x118c23080a3019a 0x11dc02281970126) (w 0x24e2dd87d10882 0x19a43aa8a7f0ebd 0x6401081f30392 0x130c2dd87d107c6))) (q (q (w 0x66604980630996 0x1cc40b783ed0a05 0x11401180a3032e 0x118423b802307c6) (w 0x18c2dd84410fa2 0x1c02049c1990126 0x8c1ee419985be 0x11043e8846108ee)) (q (w 0x1ab4348419b832e 0x13241be82970c5a 0x65c2318465056a 0xfd438341a1834e) (w 0xb435684c908be 0x1f4402281a1032e 0x15e20e5c44108ee 0x2b5a0f3c1f7082e))))) (q (q (q (q (w 0x26b411482330b02 0x140c51a80970dc2 0x3ec0f383e702ee 0x192c3568683034e) (w 0xb40cb80450c46 0x68406680bd032e 0xdec23b87d1008a 0x11042dd81cb08c2)) (q (w 0x3444de40978126 0x7cc2858247008a 0x840d48ad3136e 0x132426583e30032) (w 0x25c03180930b76 0x8622084770fa2 0x5ac0408ab702a5 0xa6c0a185c30bbe))) (q (q (w 0xf54218850b082e 0x5bc281840d146a 0x1a0c003862b0436 0x65c022862d0d32) (w 0x11841be83e306f6 0x110423b80930042 0x18c3e880a30b76 0x15ec0cd4007812e)) (q (w 0x18e14a86488043 0x257c43782e31021 0x178c49482730476 0xfc2be40818066) (w 0x2642049c10708f6 0x3463b48097866e 0x1aea083c3370c0d 0x54e0858143821e)))) (q (q (q (w 0x148a0b5c5c50a45 0xcca0d0c50f0a9e 0xcc11341a98066 0x79e019830c8397) (w 0xc120f9c0330611 0xcc49042118066 0x86e0198832842b 0x21d2113c03312ad)) (q (w 0xcc4a6422d8066 0x92e019878a848f 0x32129c0331269 0xcc1af400d8066) (w 0x46019801084ab 0x21c2009c0330025 0xcc1f8426d8066 0xa6e019899c84ef))) (q (q (w 0xa1a156c0330b51 0xcc19842878066 0xb8601986e885bf 0x223217fc03307e5) (w 0xcc31b43058066 0xc360198a268613 0x1ca2198c0330f19 0xcc54343338066)) (q (w 0xd7e019893286b3 0x1a019c0331105 0x34361400789de 0xd6449e822c876f) (w 0xa742f188b1057e 0xf7600986ba87a3 0xf8e00385bb0dc5 0x1b9a1f3c1c91311))))))) (q (q (q (q (q (q (w 0x8421f8c74b1592 0x2d43ef43f384f2 0x48602c812087eb 0xede0098011076d) (w 0x105e2ae81b5097d 0x10662ae81b514f9 0x206222fc58112bd 0x12fe307831305c2)) (q (w 0x15e600680130d49 0xc1c0d4833106c5 0x183c2bec80b062e 0x177e12388308b53) (w 0xcc0e582a3015d 0x18b401f847a815f 0x2ec23dc8c5024a 0xf7231bc441030e))) (q (q (w 0x19621eec00d0022 0x8b231cc2f305ee 0x160c29546438b3e 0x142c28e465f8aba) (w 0x20630680808cd3 0x225c36f80cb0dc9 0x19be0f385f88cdb 0x48a31bc0c70c6d)) (q (w 0x1d4352416982d2 0x1a2e2c089b28cef 0xc6e14e831b1152 0x16040d882850405) (w 0x75c16682c90092 0x16040f9881c8d1b 0xcb44074691867a 0x1b0e08788248d5b)))) (q (q (q (w 0x81c13d82850395 0x40c50e46e98ad2 0xacc17989d68e0f 0xdf42858625052e) (w 0x6e4451437d88ca 0x18ce0d886328e27 0x1b9a394c0fb0fa1 0x1cc651681a38346)) (q (w 0x1b64232474590da 0x18de2208637118a 0x18dc283840d0e45 0xdac28a81870c6f) (w 0x132c39887d108ee 0x13bc22087450986 0xc5614083148a2b 0xd7413c8281015d))) (q (q (w 0x1ca401940af866e 0x178c30780af062e 0x2b2423a86fb066e 0xaa41f1844107e2) (w 0x183c18c80ae87e3 0x1b9c37d86df0bc6 0x1b6651a8506815f 0xf8c23a8a2d015d)) (q (w 0x13bc28a83f10996 0xefc1be86f0815f 0xb4422837906aa 0x15b4216840d0e46) (w 0x174c23a84a50a0e 0x11dc1cb823908b2 0x5e426484c50882 0x11dc02283e310da))))) (q (q (q (q (w 0x145405787d10882 0x18dc564435589de 0x8e423b8355030e 0x110428a80af0fa2) (w 0x60c0cd40af89de 0x66e22084630a0a 0x1ccc39a89a70fa1 0xd7c1ae4355800e)) (q (w 0x1f7a1bec3370516 0x662010c11b0042 0x66608d839f031a 0x6642d4894b0ebd) (w 0x132c1cf87d101f6 0x8608d83550042 0x180a0ccc37d0e2d 0xd561d78425084e))) (q (q (w 0x63409b804b0ced 0x118c44480b50dfe 0xcdc41182cf054a 0xe7e00384410e6a) (w 0x2d4282816712d5 0x10ac27c43e38fbe 0xca1f8c965119e 0x135431e40338b02)) (q (w 0x3ec1f1839e8a2b 0x63434d439f8fa2 0x1cd43a486ff07c7 0xcc0c683148adb) (w 0x66218ac717066e 0xc5430785a9031a 0x1c2b687d101f6 0xc562c587dc8333)))) (q (q (q (w 0x1ca401985a98c1a 0x132c2b681990ee6 0x1c010839f0986 0x8b2010c4ef015e) (w 0x27842f985b904ba 0x10c20ccc589086e 0xb41f6840d0d32 0x1404230819b0312)) (q (w 0x1140cb85050fbe 0x66e3e8844108ee 0x3400980110029 0x197437087b6802b) (w 0x8343e5819f036a 0x94c2b482850f7e 0x46c0cb80330452 0x3ec003874900fa))) (q (q (w 0x11043e884c9098a 0x46c27780210336 0xa8c2994229815e 0x167c3a081cb128a) (w 0x1604256836f0b26 0x18343f985a90e7e 0x66c26187d101f6 0x13bc01080070236)) (q (w 0x17e21cfc229015e 0xa142c5820d0476 0xcc218c60d0ad2 0x1f411484c301f6) (w 0x13bc010819b0fa2 0x861cf80af0236 0xd2a057c88f0b01 0xa7440a419b849a)))))) (q (q (q (q (q (w 0xd2e13482028453 0x80a1cfc22706b9 0xa9454145338092 0x165c14285b08adb) (w 0x442bc46378aae 0x19de14e8a828af3 0x1a6605d80c70c59 0x27742ae858302d5)) (q (w 0x29740e3820482d7 0x76429887b88de3 0x1cc62b985710392 0x1d0c3e880fb059a) (w 0xa4c27780070042 0x15cc22085750b86 0xfcc10a40078042 0x1d7a010c18d1016))) (q (q (w 0x7cc41842159332 0xa7434882c903a6 0x15d619e830c87e7 0x16022ebc6110bad) (w 0xb241018745846e 0x85610a875c8eb7 0x14442e880b106e9 0x255416481d90163)) (q (w 0x6dc364820f0b02 0x14fc1f988791162 0x1dbe19f80b5053a 0x1dbe3b780070429) (w 0xc6a3c3c9db0f91 0x1b9a18dc14b0622 0x1c0c10780c30dd6 0x1e36548890c8f17)))) (q (q (q (w 0x22c40db831b0f16 0x2d414e8879057e 0x1d2c30988848f17 0x1c3b7878b0eba) (w 0x3ac346878e8c27 0x1c14e83f301b2 0x1c28f87828d1b 0x1dbe45880328a3f)) (q (w 0x1e3a28fc29d0a3e 0x39406a8783102a 0x147e14e80070a3e 0x17441e884bb08ad) (w 0x11d422c85110f92 0xf46003853f053a 0x16040d881210eb5 0x3ec1e881d90592))) (q (q (w 0x48614e876f053a 0x83c2c08a7907a1 0x1b2409082c50362 0x1c540be833f053a) (w 0x240c07a4121800e 0x11d422c83d18152 0x1c11687c888af 0xcc4a081b1057a)) (q (w 0x147c37c812108ae 0xa7430980070d1a 0x6dc0a989408243 0xd1c4e7887903e6) (w 0x4621a3c29d01c2 0x74c16482590a66 0x36415d829d03e6 0x4642c0895488af))))) (q (q (q (q (w 0x11d422b88a30362 0x6c4107445781b2 0x25040f984bb9146 0xd1e1a383f308ae) (w 0x74c0ec82e90161 0xba62c082c88163 0x14fc058829d1162 0x21e40db829d057e)) (q (w 0xb8c10d856a8163 0x2c44aa81d70092 0x2c614e8879057e 0xaec14e812b0eb5) (w 0x1602095c0a90232 0xb2409588a30362 0x394481412b853a 0x2a411686bb07e7))) (q (q (w 0x484058812b03a6 0x23c435d412b88ea 0x4ac483837706ea 0x48405880a9053a) (w 0x2408780f48257 0x2c4095851f8152 0x4ae1a3812108b2 0x14ce15f822d11dd)) (q (w 0x14ac2ed83bd0419 0x17ec44243bd8ac2 0x2b41de85110ba2 0x75c35d43bd853a) (w 0x9041de8a19059a 0xb8c11681cb046e 0x250429986770576 0x12ec14e833f0f9e)))) (q (q (q (w 0x48609083470256 0xafa095c1b10351 0x115a120c29d0636 0x4ac35c42e381c2) (w 0xb340f981d71146 0x3ac17187cf1282 0x48414e824101b2 0x147c1f9878e81b3)) (q (w 0x1e1c23a84590152 0x20fa095c0070ee2 0x906187890d0352 0x90612086331145) (w 0xa7400387710256 0x2c446383d08257 0x2c6095847508b2 0x22c448681a91365))) (q (w 0x1e32171c29d057e 0x176435d431b853a 0xc6c48380f5025a 0x2c417180a90a3e) (w 0x58c12b08b2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(5,954862087519273109),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(15,1026920226614485017),(16,1153027618821611673),(21,1044953874766020741),(22,15089819494550180372486),(23,125355601207437),(25,11544109206),(49,122105418783584289330438185),(50,19948751844240868136501252),(55,7674552683927042113669),(64,139103590662340),(65,58830852235300),(66,15503966423),(67,292766963879641105),(72,8117535783463230546077),(73,3837314625581896466439),(75,16980361409),(76,51682348367887),(87,1153052362061512895),(88,448185377093250629317671166016),(98,238708374114467845),(103,163423802254450952530827460612),(104,1139536064949289024),(108,54710129044181205924880436),(123,1031423831812808851),(124,15503827137),(131,140754267390145),(144,54710128805481079691026484),(161,1134991228871524484),(163,9224371956933029240979),(166,15503769766),(168,27808282570471177405546516),(169,138548733993092),(172,564567155771003225575670390932),(178,1677901844),(180,15944596504596),(181,9445872502353862099113),(186,4362461201),(189,130618134431408136),(199,77378373754336014173970577),(203,548888),(204,9445872513899539570869),(205,257522661737749244834262409248),(206,184665178586120209),(208,129757876101316),(209,83567179104280),(212,12953575596),(213,454899300049461268),(215,262460819671553603842240454660),(229,12483674284),(230,4464575992130506661895),(231,1324083581899038726),(232,1324114368627269638),(234,959372835650085017),(243,139100905914525),(245,3837377657284981891077),(249,103915996954781),(252,10470162465),(253,131407143190700),(254,999917878961823879),(256,7969952820925654245509),(263,12148113558),(264,106115557081245),(265,140754468577468),(266,98967388880948),(268,2040039),(269,105015844151461),(270,32038784983802034472189980),(272,1026924081684324520),(273,77380034150470326601253037),(274,864795044384989340),(275,139101174472878),(276,99517144940679),(278,139100905971886),(284,5704802357),(286,13825794191),(288,869294245831581846),(291,140754468446389),(293,11946786966),(294,468430992873758767),(296,292758717542432797),(297,15503532168),(298,77380587534764394274947232),(310,16980361397),(311,120959164776512),(313,139103590449316),(315,14899749036),(323,12953534641),(333,959366238379032733),(335,144131132672245765),(342,16980123838),(347,35738288988177),(365,1134991228535906436),(367,12953493664),(368,139101174489269),(372,11946786982),(374,1017928977325973682),(375,116010624778388),(383,15503728817),(386,140750441676957),(388,981902929958592644),(390,9445872513898734149806),(394,140754468700333),(399,139103590326429),(402,1135012671898681500),(404,972895731307806868),(408,106115355779241),(409,981897982156251301),(421,761199607497687089),(424,46733606690845),(426,9445858992104333172870),(427,50033618206745),(428,137454927200428),(429,35738154827801),(431,139101174481085),(432,122060287959187),(435,80273342496835),(439,16980435134),(440,108311694327940),(441,109411205955716),(442,116008275722372),(443,124804368744580),(446,140754468479145),(447,1459212463857246212),(448,1459221259950268420),(458,1026937276964839556),(462,1468220762757849127),(463,9445872482560639369390),(471,1035945575865442438),(473,8117526774614909821076),(474,119989023840511190087385094),(475,981897982156111924),(486,16980345020),(489,427876601364160532),(490,15053020595190753755202),(492,112709740839044),(494,138553096519884),(495,113809252466820),(497,139101174210713),(498,120406322233476),(499,1076452127142633573),(500,125908847091925),(504,1153060607459246270),(506,81919790997589),(508,15503999191),(509,125908376821907),(513,1153060606586691772),(520,468430992672694351),(522,468430992672677920),(523,125909249401001),(524,125907236135081),(525,108312969494662),(526,2105408),(536,1139531663615008904),(545,9335097462319832539309),(559,17181687980),(573,1012661249297580966309670305796),(574,5839044633),(592,977398225181523992),(595,76170370389032406965518484),(597,441403896880578610),(598,140754468847788),(600,98531217857769513719308294),(607,139101174407337),(608,1044930232648499336),(614,544992186538844167),(615,127008023158934),(624,138553297895580),(626,17181909205),(629,140754468438189),(633,382838957635182617),(638,9298118379386046660742),(646,127008022667411),(648,15436906723),(650,76472712479359561232523328),(651,3837386693622905561120),(652,139104932765849),(656,125908511531156),(665,58035486812987758201766036),(671,125906229469332),(673,8781690634858913194150),(681,5839126560),(687,16711983319),(694,127004935635091),(698,1153060609606779071),(699,8275485593014007968720859458715680),(700,981897982156013608),(701,6308929565),(702,1153060605781156000),(704,1564844),(710,139101979811997),(712,1135037413527748780),(714,201218077605934),(724,16980345005),(733,5839167513),(747,2040040),(750,3689691126247949647876),(751,140754468380820),(752,1139548706582134934),(758,9482765981703577444505),(780,972895730300928150),(783,1751936540138848260),(784,46734747344916),(785,1769950938648330244),(786,1787965337157812228),(787,414377898519330836),(788,1751958533056086060),(789,1823994134176776196),(790,1842008532686258180),(791,7748447747163028619411),(792,50582702825504),(794,262468980990891291646330404880),(795,1153051262482489513),(796,14905446628856040955950),(797,7969961813278951940243),(798,981897982156210240),(799,207993875794555023565875363844),(800,3252503),(801,139104261480629),(802,3318043),(803,122601385664537),(804,14905446628855839596585),(806,3252519),(808,32040297616812779986280454),(809,1010191111911886876312072634400),(810,1783483730447679532),(811,7181320242),(812,1819512527466643500),(813,1842030525603495980),(814,4021795574921199894572),(815,1139536612960837796),(816,544996034964398118),(817,14499618272979467206722),(818,17614157431096058850378155918396276740),(820,468430992873914404),(821,468429892288651341),(822,810733705034899477),(823,9445872506202152616093),(825,76471494859125663271723153),(826,3252549),(827,127005741097110),(828,3318085),(831,118209446723737),(832,3318087),(834,14942340130748496445506),(835,3984965149811403989012),(836,14610298737421724516418),(837,97868280332457),(839,1783483730917580844),(840,860287045972762772),(841,58830852235332),(842,127558852821167),(843,1824002384541089808),(844,15089819494548301324294),(845,16980123808),(846,16980025517),(847,130857119236286),(848,125908511531215),(849,80273342496875),(850,756685010740740136),(851,14899749045),(852,1026900988382969956),(853,981902380337037398),(854,2150158270771006118245676999884844),(857,954843394345042004),(858,9334921779597931872280),(860,864771401797632064),(861,138548264091780),(862,963850593599782998),(863,1035908187637710950),(864,684627416702812184),(865,104464947290247),(868,1130509071734243476),(870,8560140525649903517832),(871,657604719426961424),(874,1153027620096835759),(876,12027736554902430941190),(880,544994935452770340),(884,837762450564874376),(885,864775251229179968),(888,70126110063690805182537894),(891,292763115253374996),(894,3726535066004918345748),(898,70126110225840184721842312),(899,47832312815641),(905,125906699329705),(908,1035953266741813289),(909,1139516820744937641),(910,1040449725516685462),(911,15504023750),(912,3837377668281373466665),(913,15053020596840490975298),(914,3837386693623106936873),(915,14942159953224739758086),(916,83019436843093),(917,15504023767),(918,4464575992129231691817),(919,3837386660635610390535),(920,92919940604008),(924,1134992872366907445),(930,12819341489),(935,2150098844208105591415719610859524),(945,1031443076219535496),(955,8412530547011919970441),(957,1117012568181407864),(958,1022438075987951764),(959,108312164229252),(960,981901280825409620),(964,9445872504002324045969),(967,1116972980930379896),(969,292763116058705949),(983,1126026365982359730),(998,382835107532316694),(999,12752167062),(1000,51682885672982),(1001,6308864032),(1003,118761685926095),(1004,1071984270166614182),(1005,51682885394454),(1006,140754468831452),(1008,972894631594729605),(1009,1130522268021465221),(1010,130304208306228),(1011,495453140528439366),(1012,977386680309416000),(1013,119305065365528),(1014,139102986444988),(1015,8117540287063797440665),(1016,17181909208),(1018,1153042463771623488),(1020,1139538264443338948),(1021,977386682524008512),(1022,1062975421309026473),(1023,2072825),(1024,139102651064525),(1025,140754468831420),(1026,972894629648466067),(1027,887308094182588581),(1028,990910679573176468),(1030,1153060608197492924),(1031,262470492037476332793191841836),(1033,16040542380),(1035,117110606307475),(1036,1153027620231151785),(1037,118210855846020),(1039,1153051262549622959),(1040,11946606655),(1041,12953469078),(1044,17282012711237326575327518455906025508),(1045,1031445275242807444),(1046,118761685926023),(1047,9335025395928627650708),(1048,12617949332),(1050,1153060606586618013),(1051,119307280253014),(1052,972894631258988691),(1053,8560262111843518054532),(1055,104465350074518),(1057,1153060607592603709),(1058,47834460618772),(1059,14161330326),(1060,9335052421375286984858),(1061,382843355748802580),(1062,8560158544446727987336),(1063,9445872504002324045993),(1064,2150190453584585897409895756611588),(1065,106114214838408),(1066,9445872482559699689625),(1067,1017935026519163058),(1068,972894631258988692),(1070,70125667413844441306439700),(1071,972865490979594373),(1072,1044961022799683748),(1073,1044953874564677768),(1074,1044953875101622408),(1075,16712007893),(1076,45633759518740),(1077,5839142982),(1079,140754468847838),(1081,262468981064678267941168398340),(1083,262473514794756239832709087236),(1084,12148048020),(1085,47833453633555),(1086,140752992182448),(1087,137454121795771),(1088,3837377660034230853670),(1090,17181909161),(1091,1139534965237235890),(1092,46734747541533),(1096,16845750444),(1097,97311141625888),(1098,127008492937429),(1100,14026506272),(1101,1153027620096827559),(1102,262473817100029646078455365636),(1103,83015275585556),(1104,81919790981188),(1105,12617949348),(1106,125906229502109),(1107,6174728217),(1109,9445804952208547750093),(1110,382843355278901268),(1111,103366241173637),(1112,99517749108884),(1113,382835108740366361),(1114,140753059307696),(1116,105563585519641),(1117,1071984270167023791),(1118,47834460495901),(1119,47830903496724),(1120,51682751021085),(1121,5838675988),(1124,14966030368),(1125,1126004373065261210),(1126,1040450275608494216),(1127,140754468847806),(1128,88516524711956),(1129,8560320698775009263749),(1130,12751913011),(1131,8449599696438547423365),(1132,468430992672546863),(1133,136354073288824),(1134,137454121820307),(1135,1040437078246555688),(1136,122610379309262),(1137,2039961),(1139,6308986909),(1140,981897982155882520),(1141,999917878962200729),(1142,6174728257),(1143,76169411045732989051043988),(1144,139103389237426),(1145,486445941139071012),(1146,117110136447109),(1147,1153052362061488304),(1148,14647097636780345917465),(1149,2040024),(1150,2040037),(1151,99517144924293),(1153,117657945956485),(1154,3099395315889445421062),(1155,12617949317),(1156,97867675459607),(1157,1117010915222388856),(1158,106115557138606),(1159,127006345150639),(1160,1153060608197230779),(1161,16711983320),(1162,13356122247),(1163,1153060607593193645),(1164,999919528296767638),(1165,1035943924047462534),(1166,752161617890566242),(1167,7969808689242353901701),(1169,9445872482560035258516),(1170,6174662688),(1171,12953469094),(1172,1153060609606852796),(1173,423386199231766547),(1174,950352440175247492),(1175,292763116192899092),(1176,140754267463902),(1179,9298023808193663434908),(1180,1031423832416747653),(1181,140754267127919),(1183,1044928033289609351),(1184,12148138134),(1188,468430992873930790),(1189,12953493654),(1191,4021732513529488326700),(1192,959375034069352613),(1193,959376134184804486),(1196,140753461821619),(1198,7969952822021810364549),(1200,743151119899574340),(1201,56826191711672146827321412),(1202,140754468716734),(1203,77380587534779238151790760),(1204,6107602976),(1207,8117526774614909689990),(1208,46731391868947),(1209,14831829024),(1210,9150589481488167305336),(1211,999919528229519510),(1212,118211795656837),(1213,1044931881915850887),(1214,7969952822025031950483),(1215,2040023),(1216,1153060607593251003),(1217,4021809092317285990449),(1218,2097401),(1219,7969930297429825085575),(1221,8117540287063797440645),(1222,1044931881915957401),(1223,122060287959175),(1225,121501739794452),(1227,140754267127983),(1229,140754468643021),(1231,6174711875),(1232,139104060186812),(1234,14646949005897947717653),(1236,83019436843090),(1237,81915763957768),(1239,1071984268623061157),(1240,15503909033),(1244,32039854998555396720312336),(1245,120411020517574),(1247,454914145603756037),(1248,122060220833942),(1249,16980492510),(1250,140754200223897),(1251,16980361406),(1252,1139542110049312935),(1253,51682751291421),(1254,138552894742660),(1256,1035950524204638342),(1257,382828510462550021),(1258,486445941273698340),(1260,972877036053012613),(1261,139101174407316),(1262,1153060609606852828),(1263,486445941273698372),(1264,1153060608801571021),(1265,12148064406),(1266,1153060608197492955),(1267,9445777926760882086064),(1268,16980582616),(1269,120960709206164),(1270,999917878962176153),(1271,262470492037476332790507159556),(1272,1153060607593250989),(1273,139104194404542),(1274,972895730300928153),(1275,950343643813716100),(1276,972865490711117959),(1277,9335047910074916995096),(1278,990912328840544404),(1279,5839126593),(1280,116004785676310),(1281,972895731307823254),(1282,1153052362329686097),(1283,1035932379846656168),(1284,139102516682909),(1285,9445872504003733618864),(1286,16712007895),(1287,1035925232349929606),(1288,1031423832416821381),(1289,77380587570803638198042780),(1290,1126026915805282482),(1291,990910679573217413),(1293,238708374383042582),(1294,29139004497942),(1295,1062977070777917636),(1296,46733807820825),(1297,990910679572783237),(1298,1071984270166999247),(1301,70126147096801536703266948),(1303,9445872506202152771741),(1304,972870438513459348),(1305,720660063086346385),(1307,9445872513898734166173),(1309,1031443076219551892),(1311,9445872513899807908013),(1312,972895731106570390),(1313,972894631594926228),(1315,999917878962176135),(1316,4362584112),(1317,972895731106242695),(1318,1044953874698895496),(1319,454892702778335252),(1320,35738289143833),(1321,9445795942808658911401),(1322,5839167510),(1323,1031445275242569881),(1324,990910679572709523),(1325,9445804952206936891567),(1327,1153060608667254963),(1328,1071984270166909094),(1329,12953370774),(1330,118211661512857),(1331,47833118089236),(1332,1153051262549876912),(1333,14647012045846229434372),(1334,35738289143837),(1335,712771),(1336,4362584124),(1338,972865490711134343),(1339,118757994471559),(1341,1031423832416788613),(1343,16980418780),(1344,14610298740171107565634),(1346,959366238378950809),(1348,98410317651988),(1349,120960574496901),(1350,105007723020320),(1351,249),(1353,972895731106496665),(1355,292749920375586836),(1356,3726656680787848798228),(1357,972865490711109768),(1358,14831714336),(1359,50582903791633),(1361,108308070047764),(1363,972895727750684808),(1364,2040001),(1365,7969952794534355206277),(1367,71335183677961894102401192),(1368,534850246823776878918754173062),(1369,4362567728),(1370,35738289045529),(1371,468429893160902701),(1372,391859901187923993),(1373,15089914069593136472110),(1374,8560257638483614703761),(1375,2150190453584401461496005454520324),(1377,118210252030105),(1378,968366838886088852),(1379,2398315446753254703125),(1381,15944596488200),(1382,454896551270432809),(1383,810742502202318997),(1384,752167665607172197),(1386,1153060608667254845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72a07ac22d0ee5 0x6c428880ad05da 0x241c45187130d72 0x1f3c33b853301ea) (w 0xa7416681d71282 0x48406c80b10482 0x2c60038215053a 0x36607081f30589)) (q (w 0x3d62c283850a55 0x4861e2839708ed 0xf141e4841f075d 0x6ec1c5852a8257) (w 0x94425412d8ac6 0x90600387c8842b 0x902171c91506e5 0x10a41e042ed8c22))) (q (q (w 0xd1e25885008637 0xca1dec8890e29 0xbb444243d18e52 0xe644f742418482) (w 0x186c3b842ed8736 0xa8c0fd87d88737 0x183412041fb8592 0x10a62c581ca87e7)) (q (w 0x1c54019832109d5 0x1c12080b10196 0x10c222bc0fb07e6 0x1104019807d1326) (w 0x295422b80fb0482 0x2ae4218c0070df2 0x6c15c44578162 0x904468857c8963)))) (q (q (q (w 0x2c421880c907e6 0x2c600384570ee2 0x162c120c1a906b9 0x15d44b243f38516) (w 0x115e0f385f48863 0x1fc225dc4dd0a29 0x10ac4b244a38946 0x230a28ac5e30c0a)) (q (w 0x6140ce451f8192 0x158617882b88a67 0x15ae164889b140d 0x5a22bec3370559) (w 0x210c34345d98186 0x16642a045db8572 0x184e2c581a88bf7 0x18ce1b7858b0b01))) (q (q (w 0x236c14385990b6d 0x28fc2f285e70ef6 0x148c2928385100e 0x19de2a8850f0b06) (w 0xef2346c4b30ef5 0xf8e37c844107c6 0x1e3a394c7ff000e 0x35409482cd03c2)) (q (w 0x9544ed829d01ca 0x1be405887290eba 0x144c3ff80070f7a 0x2c415486768253) (w 0x1c3de81290f6a 0x38449141e18ffe 0xe145094255831a 0xc4c12a85830a46))))) (q (q (q (q (w 0x11642a881e10eba 0x4a43da850f0df2 0x4a600387ff0f7a 0x4a20f0c2570a81) (w 0x1ffc1f141298c36 0xdbc30985b084af 0x276a1f1c2ff0b2e 0x1c5426583f587ea)) (q (w 0x1e3a12ac6f904aa 0x704293461380d6 0x186c12a438b8716 0x9563ff82570eba) (w 0x4a42a283e30de5 0xd1c01686828a4f 0xcca016c44108c6 0x1794143838514d2))) (q (q (w 0x2632199c5250a46 0x82a1a3c28b03b2 0x171419946778662 0xcce2c189291222) (w 0xf8a379c8890e1d 0x16944f943e38a8a 0xd1e2a283468e53 0xc1c1138287103d)) (q (w 0x151438c85831252 0x84379475b8bc6 0x149c1f1875b0e82 0x8612a81290882) (w 0xf8e1f1875b0e81 0xf8c1a384bf0ead 0x95409480210346 0x130c1fa40218c36)))) (q (q (q (w 0x4a612b875d12ce 0x4a212ac3330162 0x2c605882550ab6 0x15142a483330f69) (w 0x95645e87148253 0x6a212bc28b10aa 0xd7412b875d109a 0x1d1c37c807d0516)) (q (w 0x8405885450252 0x1cfa058c61b0ffe 0xcdc1ae41298666 0x1c2a281290516) (w 0x1c2a585470c36 0x952058c0210162 0x2c4189875d0632 0x22f436f41298ffe))) (q (q (w 0x19dc13185b084ab 0x1f4113858304af 0xc1c37f870d0662 0xc6412a88bd0632) (w 0x151c2a585450162 0x9560108129000e 0x1f4113833104ad 0x95437287330fca)) (q (w 0x15140588313060e 0x4a400385470a96 0xb22010c61b0042 0x6a439440b18352) (w 0x25a094c227062e 0xcca010c0210c8e 0x1c6c0d442558ab6 0xc1e0e986f084af)))))) (q (q (q (q (q (w 0x18f2198c911050d 0x24a42d885e50b32 0x148c11d82350806 0x160c2878525155e) (w 0x15342a587690ed6 0x17ea199c54503ca 0x1f412943478746 0x1c19987350dce)) (q (w 0x94e01087ff0ee2 0x1bac019823b0d99 0x1da42c18929025a 0x1f4129876b0a8e) (w 0xccc39a85450dce 0x1ffc3b880070bc6 0x162c31b412d8042 0x1dac129c597095a))) (q (q (w 0x1c19987350a8e 0xcce01087ff0ee2 0x32419989930fe9 0x843a58441025a) (w 0x1a742cb84ac825b 0x1dc400385470ed6 0xcce09687ff0042 0x18f42cd84330b5d)) (q (w 0x24a448885e50396 0xec40f043a38b06 0x8b42cd85af0b62 0x110c29183850746) (w 0x15142a5876b0a1e 0xeec37441e18b06 0x9ec2d885b91392 0x1714494822d0616)))) (q (q (q (w 0x1cd40dc865f0a4a 0xccc3b4858303c2 0x843b880070a8a 0x8620e812d0ffe) (w 0x17d2096c58b0959 0x4b440141e189aa 0x8dc2d8412d8b2e 0x15542cb84ad0b16)) (q (w 0x1d4309412d825a 0x4b6306812c8667 0x12b21d1c5991449 0xec60f383210b3e) (w 0x181a1ddc54913a9 0x12b42c0859d0d1a 0x200c2fa858b0b12 0xad21f1c60d0bc6))) (q (q (w 0x8d429243f5852e 0x1740924403955e 0x12fe14a880e8887 0x25da293c5a51175) (w 0x1254475459989ea 0x169614e8a7a8b37 0xd1a07ac55b01e9 0x152439243478aaa)) (q (w 0xe8e2aa83a28bf7 0x253a1b6c36d10e5 0x111c1ab4607845e 0x33e0cb80ce86af) (w 0x21da1d8c60d0761 0xdac176444786d2 0xfce30d83f285db 0x10a2309c5491101))))) (q (q (q (q (w 0x10a62fa85f90bce 0x16842db45e783ce 0x17142fb46378866 0xef41d883e28c8f) (w 0xef63ff875d0882 0x12b232fc55b0ff1 0x1a7430683e30c86 0xef63ff83bd07c7)) (q (w 0x137c12c84b30c11 0x160c2ad81990b62 0x8b42cf831f13ba 0x66630685e31252) (w 0x96637180c30dfd 0x1d0218fc60d0bbd 0x177e38c873f0a8e 0x182634e858106dd))) (q (q (w 0x28c0c1811d019d 0x118c01685050046 0x97c18684c308c2 0xdac1cb8045029a) (w 0x84220847908ee 0x24c4273836f0a5a 0x1c2ef85e30c1a 0xfb42ee402d877a)) (q (w 0x11dc28080a3008a 0xde404084e708f2 0x130c23184610046 0xb4289844114fe) (w 0xb62e682ca8047 0x1d5a051c60d04a5 0xca067c7550a8e 0x11e421680fb109e)))) (q (q (q (w 0x151422084ef13fe 0x84003860d0046 0x130c4764021877a 0x130208eca7f0047) (w 0x22642dc425380fa 0x72a12fc34f04d2 0xdda1b5c22d1302 0xef60088013001a)) (q (w 0x176a260c5c50be9 0x6b43a745db834e 0x7420d5c1ab0572 0x135c2bc45dd807a) (w 0xcdc28a464389a2 0x1a3627380968cef 0x1fb2366c4db145d 0xc423941298252))) (q (q (w 0x1bae1c988d30dd3 0x2352324c2f30c91 0x25cc18a46f18656 0xdbc498858109ce) (w 0x1b9c0bc860d0bc6 0x134426b88e88de7 0x143c2a888608e37 0x134426b877a8aa3)) (q (w 0x134426b80148e4b 0x24241a4401589b6 0x229a394c17d152e 0x181c28d475b8986) (w 0xbe454487288edf 0xbd417d86588e53 0x1e0e06d878e85f7 0xbdc15c822b069d))))))) (q (q (q (q (q (q (w 0x4a428a871a8f0f 0x136c22b4129866e 0x44009837088af 0x179a1c6c393071a) (w 0x41422141df83be 0x110e56381f68727 0xc3238dc3b11069 0x18341b7833d0eb6)) (q (w 0xf6c27c475b8bc6 0x135c1db43db87ae 0x183c09444f989a2 0x1d6c01086ed0de6) (w 0x15b6085856c8253 0x146a379c8f31599 0x287c51d478b834e 0x1e362c183870ab6))) (q (q (w 0x1e7615c82971209 0x1ea6268844d08d5 0x16d21afc33706bd 0x280441747b38842) (w 0x1c1c0918703016a 0x1f0e0d483f08f77 0x13bc08181730f75 0x285c3bf80328f77)) (q (w 0x134422687a9062a 0x17bc11b87b28eff 0x1674186858110de 0x17be2f1863d07e2) (w 0x9bc1bc872d0e69 0x1ece26887a90efe 0xcf42c585ef1005 0x1b9c3d983f10b02)))) (q (q (q (w 0x1dac4cd84750f76 0x1f442947b38afa 0x1f1e0818a1a8f77 0x11da3e5c5cf0591) (w 0x843fd47d58b7a 0x136c41587688fb3 0x1c0c21f80b5159a 0x1f1c23c81230fb6)) (q (w 0x1f64373810302e6 0x11e617884ef0e6a 0x144419182e511e1 0x13442268a7f062a) (w 0xec411285ef05cb 0x28c4cd82a908ea 0x1674256422588f2 0x162c268863d08f3))) (q (q (w 0x178c11288030bea 0x162c3e142259336 0xd7c3f689a109a2 0xf8c3ae45ef88ea) (w 0x1f0e22685d087c7 0xfc23e3c2a311e1 0x16d2172c36f05ca 0xb9211bc58b046e)) (q (w 0x13442cf85f508ae 0xb962f183f1119e 0x28da11bc421046d 0x17941c6442189b6) (w 0x11c222bc9dd02d6 0xb92238c529159e 0x1f6e18a87d98b02 0x1674256823710dd))))) (q (q (q (q (w 0x1f7e05a88be846f 0x3ca214c2270851 0x245c1b547e58152 0xbc43ce8acc86d7) (w 0x1b841fb857f1006 0x840d381cd0e5a 0x1fce0c8869a8fdb 0x1a6a3fac57d0e69)) (q (w 0x15fc37947f782ce 0x69c2fa87dd05e2 0x165c05746f38bc6 0x1daa057c55506de) (w 0x140421680af0afa 0x15343f686f30986 0x17bc3a540af89de 0xdaa057c7f5015e))) (q (q (w 0x12b428a859f11c2 0x2bc34e826d0b02 0x15f43b440af88ea 0x1f0c1f840af815e) (w 0xdbc28885e3053a 0x11d40bc83490656 0xc542fa82f10fb2 0x8c2f1833f08ea)) (q (w 0x11d41724023815e 0xe1c23840af867e 0x17142e383170626 0x144c13789dd101a) (w 0x15f4112426f8b06 0x8dc31e42258f66 0x135c2c185ef1006 0x2aba137c26f09a2)))) (q (q (q (w 0x20342e283170626 0x8a1f8c58313ba 0x8e011811d04de 0x1b1208ec27f0395) (w 0xf220c0c6df0302 0x11aa137c49f00f2 0x28ea13fc387093e 0x18340114471893e)) (q (w 0xa4c07d82ca8047 0x2b343ce87208527 0x17c14f4501834e 0x31602f80c4853f) (w 0x17be5458a2b08d5 0x1412031c0630561 0x1eea379c4e9098e 0x1414261842903a6))) (q (q (w 0xa2c42a87f303f2 0x1d2a3cec0230c36 0x18f43d984790d3a 0x1fec4cd877f0146) (w 0x1dfe0118021083a 0x1602057c60d015d 0x130c057860d062a 0x1f6a057c2a90a0a)) (q (w 0x3a418f47b38c1a 0x11d428284c30f66 0xc7e3ce877f02f2 0x115a3bfc61b14a5) (w 0x16c42168423153a 0x157430d828b0efe 0x127c51844238b06 0xc7e277831e88af)))))) (q (q (q (q (q (w 0x15a4214884f060d 0x130c211861b0516 0xaa42838505085a 0xc7c01186e70d1a) (w 0xb3c0248852860f 0x23d406e86c103ae 0x1b9c37286b504ae 0xc1a12bc31f0046)) (q (w 0xc7c37382570fee 0x158c1c383c284af 0x2be0578256860f 0x23c421f89a91259) (w 0x178c011851111ba 0xc74345822c8847 0x764174468b853a 0x1c4c45184230362))) (q (q (w 0xa7401188f50d16 0x13bc18f80af0dca 0x892057c25702f2 0x89618f81290c1a) (w 0x1d2c12bc60f06f9 0xb92112c023044a 0xf341788a510656 0x2bc19f84750c1a)) (q (w 0x89611285050986 0x892172c0970ed9 0x1a2c1e6422589de 0x89401185050986) (w 0x8962b188608047 0x2bc0b984ef0045 0x130c178825e8047 0x178c2c18a7f1252)))) (q (q (q (w 0x1da212fc60d015f 0xdd218fc76b0a8e 0x304394437d801a 0x17dc05a85608847) (w 0x49a345c5c50efa 0x1c9c17d44b18962 0xf2402683be85f7 0x1a3617c8a6c809b)) (q (w 0x3235ac0f10d81 0x24aa393c433086e 0x2adc10e47298892 0xe6e30b839a8f3b) (w 0x1e9a3d9c4c31191 0x1eee3a187b91362 0x72a3e1c1130e39 0x17ac34a853b0446))) (q (q (w 0xbfc30285c50bd2 0x88e19b86150b2e 0x153c2f5c25f0f89 0x18243e2469582f2) (w 0x1e2c3d847d98f72 0x15cc2b7876d0d2a 0x69c04146958f72 0x1a54111854f0f62)) (q (w 0x28c3e240838f72 0x44c0b286f48147 0x1c420b2c0b501f6 0x24e407580b502d2) (w 0x45408b86f50d46 0x5a614e80fb0226 0x1e9c3dc872b0f61 0x20c05187428d2b))))) (q (q (q (q (w 0x15343dd40838f72 0x1a543dc82190f82 0x20c3ec87588147 0x184427240838146) (w 0x11fe23f88468147 0x1f1234ac4910f35 0x1a52172c48305ca 0x120e0b981230192)) (q (w 0x1d0c1a681bd0695 0xb2400f832b0b02 0x120c3ac829d02d2 0x15cc2b885310392) (w 0x16408a81170d46 0xb940b980fb024a 0x1ec20dec7a70106 0x6f42a285470bd6))) (q (q (w 0x1e9c04182e502e6 0xb960788938837b 0x6fc451831d0f89 0x15f43b6434b841e) (w 0x17ae2a2825e8afb 0x17fc2c781e70be5 0x123c2c0833d0e22 0x72423f82cf0846)) (q (w 0x17ac2978531072e 0x1f142f1857d030e 0x15cc2b8834b0eb2 0x120c07e86228697) (w 0x198402381cf0c96 0x1b840d681a70fce 0x1e142b882170ade 0x2b4416641cf8a8e)))) (q (q (q (w 0x73c3ac8217853a 0x15c40de834b0f62 0x85a0dec7a70106 0xe5c30c41cf8ae2) (w 0x69c3a187e70e62 0x151c0e787590dc2 0x18620e7c5710ade 0x14bc29883970392)) (q (w 0x1f142be81870bd6 0x15cc2b881cf0f62 0x112c41787c4839f 0x2d406487110f36) (w 0x85e0b98123143a 0x3ec10b81690eb1 0x59447f874282d3 0x45408b86a3003e))) (q (q (w 0xfc48241658f4e 0x2e409286930fce 0x5943ac81230192 0x5cc0b487b10a8e) (w 0xf3c0de81cf01f6 0x59604187a70ae2 0x1f0424b89e90f89 0x14ba0b2c7a702ca)) (q (w 0x59437a41698a96 0xd2417884ea82cb 0x178c2ba82ce837b 0x198453f87b0839f) (w 0x73e2b881cf0392 0x59c0bc869b0ed9 0x1f044b981ce842f 0x85c2738113138a)))))))) (q (q (q (q (q (q (q (w 0x85c0de41cf8c1a 0x18344e3832b0b02 0x5943e2857d039e 0x21a041c7a70106) (w 0x126c4f440878312 0x56e0ad83d282cb 0x118a015c02b06e1 0x73e17881bd90d2)) (q (w 0x85e208840f0fa9 0x27c202bc05705a1 0x843a94317862e 0x2a24164434b8ea2) (w 0x1aac0108780879f 0x108e2e5848687a7 0xeb62d183ad0a75 0x11fe08b811506e1))) (q (q (w 0x6609280190245 0x48c093803b1139 0x12d42714483937e 0xc9a247c47308de) (w 0x741b642e785ce 0x49c23384630076 0xfc29a43278246 0x119e2668125007a)) (q (w 0x126e08d85d30fd5 0x126e24d89e90f41 0x181a25ac2a3050d 0x2a408c44cd865a) (w 0x13dc27a83b68233 0xefc525802a8a6b 0xae1d3850d0932 0x15be3a980230695)))) (q (q (q (w 0x24a22b8c4e70b35 0xed22b9c5e30c1a 0x111423143b5817a 0x1874251457d817a) (w 0x14c41ce852e8947 0x163e33d837e873b 0x11ba2d1c29d11e1 0x14c49345eb81ce)) (q (w 0x1af2029c29d1296 0x8a22f9c0d501ca 0x43c35e4229821e 0x3a415f46198216) (w 0x1a403986bc8c3b 0x142c46c819a80d3 0x7b411581ae8337 0xd3c1a482dd1052))) (q (q (w 0x142c00180050336 0x2adc28b821c800b 0x195c257800505b2 0x48c05c80a50b86) (w 0x1052002c50b024a 0x203a052c50b0a92 0xd4374419b8a2e 0x7b639383c8835f)) (q (w 0x3216ec5710a09 0xd3a257c4d909a6 0x25f2119c233045e 0xa6430f4571889e) (w 0xa661bf86710c52 0x17aa110c221050d 0x134c23645eb8712 0x188e24b89e88c3f))))) (q (q (q (q (w 0x192e01880ab06e5 0x1b9232bc68f0699 0xf8427146719596 0xe84006469387ae) (w 0xc6c03743098612 0xd2a037c075086a 0xc6e3af84590c46 0x1d7c1a5c61709c9)) (q (w 0x3ca18dc31b0ea2 0x12d41ae43a18012 0x12d60bb8508886b 0x1d7a272c3970b31) (w 0x140a156c337055a 0x10dc4f346958822 0x9f411383308dd3 0x122425e85d084fb))) (q (q (w 0x682054c0a90156 0x14d424440ab8b0a 0x6ee0dd82248663 0x24c2112c49913d9) (w 0x12d436544bd8c2a 0x12d6261842d087a 0x24c20d0c5870341 0x89c12a45d18a6a)) (q (w 0x27842e842278c36 0x15142f1860d0b2e 0x95618d875d0ade 0x169e2fb85a70be9) (w 0xc6c3ae8255019d 0x9564f283b6819f 0x1ba42dc8637096a 0x186c13e8227844e)))) (q (q (q (w 0x174606785830a8a 0x16e425a843304a9 0x33c2c185450dd2 0x143c3ab42558c1a) (w 0x151439984030a96 0x1b2c0c4825e8807 0x1d2c12a8403051a 0x151406785830ba2)) (q (w 0x97a067c31b0eba 0x9f20c4c55b02f2 0x6243a542558c36 0x186c113425f84aa) (w 0x156c12f81890e96 0xc2424641898b06 0x97e1cb852e844f 0x112c24888010661))) (q (q (w 0x9f618d875d0ade 0xcc6380866d0c41 0x1c02201c07513ed 0x1d440bb88c10e36) (w 0x1214306853504fa 0xc6c3ae856f09ce 0x164c4e1427d8d96 0x1d5c1cb80cf0fce)) (q (w 0x14be0c48755074e 0xc6c3ae856f04fa 0x1d74297856e84fb 0x2584103452f8636) (w 0x81e03d828d0ad2 0x142c10381c91291 0x15a403d83c906f2 0xe5c0c48755019e)))))) (q (q (q (q (q (w 0x9f421e83a70eae 0x1d742b7852f0902 0x183425642078636 0xe5c14481690b26) (w 0x15bc1d387570a16 0x6243aa831b0eba 0x1206103873304fa 0x16242da859302d1)) (q (w 0xe5c240860d0a6a 0x1d541d387570a16 0x14bc13e843d0312 0x1ccc18d875d0ade) (w 0x19b43384169840e 0x10041e080590806 0x26ec24383b708a6 0x12d4380856f02d2))) (q (q (w 0x13e43a8831b0eba 0x1984023836c82d3 0xcc44df84150fce 0x12643728a9d0cd6) (w 0x130c27c875102d2 0x270c2c980cf0eb2 0x142c18d875d0ade 0x18342f189310eae)) (q (w 0x5bc18681890eaa 0x270c4e382650e02 0x179a023c60d0bc6 0x79c41a83b709aa) (w 0x271c4e18265008e 0x19bc38040478c1a 0x97428288c10986 0x10dc30685b913c2)))) (q (q (q (w 0x15bc40087510b12 0x21a067c31b0eba 0x141c4dc84c315aa 0x1d5c052850512d2) (w 0x33c2b485550e66 0x1d44156874b02f2 0x14d41f585891002 0x1d34306804709ce)) (q (w 0xc6c3ae856f0eb2 0x63a023c1890eaa 0x16744e140cf851e 0x11c2b784f7008e) (w 0x270a023c31b0eba 0xb320b4c59d09ee 0xc1a0c4c2a5022a 0x25720c7c06d074a))) (q (q (w 0x3c1d0420781ce 0x11e023875e84bb 0x10c2132c60d1335 0xd6213ec60d0bc6) (w 0x128423642ad9026 0xe2423f84ce860f 0x85e2068216861b 0xc6e087810b0d65)) (q (w 0xcc637780c10e15 0x29aa1b6c01d06fd 0xcb4314437f81fa 0x8c3ba43a1865e) (w 0x115442b43b78f22 0x115622888868863 0xe460e083910a51 0x11b614e88b10495))))) (q (q (q (q (w 0x11fe39d80210e79 0x1eaa1c6c38d0a45 0x972240c79f0042 0x1134237846b09a6) (w 0x86e151821a88df 0x682256c0dd0d69 0x3040bd41a1870e 0x12d6307867682f7)) (q (w 0x12b2267c1130c31 0x183427544ad81d2 0x13e62ad86e889d7 0x8da214c61b0851) (w 0x186c1f842378c1a 0xfd605c83f487e3 0x119a14cc3690531 0x36c40443698a8e))) (q (q (w 0x27412d809488cf 0x151c3db409d8142 0x3243af40a18f7e 0xe14055425b8df6) (w 0x1edc2a687488157 0x14d610f89368a5f 0x15be1b983751525 0x1e8c2e8c0210f2d)) (q (w 0x8ae115851a8bcf 0x296228dc1130495 0x8c3cc461981b6 0x105c0e546218042) (w 0xb2c151802d107e 0x1d24011873a882f 0x18de0c286dc8c53 0x13243128a810241)))) (q (q (q (w 0x3fc0828059003a 0xde4091812708c6 0x11043c887c5108a 0x116408d84a50a8a) (w 0x3fe3e4800708ea 0x11420684c50cc9 0x1f4c28387d10a0a 0x11043c887c508ee)) (q (w 0x110423d4045818e 0x11427684e90ca6 0x1f1407f80c70176 0x1160b984410f22) (w 0x1aea05dc18d0609 0x3fe11480e501aa 0x24fc4bd82350065 0x94a019c6bb0286))) (q (q (w 0x15b405041058a8a 0x4140d981b50066 0x1c27783d10a8a 0xce02286fb0f92) (w 0x1efc38f839710d5 0xcc3a4852f0a96 0xce22087c9000e 0x1dca022c07505b5)) (q (w 0x261401941059552 0x50a019c0330c22 0x23fc0a9412190be 0x205c45882e68453) (w 0x94e22782a10c5e 0x23fc47786c30d75 0x1e841148253053a 0xcc3d081d50066))))))) (q (q (q (q (q (q (w 0x94e02582ce83ab 0xd4c12983fb0d75 0x1e843bb82bf05ca 0x94e09d813d0066) (w 0x173c150820705b5 0xcc3d0813d04a6 0x75401987a1093e 0x173c4b987ee84a7)) (q (w 0x4c427781670c3a 0xb6e01987a104a6 0x75440287e10285 0xeba172c0330f42) (w 0xf2402a82e78aaa 0x11cc1eb83fd0782 0x173c1608951091e 0x11d416d830f05ca))) (q (q (w 0x7541298131025e 0x247a098c0330f42 0x1aea103c2070b9e 0x127c40289d913f2) (w 0x75401987a10262 0x50410381528263 0x29b20a0c0e90276 0x1c9c1e041d58656)) (q (w 0x115c402804484a7 0x27a022c0e9027a 0x1dcc04a83fd1126 0x4c40ca8535091e) (w 0xbc0d781570d26 0x1eb4542841b05e2 0x42c08785a5115e 0x8a40a98113053a)))) (q (q (q (w 0x114097816701d2 0x1b72017c49f0282 0x5643a4818b056e 0x3840f98691114a) (w 0x146c26184cb0e2e 0x44c165832b1282 0x1e8401987ad053a 0x233448d4045805e)) (q (w 0x139c03c89ed03fa 0x10b415b85050dba 0x5e408987490a12 0x3fc56240958932) (w 0x1e8401987ad0226 0xcac0228095005e 0x44c14e82cb059a 0x1e8401987ad0ee6))) (q (q (w 0x126453a4045805e 0x252c02240958222 0x1e8401987ad0226 0x136c048402f805e) (w 0x2462a389de808b 0x3fe12184090b21 0x1a3a098c8f90cad 0xe3c239414191f2)) (q (w 0x476144811c82a7 0x5661d480791561 0x172c515802910c1 0x8a643d863e83fb) (w 0x21fa121c5550445 0xbb216dc1cb1122 0x11f408187290032 0x7da172c4ef02e6))))) (q (q (q (q (w 0x882012c01d004a 0x886145831304aa 0x186c11082e106b9 0x133c3e742218626) (w 0x243402342558b4a 0xbb61b787a485c3 0x13f2182c313008d 0x132c3d0431381ba)) (q (w 0xe3e01185d086a7 0x11a1cbc4f712e9 0x4bc10343d18d92 0xa74542412f8266) (w 0x1eb401987a08267 0x10261bc85fa840f 0x206a206c497040d 0x51e2f484f5028e))) (q (q (w 0xefa20dc4f51231 0x103c28443a5874a 0x11064928482881f 0xf6221ac4350ad5) (w 0x95c21a4457822a 0xbc37d447786be 0x206417f8a0e88f7 0x1c422b435d86ba)) (q (w 0x3fc2c8809f07b6 0x10f42db85b50ab6 0x1a9c4a5802f0326 0xc3c188861505be) (w 0x9840ee8303050e 0xa74493890d04c6 0x14c1ae8926805f 0xa7401783370c2a)))) (q (q (q (w 0xbe0238221008e 0x1e92038c8190869 0xe3c3d140ff8c42 0x19a41fb836c83bb) (w 0xbcc27942218dc2 0x98e24d86ec84c3 0x1c2a143c52705b5 0x243a16fc7090042)) (q (w 0x7c0234303866a 0x135426e8780803f 0x112c249846a8623 0x342578152866b) (w 0xd764b1804682a7 0x1c2a1b6c44d0c3d 0x6bc177438f89b6 0x1d9a0d7c98b01e2))) (q (q (w 0xdf2177c7650042 0x1274206437d8022 0x10361c4812a87b7 0x15e222bc6430be9) (w 0x139c2bd448389ea 0x13540b48578891f 0x38c42c449389ba 0x136424884668937)) (q (w 0x1624241847e88cf 0x183c1af85f908ae 0x12d404b84578bc6 0x208a252c7490986) (w 0x20d42bc44dd854a 0x12d404b831909ea 0x1cea274c7490c1e 0x115c0b784d71182)))))) (q (q (q (q (q (w 0x25c27384f50af2 0x13a437f8749096a 0x12d627388e688af 0x1d22274c8af008d) (w 0x25e25284b5012e 0x1bfc3a48a0908fd 0xc9a04bc457012e 0x96451084cb0c62)) (q (w 0x115e37187430dfe 0x120a252c55514c1 0x120e0b4827d04ca 0x12d624f83870bdd) (w 0x1812077c0ef008d 0x11a276c59f14b6 0xa8402340e181c2 0x1e1c25f82b28543))) (q (q (w 0x12fe1a4834f0492 0x13ce3e280230f35 0x1e1a18bc61b062d 0x48a27ec17d0182) (w 0x6c4023451b9172 0xaf615e80468363 0x11a160c2c1008d 0xafc023452f8f9e)) (q (w 0xc3e1878046857f 0x11a074c0e9008d 0xb1402342c38586 0x3ce15480f2858b) (w 0x11a075c0eb008d 0x37402340d581aa 0x396072804681bb 0x11a078c0f1008d)))) (q (q (q (w 0xa7402341b7836e 0xc8e1548322853b 0x11a185c30b008d 0x6fc02341b98372) (w 0x7060e08046837f 0x70a29ac7e3008d 0xaa40e341c38552 0xc961548324838f)) (q (w 0x11a15dc2bb008d 0x228c023431d863a 0x7ce0f980468ad7 0x11a2b6c8b1008d) (w 0x91c023422d845a 0x83e1078046848f 0x11a2c8c91f008d 0x1a74023426d84da))) (q (q (w 0x173e41880468b6f 0x11a2e8c7e1008d 0x2764023429b8536 0x17d652b80468bdf) (w 0x11a2fdc8a5008d 0x284402345ed8bda 0x18761548a2a8c1f 0x11a30fc979008d)) (q (w 0x21e4023453f8a7e 0x3de07b80468c43 0x11a317c96f008d 0x254c02346318c76) (w 0x2e154800a8c77 0x11a2d2c5a5008d 0x278c02345e18bc2 0x195e154866c8ca7))))) (q (q (q (q (w 0x11a332c713008d 0xe2c02340d981b2 0x182630480468717 0x11a0ccc199008d) (w 0xaa43f2436b86d6 0x15c62b880468cdb 0x11a337c817008d 0x168c023405380a6)) (q (w 0x96e154825a8b47 0x11a236c46d008d 0xaa423743918722 0x12b6256804688df) (w 0x11a12ec2a904b9 0xaa40fe4045808a 0x95612a804683fb 0x11a099c133008d))) (q (q (w 0x17cc023447b88f6 0x4be09780468be7 0x11a189c313008d 0xaa425a4047835e) (w 0x11942e088b2835f 0x1e6200dc01d0036 0xae200ec79f0432 0xef210ac0cd042a)) (q (w 0x1e92154c53d11ee 0x1e0a00ec01d0042 0x12443eb44b59446 0x261c50146718896) (w 0x19a633487968cef 0x180a115c22f0455 0xca117c5e909ea 0x13fc0a840338042)))) (q (q (q (w 0x16142ad852282a3 0x8fc0e144ff870a 0xbe41c787ac847f 0x158c0dc852a871f) (w 0x1a4607485ce8b0b 0x1d9c34883050f59 0x7b62ad81ec860b 0x1eb43d5883713d1)) (q (w 0x16962d284ce8d3b 0x16c646787450b61 0x9a413a809b0da5 0x1a9e2b987a28137) (w 0xc14538832b04a9 0x95417885ce84ab 0x6fc107425581d2 0x173c07284cf0ad6))) (q (q (w 0x384385430585e2 0x173e0b3816d026e 0x173c1a4832b0a5d 0x1a607b8069060a) (w 0x1a408785f30c41 0x62c51940698372 0x169404386d301c2 0x3de18280690e7a)) (q (w 0x1b4c03385f31465 0x1a439e85a5010e 0x173c5464067860a 0x26a027c04f059e) (w 0x132c1a7815500fe 0x2d42f9804f0306 0x16943ca8067026e 0x95418280690e7a))))))))) (q (q (q (q (q (q (q (q (w 0xd22027c0f70e16 0xa7402781671042 0x1d9a027c3050b4a 0x1eb2027c04f005e) (w 0x1eb2033c33706de 0x19c038876706be 0x19e3b38615066e 0x1d9a034c0e308e1)) (q (w 0x127c3b1407f871e 0x138a04dc3fb0806 0x156c0d740f787fa 0xff4219837c826f) (w 0xfec226809b02ab 0x107c1be4137826e 0x158c3fe83c507fe 0x11342e5849f070e))) (q (q (w 0x4dc04d83fb0806 0x4dc0aa85f4826f 0x26e1fd844d0136 0xf241df806b06e5) (w 0x1a40fc8508826f 0x10f413f842d0986 0xfec2f5855b026e 0x1a61c3849f0136)) (q (w 0x138c1de85830719 0x1b7c54f86c68137 0x1b740bd86fa826f 0x5ee0c0850882ab) (w 0x4dc02c806902a9 0x10f4219809b09a2 0xf141df842d07fa 0x130c2ad8069070e)))) (q (q (q (w 0x28ec3258a14826f 0x2ac271844d096e 0x8c34983af0aa2 0x1c5a0aac13708ea) (w 0x26a00ac6a1002a 0x156c1c388010f52 0x5fc42e41818d42 0x540c086fb035f)) (q (w 0x1a41c38521016a 0x1bba00ac4c30ab6 0x54198870b035e 0x156c034838702aa) (w 0x7f451d40158986 0x5561c38077004e 0x1f220d7c1ff0385 0x60600a81811226))) (q (q (w 0x2ae1eb80ab075d 0x16ca0fec0150f91 0x109c09589af035e 0x1c943ad88db0062) (w 0x7f43d4878d0b06 0x1be409b855b070e 0x60400a87ab00d2 0x6bc13987c8835f)) (q (w 0x16ba00ac015070e 0x109c34985830c2e 0x86409583af0772 0xe1c09b8181002a) (w 0x13fc27140158ab6 0x11bc51d878d0b96 0x1a41c3801504ba 0x113c37580f2802b))))) (q (q (q (q (w 0x5423584730b96 0x562ad8069070e 0x13fc0368a4d0021 0x172c226861d06ea) (w 0xe1c23588d70c32 0x63a095c0150ab6 0xdf430e83750866 0x4de2ad8387089e)) (q (w 0x60600884330749 0x10f4367818510b9 0x36c1b986c1077e 0x1a409b8a3b016a) (w 0x136426981810986 0xe1c2ad80150256 0x63c0aa81ec831f 0xe1c00a812b09a6))) (q (q (w 0xe2c1ef40158ab6 0xdb42e5837d0302 0x156c07788591476 0x4ae1c380150ae2) (w 0xf7c1ba809b08d5 0x542b8855b07b2 0x1320aac12b070e 0x17420c0c181086e)) (q (w 0x5520c7c38b0b96 0x540c783870302 0x173417141558ab6 0x542b8855b031e) (w 0x7e40934181870e 0x1b6a0d7c42d02f6 0x1640d741ed8a66 0x4ac0348181078a)))) (q (q (q (w 0x11ac2618a3b016a 0xf94026843d089a 0x542b8818f02aa 0x22e20c0c3870ab6) (w 0x5ec284816706ca 0x148c15d85ad0b56 0x10b421e818110c2 0x28ec23584c3009a)) (q (w 0x63c0aa844d07ca 0xe1c00a85710256 0x1b1200ac55b00d2 0x1424026c17302ee) (w 0x1a4026412b80d2 0x154c377404d887a 0x5ee0ce874882ab 0x113441580b50dba))) (q (q (w 0x4ac02681550986 0x54248842d087a 0x8fc291415580d2 0x55439383bd10c2) (w 0x10cc21b855b070e 0x10cc21b83dc82ab 0x1b740bd847a8303 0x5540c089fd016a)) (q (w 0xe1c09584c3009a 0x20aa026c43d085a 0x18426881851356 0x1cf435586d30b96) (w 0x160c01185230dde 0x156c0348387009a 0x10dc21e80150922 0x18dc37d404d8866)))))) (q (q (q (q (q (w 0x136c268809a8257 0x1bbc0c286d28137 0x1a2a095c12b0046 0x9cc2c28523033e) (w 0x5562ad83870b06 0x130c0aa84ef0f59 0x13421685090a0e 0x54248843d0256)) (q (w 0x11341be404d80d2 0x124168412b889e 0x15a025c3c30096 0x6fc295405580aa) (w 0x1dfc03f40578b0e 0x10ac04d41558f5a 0x2043068a7f0b5e 0x156c1c3858304ca))) (q (q (w 0x26e22681368103 0x9dc15683251195 0x17a426984b30972 0x8c37d41378b02) (w 0x5424886ef02f7 0xcc415c418180d2 0x8c26d819f02aa 0x1a41c3858304e6)) (q (w 0x13400a84910ab6 0x61645387ac82ab 0x12440c081550986 0x12440c24155802a) (w 0xe1c13986fb0986 0x1bea0c0c01500d2 0x240c165418580d2 0x109c212860b0b92)))) (q (q (q (w 0x2ac2c08137001a 0x70c00480290786 0x134248855b070e 0x5540c0801500d2) (w 0x4de2fe8a068157 0x26bc29185b90b9a 0x87c0d08587046a 0x1342ad83870156)) (q (w 0x13404081550302 0x20447687ac8157 0x5424884c3009a 0x134040802f0ee6) (w 0x167434f40ab8156 0x4dc2dc415593a2 0x14ac2e68235135e 0x10640d085870a46))) (q (q (w 0x1342ad8387043e 0x12e02a804a826f 0x1b413380510785 0x70c2cf827b03a6) (w 0x173415188610396 0x1342ad83870096 0x70a028c1370b02 0x46409b8581082e)) (q (w 0x1a400a849100a2 0x5560aa83ae80ab 0x21820c0c615132d 0x14408c8055005a) (w 0x54248855b00d2 0xf0a016c1370b02 0xc4013886102aa 0x156c1c3802d0012))))) (q (q (q (q (w 0x160402680150922 0x143c1434027826e 0x11a42ad8137004e 0x109c1ac4027802a) (w 0x2401483c313a2 0x4ac04d85870746 0x218429184ff0b8e 0xe1c013877d1056)) (q (w 0x13400a84910ab6 0x160402540278156 0xe2c22783750053 0x2ac026877d1056) (w 0xa741c3855b00ae 0xa4189402d804e 0xe1c2ad8057009a 0xa60168027053a))) (q (q (w 0x9cc29182bb0c8d 0x2ac2ad83870b06 0x9e014802d004e 0xa641582bb0bed) (w 0xb639284330101 0x148c2e285cb0052 0xe1c3e4858304e6 0x5424e80270ab6)) (q (w 0x1274013802c8053 0x127401387c9002a 0x13fc095402d802a 0xb41c3882b0efa) (w 0x6ec481891a8063 0x13fc1d1809b0012 0x1f7c415877d0062 0x12443d58069070e)))) (q (q (q (w 0x12743f58187005a 0x9c22c87e90052 0x186c0b54029802a 0x156c01687c907e2) (w 0x12740138029070e 0xd5c1724015802a 0x178c2ff8574804f 0x7a455f82b48053)) (q (w 0xc60198628805b 0x190a025c0970e69 0xc439e848302d2 0xd2c3a340318e92) (w 0x1d22018c7490062 0x32c0de404d94fe 0x115c265840e80a3 0x156018873b0dfe))) (q (q (w 0xdfc092805b1371 0x1a2419380c70d32 0x704161405787aa 0x20617c81bc80b7) (w 0x118c1f680c7088d 0x188c3a4409b88c2 0x1bda08cc7470157 0xe4429480cb033e)) (q (w 0x137c35284070802 0x106c4c783610b96 0x1cec24c811313da 0x134270847f0dfe) (w 0x20437f41378062 0x664018873b04b2 0x130c46084e7026e 0xc402684e10e76))))))) (q (q (q (q (q (q (w 0x1d2209bc6ff0306 0x4de09b804d0926 0x1cf20aac8a10585 0x134261813711da) (w 0x10dc015404d8096 0xfe427b85cb077a 0x126404289bb029a 0x79a015c555074e)) (q (w 0x10dc2c4883509da 0x16541ce40858af2 0x198c33e86af026f 0x19ac217817512d2) (w 0x1d042ef850b0a12 0x1cec39b87430056 0x11d4026873f0062 0x104431a41198232))) (q (q (w 0x1d0c2ef85090cd6 0x142c018873b0e6e 0xac026873f0e82 0x25c39a81790232) (w 0x212015c0ab0e8e 0x1360b4860d0bc6 0x5242cf85a90395 0x114427a822f1092)) (q (w 0x1d24306804d09aa 0x134019873c809b 0x1cea026c0310e76 0x152042c0310066) (w 0x21439e89cb0056 0x60c018873b0996 0xae025804d0dfe 0x163a018c33f00cd)))) (q (q (q (w 0x1994015404b8c5a 0x155421e89ae809b 0x2161a9871680ab 0xaa04bc20d0055) (w 0x6e401540ab8516 0x254318878e8233 0x159c01540958932 0x44440d8a028293)) (q (w 0x82401541118ade 0x135c268801082d7 0x6761fe85b4831f 0x13dc1d685c50979) (w 0xfe41d384228343 0x6e6089820e835f 0x10d20ddc58b147d 0x10a41f981a90606))) (q (q (w 0x17740fb41c1862e 0x1d3a0e1c1a71102 0xec1a484fd0492 0xbe40938123069e) (w 0x101c35541e98182 0x1f1c0e541fd8966 0x16242cf85110256 0x135c35541ff86de)) (q (w 0x14540fe42098966 0xf34306826d1006 0x8362db81fd8b02 0xc4202dc0eb00b5) (w 0x12542b740eb89b6 0x8fe29f802a843f 0x233c2b981ff1005 0x178c0dd81a906be))))) (q (q (q (q (w 0x6ee35d861b07be 0x1af401185190ef5 0xf641f283df043e 0x136c07941ff8d76) (w 0xd2c3bd421f88d6 0xf641f283df0046 0x232424642498d76 0x2d4261851b01f6)) (q (w 0x61c1b9832908d6 0x1ae41ba81ff0d82 0x1aec1b880450376 0x1af424882490d7a) (w 0x87c19440458492 0x92435e80450922 0xdd435d837103fe 0x1a8c0b98440808b))) (q (q (w 0xddc1b8865f0d52 0x1aec02286b30192 0xf4c24c856e8377 0xf7c1ec83e5008a) (w 0x15a401541ff8d76 0x1a1431c84be843f 0x7fc0dd86c08493 0x105428b82488377)) (q (w 0xac12b86b9030e 0x130c26484c50bb6 0x1afc28585470376 0x1b04064860d07f2) (w 0x188c354878f03fe 0xd9c1bb86a30cbe 0x1aec1f283d306e2 0x11435983df07b2)))) (q (q (q (w 0x6ee26183cc808b 0x13ca0ffc033076d 0x3fc00e42498066 0x54e0768152803b) (w 0x60212ac49f0bd5 0x540cc41818672 0x2c614e80b08333 0x2a212bc3210ce5)) (q (w 0x12640ac40a9815a 0x54627d8150815b 0x6a0acc60d0b61 0x142c1b4401b818e) (w 0x966140802a818f 0xaa12ec2830055 0x6cc0154267850a 0x6c60d8802a8367))) (q (q (w 0xaa139c2790055 0x155c01542798aba 0xa06146802a84ff 0xaa13dc27b0055) (w 0x1f4015407b80f6 0x1ce039802a80fb 0xaa036c06d0055 0x74c01541b7836e)) (q (w 0x76e0ed802a83a7 0xaa0ecc1d90055 0x1dc01541b5836a 0x75e0eb802a80ef) (w 0xaa102c2050055 0x82c01542038406 0x78e0f281e28057 0xa420e2c1e50389)))))) (q (q (q (q (q (w 0xddc2d141e583ca 0x11635d804506ea 0x1ae2105c0ab0055 0x4d404b428383ae) (w 0xcdc30a8070826b 0x1c619b8070850b 0x14ea143c9590591 0x9fc1bb859706e6)) (q (w 0x14042e080928517 0x219c10340938562 0xb32146c56508ea 0x9ec13381cb0546) (w 0x5aa148c06d0056 0x6cc0d442ad80fa 0x66a158c16b0592 0x110426484c5082a))) (q (q (w 0x7a20cdc50b030e 0x7a606082f90962 0x7a215ac1d70089 0x1e443e2817d82fa) (w 0x179418c81e08577 0xb0e133809683c3 0xb8e133827b0395 0x89a172c39b1019)) (q (w 0xf841eb8475106e 0xc0e0eb89f4844f 0xc16004849f0819 0x1244417882d0969) (w 0x1c6a188c44b09b6 0x76449343218c1a 0xc9e06b813a864b 0x2a6c09f810f0089)))) (q (q (q (w 0xc9e0858326827f 0xca637d80230dd9 0x11d409480230039 0x3b406d80448253) (w 0x15340f5804a81b7 0x3b62578a228097 0x3b44dd84d3028d 0xcf40f141478ce2)) (q (w 0x143415281890596 0x1d403e806b008a 0x1982035c113027a 0x208c0e485c91276) (w 0x15020f5c33714c6 0x27a0edc3ab03b6 0x65412e808d0876 0x8f4202809e84bb))) (q (q (w 0x87c140802b0792 0xb2e0ca843907ae 0x71c0e582a30561 0xac0b5825904e6) (w 0xb8a0b5c27f03b2 0x71e33f802b0546 0x218a12cc81b0605 0x4fa158c3850ab6)) (q (w 0x6dc162413f9556 0x86c015430381ca 0x72a10dc2cf059a 0x160415182cf03a6) (w 0x9fc01542a38496 0x42c26e42cf83b2 0xa460eb82908663 0x81219cc1490bad))))) (q (q (q (q (w 0x2c21a9c2c90e8a 0x2c618782e103a6 0x13b2170c4f508bd 0x84c2f8822d07fa) (w 0x8ba109c5e30b12 0x84c116863d0b3e 0x1d92187c35f02d2 0x130c268805180a2)) (q (w 0x29fc25d870305e2 0x15cc187835f02d2 0x18f4132805086af 0x1c0c17884c306ae) (w 0xd7c0b48a7f0976 0xe52028c573061e 0xc3e200863d09a2 0x30c44f825f0b31))) (q (q (w 0x434244425f9172 0x1d9412f86e70932 0x13d411784d10b26 0x43625d870308a6) (w 0x97e24c807d0791 0x2cc175891d05a1 0x97c373800b113e 0xa042c982a703f2)) (q (w 0x114c2dc85af05c6 0x32c3b4850b0a8e 0x87c005c7650e06 0x9942c4821307fa) (w 0x151c285810d0c7a 0x5a425d80510ed2 0x18f42c488aa8167 0x1dac2cb827f045e)))) (q (q (q (w 0x1440b4830f0166 0x5642fc40b3808a 0x9fc117863d0b12 0x2a12fc1690b2e) (w 0x132c06580451546 0x79c21b87650e06 0x16243b581590b3e 0x17e410f82650426)) (q (w 0x9f2005c25f0b12 0x2cc005863d09ea 0x189a005c05102d2 0x2ce0d380cb0996) (w 0x1dac285810d04f9 0x5a42f184f51262 0x43602887690a9a 0x1d9405983210e05))) (q (q (w 0x43431e82650426 0x1440b487690016 0x13943f3400b808a 0x5cc064812301f6) (w 0x13d42288224821b 0x1d94268827c83cf 0xc7c0f386e7021a 0x41c06885930ed6)) (q (w 0x3462f184f5045e 0x6cc13381cf0489 0x32c2c4845f011e 0xc8438180b30996) (w 0x25a047c2650eca 0xa8c0d98267043e 0x140a039c11300e6 0x3f444e8065085e)))))))) (q (q (q (q (q (q (q (w 0x1b9c50e81270202 0x5bc04784e700e6 0x1c0c06584cb0166 0x5c3b087690eca) (w 0x344006832104ca 0xb8c154401782d2 0x1c0c059827f11be 0xdbc2cb833b0642)) (q (w 0x1da413287650426 0x1ce2cb822f02d2 0xd7c17f819d0bf1 0x8bc008858900e6) (w 0x1a52047c1690b2e 0x189c0d6889d09e2 0x1f72068c16f0a16 0x12ec3ee4107831e))) (q (q (w 0x41c3b280b30e06 0x2ce0d386e10afe 0x1c0c32b84cb0379 0x3c14183b10cfe) (w 0x17e452f82f10012 0x1da4047876b0166 0xb84008400982d2 0x5a4004858b0b12)) (q (w 0x1c0c06580d08013 0xdc00484c30976 0x23c3b5831f0eda 0x260b480510ed2) (w 0x76a007c01f08f5 0x1eda047c21f0b2e 0xf72059c7a1002a 0x3462cb80f9045e)))) (q (q (q (w 0x2adc527824d0531 0x1404482804b018a 0xfdc39783f502e6 0x7c0d3872d0dc2) (w 0x153423a87c50f22 0x7aa025c7b70a16 0x1efc02586fb0226 0x5433887b701a2)) (q (w 0x165c0f1404b8f42 0x208c2e481810c0a 0x34619b8ac30226 0xf742c384f504ed) (w 0x10f427c88b50b72 0x156c29986dd051e 0x14b42b0807081f3 0x41c12187be820f))) (q (q (w 0x32407c87b7034e 0x3e622c8207005e 0xa1a083c1b10409 0x117a086c59f03a6) (w 0x34022418193e2 0xad2006c0130022 0x15aa008c21b0366 0x45c32940138362)) (q (w 0xc74009411783ae 0x63e12381fc8027 0x2be3068279015d 0x63e2db860d031d) (w 0x1c5a0cec4a90955 0x1a320d6c6fb0576 0xd7c03841b38656 0xa8c0088096839f))))) (q (q (q (q (w 0x18540e786fa83b7 0x1c4086821083c7 0x964022410d866e 0x126403580d301be) (w 0x34c165830881bf 0x4d40da80110e0a 0xa8c20d821f04ce 0x1f40898aa700d6)) (q (w 0x162c22f40118932 0x27ec00685f909ea 0xc841d8860d02d2 0x5d432a40d38df6) (w 0x25c4080837f00ca 0x49c3c3801b8036 0x34c06482610f9a 0x19611c84750106))) (q (q (w 0x49c3c382610035 0x19432b86df0a36 0x8e423a808302f2 0x5c005401b86a2) (w 0x1dcc20e80510012 0x11d4041801b0013 0x13540c0400b8022 0xc841d8800d09ea)) (q (w 0x29b2008c60d02d2 0x2d417c892f0de2 0x44c06f806b0e12 0x1e8200bc7650932) (w 0x1dd40f487090022 0x5c376879b030e 0x1e8a005c00b0eca 0x2bc01588cf07ce)))) (q (q (q (w 0x81c134832b0c1a 0x87c0bc834f0692 0x4da00bc07d000e 0x18e455d86810d6e) (w 0x6e2858517082a 0x81c2b987a302f2 0x1e9c3d2801705e2 0x145c0d54017800e)) (q (w 0xec05787a30036 0x3243e68127040e 0x1e9c00b86ef030e 0x5e11c80070f4a) (w 0x1c2c10383b10ae5 0xd4401980658f46 0xcc353820681bf 0x151c06f413585e2))) (q (q (w 0x37c00e87be81bf 0x81a00bc00b002e 0x5e005801705de 0x2ba00ec31b0545) (w 0x2be3d0879702f2 0x1c241d881bb11d9 0x164c56840df8f42 0xcac13488cf0056)) (q (w 0x60c17c8a6d0f26 0x87c3d0860d01be 0x1e5403e8799015e 0x2be00b800b0eca) (w 0x27fc47683ef004d 0x1bb43ca879b0f32 0x2c00b8765015e 0x3414e84548017)))))) (q (q (q (q (q (w 0x6641098511002f 0x92a057c1690c1a 0xa742fd860f139a 0x1a3c4d2819a81bf) (w 0xd3c196822b1052 0x105428b89690692 0x116c04841378a16 0x11741ae40919306)) (q (w 0x2ad42e180910882 0x1e7416a82d305b2 0x145c20a813705e2 0x52c06f87b70a16) (w 0x5e423d89690f22 0x5740a880568123 0x272c2ec850909e2 0x24438b80850186))) (q (q (w 0x1e4423d817912d2 0x1c041800b015e 0x2460d882c280af 0x48c02c80fb041e) (w 0x2bc3df40c3824e 0x1dca02bc00b00ae 0x15e0058057015e 0x15c003818f040d)) (q (w 0x17340aa40578016 0x37e295852506f2 0x1341a981d303e5 0x4de14e82790232) (w 0x54600580af08f5 0x15c05781370141 0x75429741378016 0x1342ec82f101f6)))) (q (q (q (w 0x25a050c0a10e2e 0xd3c093826900b2 0x13411f82f1016a 0x4dc050404d8232) (w 0x2c02b8151015e 0x28600580af0ee6 0x3fc0cc85470f45 0x15c00582070042)) (q (w 0x2bc3d040218142 0x1ca202bc0210016 0x6431f8449000a 0x16063810314ce) (w 0x72050c1830de5 0x80a00ec1b1036e 0x1972057c2c70e8a 0x1b84334823307ee))) (q (q (w 0x21428241198eea 0x364185879509de 0xc6c13d82e30606 0x5e400e82a3012e) (w 0x1d94005807d0122 0x7610f80570042 0x1360bc821f0099 0x1400c83990451)) (q (w 0x151c3ba814b0206 0x163cb8795018e 0xd3c1a4822b0d1d 0x2dc05f82fb0c4a) (w 0x31c28b80050e12 0x1e5c2a3850b0186 0x743768179009a 0x1dd43cc8057043e))))) (q (q (q (q (w 0x2c01087650f36 0x2e0b986fa800b 0x48a00ec4f50019 0x9a010c2b30526) (w 0x44c0ed40278fa6 0x78c026c07d0662 0xd7c10380ab043e 0x15e002861500e2)) (q (w 0x59c02b80c90041 0xcdc038836305e2 0x8600286150156 0x1c402bc35f0f41) (w 0xbc00286150042 0x16040fd4005800a 0x1f4156802b046a 0x200a010c1d904fe))) (q (q (w 0x165c306863302b2 0x1cc117863c8057 0x165c3b9841d02d2 0x165c0ec84a480e7) (w 0x9fc0154091800a 0x2460488005040e 0x185411781a10019 0x8bc00640978b2e)) (q (w 0x2fe0b4860d0426 0x1b603680770515 0x165c13f88f7012d 0x41a03bc0ab0c2a) (w 0xb2419d858105c6 0x25e13f829d03b2 0x30e1a686490691 0x1e4a063c1790261)))) (q (q (q (w 0xed43a740d982da 0x1e1c34780c2820f 0x40402f86250c56 0x5cc091812701fa) (w 0x110c02e862480bf 0x2ad402f868f0172 0xd6c17b8187018a 0x1194527838080bb)) (q (w 0xed40018445014e 0x57c02187d30212 0x10e33a8641032e 0x119452784c90701) (w 0x2f4222857d052e 0x6bc3df40038006 0x584273805f938e 0x10631588510082))) (q (q (w 0x69406680251159 0xcac0218040804b 0x1060198083032e 0x6bc2ca85370f7d) (w 0x58427384f1138e 0x7d401d803f0072 0x1adc19584990082 0x3644b481450cb6)) (q (w 0xc012862b0c8a 0xcb4197865902f2 0x20c3478675032e 0x70a012c0910066) (w 0xd3c01281350036 0x1a3c326832f02f2 0x9604880330106 0x1964020800103a1))))))) (q (q (q (q (q (w 0xe632680330106 0x10fc07a871d0e31 0xabc2058465001a 0x7bc3918381033e) (w 0xec20d85050fa6 0x2442a680fb02be 0x58408480010932 0x141428387230826)) (q (w 0x126401c805f09ce 0xc1a78969028a 0x65c195817906a2 0x1a3c33a86410cb6) (w 0xcb419786590c8a 0x2442a580330106 0x942a6835100ca 0x81a000c0910066))) (q (q (w 0xdbc3db402585da 0xe6048854d0e32 0x5e41a789cb0601 0xee23d826d09ce) (w 0x1bec4e3848f0dbd 0xec00086ef01a6 0x20c19583a10cce 0x2aca000c32d0066)) (q (w 0xbc40dd403b85ee 0x139c0bc834f0a0a 0x401d847b04da 0x24411c805c8003) (w 0x271c247870e8077 0x9439587bf0022 0x20c01d854b0072 0x267a01dc0910066)))) (q (q (q (w 0xd3c063821d0996 0x16c4e6403f82e2 0x81c38b829d05a2 0x72400f80418ae6) (w 0xfc128823103e2 0xcc041834f05e2 0xfe01d81710122 0x940cc872b0f7d)) (q (w 0xec01f854b0072 0x244196832f0002 0x22000c0330656 0xee01980670106) (w 0xfe20e836f08ee 0x2b0c53284991495 0xfc37d877301a2 0xcc033841d0122))) (q (q (w 0x1cac02887be807f 0x1074048854b0072 0x10e008870c8073 0x16e04880510bb6) (w 0x16c02ec0f90ee5 0x5cc2bd85050986 0x32420e803300ce 0xfc064815b0122)) (q (w 0x401980670072 0x16dc0dc405b8656 0x17202fc47b0346 0x17c20e801f00a2) (w 0x176048803300ce 0x1a3a000c00100b6 0x1da202dc32f020e 0x177202fc2230e56))))) (q (q (q (q (w 0x69c44081f7049e 0x29e019806680cb 0x271c0b482130039 0x4524401d8c1a) (w 0x1dcc07c803e8173 0xfe02e841d0122 0xfc1b781cf0011 0x1c041841d00ba)) (q (w 0x1dca01fc0b90013 0x1cc01d40bd866e 0x1074028833700ba 0xfc05c803b817a) (w 0x3e05f800e807f 0x401f8a4900cd 0xec0044001800e 0xee00380670013))) (q (q (w 0x1514395802b0f6d 0xe201fc0910a9a 0x151402f876b066e 0x29c048854d0a96) (w 0x600080b90073 0x1464e387b314fd 0x44c24c8ab1078d 0x34c2ad8079087a)) (q (w 0x1a3c02d88f9006e 0x85402887170dba 0x9d404183430682 0xde1a8823904e2) (w 0x2af2028c17900a1 0x1bea02dc113015a 0x156c21e805b11f2 0x5e41a482f30caa)))) (w 0xdc02887170dba 0x9d4003808306a2 0x413582710472 0x378122))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,116556353413168),(1,1459213012069326867),(2,126458065264680),(3,66527433515093),(4,7933054781343543238720),(5,16912678945),(6,14631420108),(7,8781677118004058816553),(8,16980304029),(9,139099831173160),(10,1876181),(11,9335070433024144932916),(12,17593863946245),(13,2150192940648814908760484408107040),(14,139102650875956),(15,1026867997530464281),(16,15503401000),(17,139102516093015),(18,963886881241350230),(19,3911173666070929342489),(20,139103187992767),(21,16980443367),(22,17614360195763416514307347751828004868),(23,1581108),(24,14362878038),(25,712789),(27,4645204177533203987918218278215733),(28,954829648503152704),(29,954829648436043840),(31,1040449725650641001),(32,69218825448212067535716380),(33,1139536064479526940),(34,9798992004),(35,990910679572586548),(37,77380550582729447672807465),(38,8560257630235801100328),(39,1031441972680376372),(41,12953116724),(42,1071983716518371473),(43,116561186103380),(45,8560257638480863240337),(49,1000287590675154024491852832804),(50,727940178934704271236513792041),(51,14362001472),(52,15369674905),(53,118761685459092),(54,127003392024616),(55,65289632094028340084744325),(56,140752924975292),(59,127008022994984),(61,9731907624),(62,10268778536),(63,66801047699544089108652085),(64,3394583751268568899604),(65,876630),(66,138552693456989),(67,35738154770449),(71,15503253544),(72,14228070440),(73,2109620688964945342835172097466404),(74,74961333636718765817135156),(75,15502573608),(76,51682348367887),(77,2150183033803548788914180938383385),(78,62871743399174749788635270),(80,50033618067485),(81,2040021),(82,463926292258299936),(84,8338914728396796895379),(85,12953460776),(87,7047507506656709771304),(88,106115556081704),(89,16912253012),(93,140750441652377),(94,16912998464),(95,139104194584628),(97,122105418783589237266915360),(98,238713322386694149),(103,9445602264933595324561),(104,9445701345772315918377),(105,118208037322776),(106,84122639949876),(108,35737685065757),(109,117108525670534),(110,117107988783156),(111,584377824689692690899568074804),(112,86321931657268),(114,84122639835188),(116,117108257234996),(117,1139532215585316948),(118,972894631326097541),(119,117108525670452),(120,117107988668468),(121,5756068780064155664437),(122,15369609380),(123,1135028616763678876),(127,1139537163924217958),(130,16913473600),(134,1153047961397338152),(136,7969961830870668165252),(139,118206560108584),(140,2542573532186323055843897966669072189614227488),(142,12483698833),(144,76170296349823742843740306),(148,1139494276729454679),(149,117112150016204),(150,2072807),(151,7859002109165579575348),(153,117108995465268),(159,972894628239057032),(160,2150145887743429963707073643675673),(161,1134991228871524484),(163,986407080080089245),(164,16712015912),(166,15503769766),(169,8043753310768690602117),(178,139104932782233),(180,16980304079),(181,8523422688880852639784),(189,959350291634511896),(190,3911007016939516305433),(194,138553834774552),(196,14429765779),(203,548888),(206,53882311630898),(212,12953575596),(214,1134992878205411381),(216,95118829191208),(217,105007722962973),(218,125905692565544),(219,90718635196456),(220,118209043963956),(222,414377898989232148),(223,125905692565556),(224,77380587575311635133726898),(226,1026915284114505769),(227,8560257615390850482216),(229,12483674284),(230,4464575992130506661895),(233,11745419304),(235,11208286248),(236,15503515688),(238,1139536064412590180),(239,9445872503453373489309),(240,1153060607526183069),(242,7084346957107567919145),(246,9150233644879728287764),(252,10470162465),(255,8120885315),(256,7969952820925654245509),(259,16913187028),(260,76472786333895349449113686),(261,1044941227563221032),(262,1139528366086078516),(265,140754468577332),(267,468430991934496847),(268,2040039),(271,1908776),(272,802221719300356454291347898377),(273,15571148993),(275,8191322756456647934072),(278,139100905914420),(279,140753462059223),(283,16980238525),(284,5704802357),(286,13825794191),(288,1153027620096835756),(289,1892545),(292,8121049175),(294,468430992873758767),(296,292758717542432797),(297,8043753302521682133125),(298,117112082473093),(299,9334845229950213267601),(301,1134990674685763605),(302,507613450929646029723975876648),(305,136903425425432),(306,16980287693),(310,16980361268),(311,8560248631284225745041),(313,106114751782952),(318,16980361436),(319,15638257704),(322,15436619964),(326,16913473623),(328,127553416257576),(333,959364588843016244),(334,1466420),(335,184665178854596613),(336,12013690932),(337,11543953448),(344,125908578574472),(347,35738288988177),(350,103366039732276),(351,103366039601204),(352,97867541938228),(354,103365100077108),(359,127005405282344),(365,124258908225708),(366,968391028141424672),(367,1139528367697264668),(370,9335083946570597466176),(371,1049456374747553926),(372,11946786982),(386,70126184003809827041116293),(387,66498779337617298539855896),(388,119861197504711),(390,127008023158981),(392,9335169512216416460920),(393,1135024214086041652),(394,140754468700333),(395,139102986444973),(401,7084401006900166230069),(402,127006546477096),(403,972894628239057043),(404,684613669652955160),(409,1116976830026424440),(410,1121517267924459716),(412,2039848),(419,15503843494),(421,16980582613),(424,46733606690845),(426,9445858992104333172870),(431,16980123837),(437,1153060607593136180),(439,16980435134),(457,391835709717291015),(459,1117015317564457080),(461,141304223694912),(463,9445872482560639369390),(472,16980091037),(473,8117526774614909821076),(477,486445391383175204),(486,16980345020),(487,855775192692465684),(488,1130509070056456244),(493,16913473753),(497,139104864895028),(500,125908847091925),(506,29139474259987),(516,887265758219247657),(525,120411020517526),(526,2105408),(528,9445872513898264404125),(532,139102986444974),(536,1017935026518900883),(563,968391031631618195),(566,10067542068),(572,140754468593836),(573,16911859736),(574,5839044633),(576,1139547059529613432),(589,972894631258988697),(592,977398225181523992),(593,16711688345),(595,76170370389032406965518484),(598,959348643239198744),(608,1153060608063275196),(614,4021732517378718572590),(615,84122774044758),(628,103366039478324),(629,16980082861),(630,1153058959399714991),(636,140752857964720),(640,257522056647699677509469937670),(648,15436906723),(650,140754468593854),(651,3837386693622905561120),(655,47834460495897),(659,127558852845743),(666,1130522268021071924),(673,8781690634858913194150),(680,127008962683044),(687,16711983319),(693,12617809972),(694,97868145918004),(696,972894630654926900),(697,16980418748),(699,8275485593014007968720859458715680),(704,1564844),(710,139101979811997),(712,7969795168547397214260),(714,201218077605934),(717,122060220833945),(723,1139548160719028412),(731,16979959860),(733,5839167513),(749,633901772789241148365995319316),(752,1139548705977974836),(755,1139536064413335652),(758,9482765981703577215028),(759,972865490710994996),(771,490934144717955118),(772,16980434996),(777,3800484171886811750438),(783,118211795263540),(785,16980582615),(789,1823994134176776196),(790,1842008532686258180),(791,8117526774614909304884),(796,14905446628856040955950),(797,959376132037197876),(799,207993875794555023565875363844),(802,3318043),(808,32040297616812779986280454),(809,11141300276),(810,1783483730447679532),(814,4021795574921199894572),(822,5756068781163868618805),(823,117110606028852),(824,14430150863),(826,3252549),(827,65289927318522753669693575),(828,3318085),(831,118209446723737),(834,14942340130748496445506),(835,3984965149811403989012),(836,14610298737421724516418),(838,35738289086493),(840,117110606078004),(841,138553297854620),(843,1824002384541089808),(845,16980123808),(846,117658012811350),(854,2150158270771006118245676999884844),(870,9445872506201683009693),(874,1153027620096835759),(876,12027736554902430941190),(880,544994935452770340),(894,3726535066004918345748),(899,47832312815641),(908,1035953266741813289),(912,3837377668281373466665),(914,9335169515514951745656),(915,14631444613),(916,51682885181459),(917,15504023767),(924,1134992872366907445),(951,257522057164208510473557360676),(957,1117012568181407864),(958,1022438075987951764),(964,9445872504002324045969),(969,292763116058705949),(983,1126026365982359730),(993,127008023134361),(995,139103389237435),(997,14161526950),(1001,6308864032),(1013,119305065365528),(1016,17181909208),(1021,977386682524008512),(1023,2072825),(1024,139102651064525),(1037,118210855846020),(1044,17282012711237326575327518455906025508),(1046,118761685926023),(1051,119307280253014),(1052,972894631258988691),(1053,8560262111843518054532),(1071,972865490979594373),(1074,1044953875101622408),(1079,140754468847838),(1086,140752992182448),(1087,137454121795771),(1088,3837377660034230853670),(1098,127008492937429),(1127,140754468847806),(1133,136354073288824),(1134,137454121820307),(1137,2039961),(1148,14647097636780345917465),(1149,2040024),(1150,2040037),(1157,1117010915222388856),(1202,140754468716734),(1204,6107602976),(1209,14831829024),(1215,2040023),(1248,122060220833942),(1251,16980361406),(1253,51682751291421),(1257,382828510462550021),(1269,120960709206164),(1279,5839126593),(1281,972895731307823254),(1282,1153052362329686097),(1285,9445872504003733618864),(1286,16712007895),(1291,990910679573217413),(1294,29139004497942),(1312,972895731106570390),(1313,972894631594926228),(1315,999917878962176135),(1320,35738289143833),(1330,118211661512857),(1331,47833118089236),(1334,35738289143837),(1335,712771),(1339,118757994471559),(1343,16980418780),(1349,120960574496901),(1351,249),(1355,292749920375586836),(1356,3726656680787848798228),(1363,972895727750684808),(1364,2040001),(1372,391859901187923993),(1373,15089914069593136472110),(1382,454896551270432809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x156c21e805b01a5 0x195438b86dd11f2 0xd2417882f30ae6 0xdc1a8832b02f2) (w 0x9d400380830472 0x244000827104d6 0x1e441388140806f 0x2640b1405188f6)) (q (w 0x16f404d405b89e2 0x165426485310a12 0x1040e4805b0d12 0x1ac432a82f505ae) (w 0xbc4289896911f2 0x11ec0bc805114a2 0x20c00e87bf0f22 0x4138826b000e))) (q (q (w 0x37a00ec091006e 0x9142ad808b010a 0x16dc0df82f10dba 0x5e42c083490b0e) (w 0x9d4134801d0656 0x2401b80910002 0xde02187b6803b 0x16fc14a837b0edd)) (q (w 0x1060d38acd0e42 0x51402d85770d09 0xe001864512d2 0xd0411c835102f2) (w 0x2aec33d863905e6 0x4048826b0082 0xd4401b80070106 0x5a41098016806f)))) (q (q (q (w 0xdc00f847b0c1a 0x7428880070122 0x139c13640098012 0x6a00bc3511396) (w 0x8341358041068a 0x1c2c1d885730bce 0x19c0008207002e 0x243d28091000e)) (q (w 0x282a004c0070106 0x1b5c21e87bf0c1a 0x152c38c803904ea 0x9a404880090a8a) (w 0x167c11640098002 0x2200dc573017e 0xac103401d8e56 0x242a7801d0057))) (q (q (w 0x8bc43e800c803b 0x4134860d02d2 0x8e400140378b2e 0x2aec17983450682) (w 0x1edc02086390cf2 0x740048351006e 0x24413580070106 0x165c048800f0002)) (q (w 0xe00e80070012 0x5c16f805504ad 0x9410386d30b02 0x9a404882750006) (w 0x242cb852d0002 0xaa000c03b000e 0x40048545007e 0x271c0d987088003))))) (q (q (q (q (w 0x43d0801104da 0x93405286ac8007 0x3643468251098e 0x84c53f87090f2e) (w 0x1e6c3d0860d0022 0x40bc80910eea 0x3428287d30986 0x139c27b84f502f2)) (q (w 0xe00087990006 0x1f4c06182170d2d 0xcac0bc89ff056e 0x1834136896509de) (w 0x43ca87990f36 0x43d080910006 0x464155819c8013 0x142c0d385db0a02))) (q (q (w 0x85c53f8797039a 0x141428387d30986 0x43d0860d0122 0x2812007c4e702f2) (w 0x162c36889ff023a 0xcec3008581056e 0xdaa00bc60d0656 0x3c2cf817912e6)) (q (w 0x1e843068017119e 0x139c04880010f32 0xc00087950012 0x1a3400887088007) (w 0x21bc19580170f2a 0x165c306860906de 0x3e0d380928013 0x244004c0090f41)))) (q (q (q (w 0x1e62001c0010006 0x244001854b0012 0x15c3b240038002 0x185403880010006) (w 0x2600080030eca 0x400182430ec9 0x299441640018012 0xe30a833701a2)) (q (w 0x5a413e84d10019 0x287437d400984ca 0x20e418440178e2e 0x124407681471036) (w 0x10c4253401d8ce2 0x18ec00e862f0542 0x291c24385111036 0x112c24880150c3e))) (q (q (w 0x7400b40258012 0x12444e0848701f6 0x42cd80090896 0x444a80248013) (w 0x39c02240098012 0x1dcc20e804a802f 0x13d4006826508b2 0x96000800909ee)) (q (w 0x2192015c8010df5 0xac24a821f00fa 0x13dc27a800d0002 0xcb43b740378012) (w 0x142c1a4834f065e 0x15340d387c30f7e 0x1a43b987b70e72 0xfac225849b1002)))))) (q (q (q (q (q (w 0x2427b84f5001a 0x3201cc001092a 0x2427b84f50056 0xe601b80390002) (w 0xe424a8003006d 0x13d4006802b0002 0xae000800909ee 0x4e404480d70089)) (q (w 0xf041d48485013a 0x126c0fc80790872 0x3400084950706 0x59c00484f709ea) (w 0xf040248044806f 0x119c0a980399406 0x1b1436f8439003a 0x5dc0b784910706))) (q (q (w 0x34000802b006e 0xae00484f709ea 0x12b440d80f70ced 0x290c2b8846b01de) (w 0x124430f88010706 0x34000844b0056 0xae00484f709ea 0x49c02c821f0791)) (q (w 0x130c2168473016a 0xac27385050a0e 0x13d400683830922 0xde000800909ee) (w 0x122c00e81ad0ee5 0x11cc05a812301f6 0x139c22585050986 0x2004248802b0236)))) (q (q (q (w 0x13dc27a800d0706 0x9200ec0010012 0x7601b801d067e 0x3bc07b881b0071) (w 0xe0c521846b0ae2 0x74248861f1002 0x4225802b02e6 0x2427b84f5001a)) (q (w 0x186c18c80ce8013 0x960a48a0c803b 0x1e7c13e8265072d 0x4426187150996) (w 0x2a201bc0250057 0x20041f4800d0a22 0x112c33680f31482 0x9401b87c88073))) (q (q (w 0xae01587c8804b 0x1c54008c0110f91 0x86431187be806f 0xb4309403b8056) (w 0x1a1a016c9d3024e 0xbcc016826b0c0e 0x69c0c382b905ee 0x102419a402d8a92)) (q (w 0x188c059403f8f42 0x104311803e8083 0xec01580250986 0x18441ed85d4807f) (w 0x10631187b70ab2 0x1f1412d802d0df5 0x132402086230f22 0xac01d803f11c6))))) (q (q (q (q (w 0xe6c3f84025804a 0x125c0128105004a 0x1dc418c82e48057 0x77c2a1402d8986) (w 0x1dec2d083bb0f7a 0x13040f084290b1a 0x1ed4366857f0632 0x130c01687b5034e)) (q (w 0xe2016c0250ee2 0x27ac2358a17061a 0x130c01680398922 0xe2016c02b0896) (w 0xe6c01640398896 0x9cc36a402d804a 0x1b3418c81c08077 0x1dc426184210b92))) (q (q (w 0xfe012839b004a 0xec0e982f1079d 0xfc38a80c10352 0xc5c1cd86f9005a) (w 0xac3b884c30852 0x2ac120402d804a 0x7b201dc3170632 0xc5c01d81a9003a)) (q (w 0x1be406484c30736 0xb43cf84cb0e2a 0x1f24012802b0ee2 0x35c088401d8056) (w 0x112c2508307142e 0x46c26184750f3e 0x2ec38a402b803a 0x1f241cd802b0996)))) (q (q (q (w 0xae0128771003a 0x128c01281650ee5 0xe7a00ec01d0056 0x82c3c481d30352) (w 0x2ac10f843d00f6 0xcfc1cd869b0326 0x134c00640258f92 0x1dc086400d89b2)) (q (w 0xe5a012c0250c2a 0x3ec02c89c110ca 0x61c2488a97024e 0x1e7a015c0c10ee2) (w 0xbe400e802b037a 0xdc10f80c10ee2 0x1c92012c0250df2 0x112c07d80391482))) (q (q (w 0x804485402b8922 0x134439283091482 0x18436d843d0072 0x112c012802b023e) (w 0x124437c80c102fe 0xae3e487151002 0xae01583110f91 0xd7c2b98a990f69)) (q (w 0x1f24064801d0ee2 0xac3cf80250df2 0x1e7c064801d0102 0x9601b86f90056) (w 0x27a015c6fd0f69 0x13dc113402d8512 0x2a9c12e82a2806f 0x2ac02640398226))))))) (q (q (q (q (q (q (w 0xc3b88025043e 0xe01284990ee2 0x106c11e80390ef5 0x1f408981c7006e) (w 0xcfc0128499043e 0x7416e40398006 0x7638a8183004a 0x13e403c823b03c9)) (q (w 0x183415880f50ae6 0x18342c484ed0056 0x1f24065833f0bc6 0x236c3bd801d0f3e) (w 0xe408980370836 0x9424c87150006 0xdc20d877a8007 0x25fc0088002803b))) (q (q (w 0xa94036816a8007 0x6d416d4011864a 0x136c1d883cc804b 0x172c1d9877c8057) (w 0x165c0ec814d0a7a 0x35c00b4039843e 0x180c2ce8724802f 0xee30685e304fa)) (q (w 0xc54288887f0395 0x1c94095859f14fe 0x178c1b78515119e 0x5a01fc2650c1a) (w 0x1c9200bc13d0522 0x160401484eb046e 0x9ba014c03b007e 0xe24100869305ce)))) (q (q (q (w 0xee21e849f1516 0x1e7a014c0290f91 0xc3d580290066 0x1bec03487b68053) (w 0x10e34e86ee8083 0xa4025c7ff0f59 0xd2c014404d8006 0x1460268029051a)) (q (w 0xa455480a30ec9 0x3aa02ac04d0a3e 0xec41e684eb08f2 0x184402687070e12) (w 0x14410380510052 0x1540268ab90006 0xa40288262809b 0x1340218033009a))) (q (q (w 0x3fc3df40038006 0x1c5c011870a8053 0x1360e982c88087 0x1eb2028c0090f49) (w 0x243b340558012 0x16e13f822280af 0x15e001805100ae 0xf3202ec0090005)) (q (w 0xcac52882f100fe 0xcfc02e800106de 0x15c02a800300a2 0x942a840518006) (w 0x443e5850f0a4e 0x81c3b980bd03b2 0x4a423a802904fe 0xe2008c00300a2))))) (q (q (q (q (w 0xd1c047800d01b6 0x440be804303b2 0x7fc0948029040e 0xc02884750492) (w 0x1740968028801b 0x90c01440118006 0x443b9800300ba 0x1941a08062804b)) (q (w 0xfd4315864f0186 0x543db81a70a9a 0x340c38393018a 0x1eb410387c50f22) (w 0x94001805d0022 0x4602e8066801b 0x44012c0230001 0x9243d340118006))) (q (q (w 0x5f401580428053 0x8c3bc80030052 0x44001805d0002 0x1f1400580268023) (w 0x4402a800b89de 0x1bba006c003001a 0xc00680118012 0xc006817a804f)) (q (w 0x3401986ed004e 0xcc194400d804e 0x86010800c804f 0x127c182883b002d) (w 0x84006821f00fa 0xc8c28887c6802f 0x169c0958a7f062a 0x259446785150412)))) (q (q (q (w 0x1c2c17c8a6d0656 0x1d9c132860d0056 0x5c00240298bc6 0xc00480030042) (w 0xcac1b78028800b 0x1c2c0c182f90692 0x1eb403380310056 0x772004c05d0f2a)) (q (w 0x1164000401780d2 0x3b2004c0030012 0x612010c38900de 0xc00480230236) (w 0x19d41104029801a 0x93c01e86550ca2 0x22040fb82f705e6 0x1c13a8087056e))) (q (q (w 0x69c00180090f8a 0x840a1402b800a 0x127c03c81390216 0xac36e818b01c6) (w 0x10c00680290f6e 0xc004802300ba 0x4ec19381208043 0x38c3b9818d093e)) (q (w 0x3400180090046 0x1d402240218042 0x127c193813f14ee 0xc02e80428053) (w 0xa5441440218042 0x3c56683cb0b7e 0x1e4c020826b034e 0x65c05082f90306)))))) (q (q (q (q (q (w 0x14003800d0236 0xc00480210046 0x53c32e86868057 0x131c217800f05fa) (w 0x13bc28285070fa6 0xa40b381910dba 0x46c0cb87730082 0x8c0028007001a)) (q (w 0xac00180090042 0x32003c0030002 0x1c2a6805d002e 0x153402080050006) (w 0x46c0028003000e 0xe0018001001a 0x16001804f0ddd 0xc15080dd0581))) (q (q (w 0x2624c801c800f 0xaf2006c0330095 0xc160400f8006 0x7600182be802f) (w 0x352010c0030589 0xc06e40298006 0xc600180e48057 0xa7201cc00301e1)) (q (w 0xc29a403d8006 0x10e001856a8083 0x8b2025c0030ad9 0xc2c8404f8006) (w 0x15e00183d080a3 0x7a02ec0030c7d 0xc14d401f8006 0x18600185ee80bf)))) (q (q (q (w 0x17b2031c00309d1 0xc2f040658006 0x1a6001865280cf 0x19ba036c00307c5) (w 0xc029406f8006 0x1c6001846c80a7 0x11ea039c0030265 0xc01740758006)) (q (w 0x1de001812e805f 0x38203cc0030625 0xc074407b8006 0x11e001804680fb) (w 0x6da03fc0030129 0xc0dc40818006 0x21600181b08107 0x4a043c0030d21))) (q (q (w 0xc08b40138006 0x22e00180b08113 0x25a00dc0030035 0x3424040038006) (w 0x43cf400d840e 0x24600087aa811f 0x1f22049c0150001 0x6e2af80930036)) (q (w 0x1400a8033011d 0xcc13140938036 0x6c00280150126 0x36000800c800b) (w 0x5404785bb0121 0x1647e80050036 0x5601580390089 0x6e01c8081002d))))) (q (q (q (q (w 0x114015811500e1 0xae01e80890036 0x11401c80810041 0x75c027802180de) (w 0x25cc545403983a6 0x1dc4011877280df 0x217c0ab80468103 0x24e02581c4808f)) (q (w 0x1eda013c0270df1 0x25600287b503ba 0x62403381d90f5d 0x18c0228453022a) (w 0x1401e80890026 0x19e0e9804e80c7 0xd3402c8269059d 0xb3407d8179024a))) (q (q (w 0xf40ec82c90656 0x14049801680b3 0x8604580208113 0xe400d84cf00d1) (w 0x19c33f4093807a 0x24c047800d00c6 0x9403a803d0022 0x15c46e400d80ea)) (q (w 0xe41744025808a 0x4e01e80550026 0xb3403881d700f1 0xfdc2664039807a) (w 0x1b8428e8349069e 0x5c00e819f05e2 0xe407d8123016a 0x151c28b80130046)))) (q (q (q (w 0x340bc80950a16 0x132009c03d0056 0x9200bc03d067a 0x4c0004015802a) (w 0x21405780428027 0xb3416480490b02 0x6c02f801503ae 0x18a00ac017007a)) (q (w 0x5c04887c9009e 0x14b42888013002a 0x23c0198005067e 0xcfc2968511002a) (w 0x540004013800a 0x3402c80050a22 0x124057400d867e 0xf4003800f008a))) (q (q (w 0x3400187bc800f 0x1a001c3390026 0xb241668581010a 0x1e01e801b03b2) (w 0x144400a80530041 0x1e002808f000e 0x1dc402d808b0509 0xc00384590002)) (q (w 0x98c04740038672 0x3600886f8800f 0x14e401d806506a9 0x1c9c12981950792) (w 0x2a2c020844d02ae 0xb2424f825500c2 0x43c08980770b02 0x1c4044804b006a)))))))) (q (q (q (q (w 0xbc03e808700e6 0x360068003007a 0x1ba007c49f008d 0x1f4044817909de) (w 0x652008c003007a 0x3e028800f0076 0x11d401180110ff6 0x2240878087001a)) (q (w 0x1c03e802f00e2 0x3a008c003007a 0x160400887eb007e 0x1c4044804b021e) (w 0xf4017807d010e 0xc003800d08ea 0x1e003800d004e 0x1c2e987eb11f5))) (q (q (w 0x2c36c847c800f 0xc1c9811b09de 0x2e05b862d0d06 0x299c00c872900b9) (w 0x61c1c9810309de 0x52c003801f0006 0x7c5378003000a 0x360028003000e)) (q (w 0xc0038103003d 0x2c091400f800a 0xe4c38b829f001e 0x3400f8023030e) (w 0x29bc0028003000e 0x140018007003e 0x7c01785d30102 0x1e0028003000e)))) (q (q (w 0x1c051806d0f91 0x1c547808e800f 0xc002801e800f 0x1622c80068007) (w 0x65404684390059 0xa411e807f0666 0x2401b807b0062 0x44c041806b00d2)) (w 0x1eac00186f9106e 0x1a000c0050002 0xbc54780010066 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h44 h48 h58 h59 h62 h64 h81 h91 h92 h100 h112 h120 h122 h123 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1031,(R u101 Z1936 101),(R u127 Z3257 127)⟩,⟨Z261,Z1219,Z2201,Z3649⟩,⟨(R u15 Z517 15),(R Z1525 u62 62),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3944⟩,⟨(R u48 Z792 48),(R Z1735 u36 36),(R (R Z2777 u56 56) u62 62),Z4089⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1062 85),(R u101 Z1986 101),Z3318⟩,⟨Z405,(R u121 Z1271 121),Z2265,Z3756⟩,⟨(R (R Z587 u44 44) u140 140),Z1546,Z2586,Z3990⟩,⟨Z894,(R u100 Z1796 100),(R u120 Z2842 120),(R Z4122 u62 62)⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1111 85),(R u57 Z2067 57),Z3425⟩,⟨Z471,(R (R Z1338 u92 92) u122 122),Z2325,Z3871⟩,⟨(R Z617 u92 92),Z1608,(R Z2645 u123 123),Z4027⟩,⟨Z929,(R u100 Z1866 100),(R u57 Z2928 57),Z4156⟩⟩,⟨⟨Z158,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3551⟩,⟨Z497,(R u21 Z1467 21),(R Z2378 u112 112),Z3920⟩,⟨(R (R u15 Z746 15) u143 143),Z1656,Z2688,Z4065⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),(R (R Z3129 u62 62) u63 63),(R u91 Z982 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1039 u92 92),(R u101 Z1941 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z286,(R u120 Z1224 120),(R Z2219 u123 123),Z3665⟩,⟨(R Z536 u27 27),Z1532,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3950⟩,⟨(R u48 Z797 48),(R u100 Z1753 100),(R u120 Z2793 120),Z4093⟩⟩,⟨⟨(R u65 Z64 65),Z1076,(R u101 Z1997 101),Z3323⟩,⟨(R u65 Z434 65),Z1288,(R u37 Z2281 37),Z3811⟩,⟨Z592,Z1552,(R Z2592 u122 122),Z4003⟩,⟨Z899,(R u100 Z1800 100),(R u120 Z2889 120),Z4128⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R u57 Z2080 57),Z3498⟩,⟨Z475,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u48 Z2340 48),Z3898⟩,⟨Z654,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2651,(R Z4032 u62 62)⟩,⟨Z936,(R u100 Z1870 100),(R u121 Z2941 121),(R Z4165 u62 62)⟩⟩,⟨⟨Z175,Z1182,Z2147,Z3599⟩,⟨Z501,(R u85 Z1482 85),(R u48 Z2383 48),Z3926⟩,⟨(R u15 Z778 15),(R u37 (R u1 Z1666 1) 37),(R u120 (R u100 Z2692 100) 120),Z4071⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),(R u127 (R u121 Z3143 121) 127),Z992⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1046 21),(R u37 Z1961 37),(R u127 (R u120 Z3295 120) 127)⟩,⟨Z300,Z1229,(R u100 Z2251 100),Z3689⟩,⟨Z547,Z1538,(R Z2537 u81 81),Z3955⟩,⟨Z820,Z1757,Z2804,(R Z4099 u62 62)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1081 21),(R (R Z2034 u36 36) u56 56),Z3351⟩,⟨(R u65 Z447 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3821⟩,⟨Z598,(R u91 Z1580 91),(R (R Z2616 u59 59) u179 179),(R Z4013 u62 62)⟩,⟨Z920,(R u100 Z1845 100),(R u120 Z2907 120),Z4142⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1141 21),(R u121 Z2102 121),Z3506⟩,⟨Z484,(R (R u91 Z1393 91) u123 123),Z2361,Z3907⟩,⟨(R Z693 u142 142),Z1634,(R u100 Z2676 100),Z4039⟩,⟨(R Z962 u27 27),(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z962 u27 27)⟩⟩,⟨⟨(R u100 Z180 100),Z1193,(R Z2168 u122 122),Z3632⟩,⟨Z505,Z1500,(R u48 (R u15 Z2391 15) 48),Z3932⟩,⟨(R u15 Z783 15),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z4076⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1908 37),(R Z3205 u122 122),(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1053 21),(R u37 Z1971 37),Z3303⟩,⟨(R Z375 u136 136),(R u57 Z1254 57),(R u100 Z2258 100),Z3696⟩,⟨(R Z560 u79 79),Z1542,(R (R Z2562 u58 58) u178 178),Z3981⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,(R u120 Z2838 120),Z4117⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1106 85),(R u100 Z2050 100),Z3388⟩,⟨Z462,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3854⟩,⟨Z613,(R u127 Z1588 127),Z2630,Z4021⟩,⟨Z924,(R u100 Z1851 100),(R u120 Z2911 120),Z4148⟩⟩,⟨⟨Z141,(R u85 Z1157 85),Z2117,Z3524⟩,⟨Z491,(R u21 Z1456 21),Z2373,Z3913⟩,⟨Z723,Z1648,(R u120 Z2684 120),Z4044⟩,⟨(R u91 Z971 91),(R u101 Z1890 101),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u91 Z971 91)⟩⟩,⟨⟨(R u100 Z185 100),Z1213,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3639⟩,⟨Z511,Z1512,(R (R Z2430 u79 79) u112 112),Z3937⟩,⟨(R u48 (R u15 Z787 15) 48),Z1712,(R u101 (R u85 Z2742 85) 101),Z4083⟩,⟨Z1016,(R u37 Z1913 37),(R Z3210 u122 122),Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1036 u92 92),(R u101 Z1937 101),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R Z270 u5 5),Z1220,Z2203,Z3651⟩,⟨(R u15 Z519 15),Z1527,(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3946⟩,⟨(R u48 Z793 48),(R u100 Z1749 100),(R u120 Z2790 120),Z4090⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1064 85),(R u101 Z1987 101),Z3319⟩,⟨(R u1 Z408 1),(R u121 (R u91 Z1274 91) 121),(R u100 Z2269 100),Z3765⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1547,(R Z2588 u122 122),Z3995⟩,⟨Z896,(R u100 Z1797 100),(R u127 Z2849 127),Z4125⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1112 85),(R u57 Z2070 57),Z3445⟩,⟨Z472,(R Z1339 u122 122),Z2329,Z3872⟩,⟨(R u15 Z622 15),Z1614,(R Z2646 u123 123),Z4028⟩,⟨(R Z930 u81 81),(R u100 Z1867 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4157⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3559⟩,⟨Z498,(R u85 Z1475 85),(R Z2379 u112 112),Z3922⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1657 u92 92),(R u100 Z2689 100),Z4066⟩,⟨(R Z985 u81 81),(R u101 Z1896 101),(R u127 (R u121 Z3132 121) 127),(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1040 u92 92),Z1958,(R u127 (R Z3263 u123 123) 127)⟩,⟨Z287,(R u120 Z1226 120),(R Z2220 u123 123),Z3666⟩,⟨(R u91 Z541 91),Z1533,(R u57 Z2490 57),Z3951⟩,⟨Z814,(R u100 Z1754 100),(R u120 Z2794 120),Z4094⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1077 21),(R u101 Z1998 101),Z3325⟩,⟨(R u65 Z440 65),Z1294,(R u37 Z2284 37),Z3816⟩,⟨Z593,Z1553,(R Z2593 u122 122),Z4005⟩,⟨Z901,(R u100 Z1801 100),(R u120 Z2899 120),Z4130⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1132 21),(R u121 Z2093 121),Z3500⟩,⟨Z478,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u48 Z2342 48),Z3901⟩,⟨Z671,(R (R Z1630 u64 64) u160 160),Z2656,Z4035⟩,⟨Z943,(R u37 Z1873 37),(R u121 Z2942 121),Z943⟩⟩,⟨⟨(R u100 Z176 100),Z1187,(R Z2164 u122 122),Z3602⟩,⟨Z502,(R u85 Z1487 85),(R u48 (R u15 Z2386 15) 48),Z3927⟩,⟨(R u15 Z779 15),(R u37 (R u1 Z1672 1) 37),(R u100 Z2693 100),Z4072⟩,⟨Z995,Z1905,(R u127 (R u121 Z3144 121) 127),Z995⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1048 21),(R u37 Z1962 37),(R u127 Z3297 127)⟩,⟨(R Z323 u5 5),Z1235,Z2252,Z3690⟩,⟨(R u91 Z548 91),Z1539,Z2541,Z3956⟩,⟨(R (R Z825 u79 79) u112 112),Z1758,Z2806,(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1085 21),(R u120 (R u100 Z2043 100) 120),Z3359⟩,⟨Z455,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3823⟩,⟨Z600,(R u127 Z1583 127),(R Z2617 u179 179),Z4017⟩,⟨Z921,(R u100 Z1846 100),(R u120 Z2908 120),Z4143⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),(R u121 Z2106 121),Z3517⟩,⟨Z486,(R u21 Z1449 21),Z2362,Z3908⟩,⟨(R Z695 u142 142),Z1635,(R u120 Z2678 120),Z4040⟩,⟨(R u91 Z967 91),(R u37 Z1880 37),Z3052,(R u91 Z967 91)⟩⟩,⟨⟨Z181,Z1194,(R Z2169 u122 122),Z3633⟩,⟨Z506,Z1501,(R u15 Z2395 15),Z3933⟩,⟨(R u48 (R u15 Z784 15) 48),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),(R Z4077 u62 62)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1909 37),(R Z3206 u122 122),(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1057 21),(R u37 Z1972 37),(R u120 Z3305 120)⟩,⟨Z400,(R Z1256 u27 27),Z2259,Z3745⟩,⟨Z565,Z1543,(R (R Z2563 u58 58) u178 178),Z3983⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,(R u120 Z2839 120),Z4118⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1107 85),(R u120 Z2053 120),Z3412⟩,⟨Z463,Z1331,(R u101 Z2313 101),Z3866⟩,⟨(R Z614 u92 92),(R u127 (R u91 Z1592 91) 127),(R Z2641 u123 123),Z4023⟩,⟨Z925,(R u100 Z1857 100),(R u57 Z2925 57),Z4149⟩⟩,⟨⟨Z146,(R u85 Z1158 85),Z2122,Z3525⟩,⟨Z492,(R u21 Z1458 21),Z2374,Z3915⟩,⟨(R u15 Z734 15),(R Z1653 u92 92),(R u120 (R u100 Z2685 100) 120),Z4045⟩,⟨Z972,(R u101 Z1891 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z972⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1215 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3641⟩,⟨Z512,Z1514,(R u48 Z2437 48),(R Z3938 u62 62)⟩,⟨Z788,Z1729,(R u101 (R u85 Z2745 85) 101),Z4084⟩,⟨Z1018,(R u101 Z1932 101),(R u127 Z3241 127),Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1037 u92 92),(R u101 Z1938 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R Z272 u5 5),(R u120 Z1221 120),Z2214,Z3661⟩,⟨Z521,Z1529,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3947⟩,⟨(R u48 Z795 48),(R u100 Z1750 100),(R u120 Z2791 120),Z4091⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1066 85),(R u101 Z1995 101),Z3321⟩,⟨(R u1 Z414 1),(R u121 (R u91 Z1277 91) 121),(R Z2272 u112 112),Z3773⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1549,(R Z2589 u122 122),Z3997⟩,⟨Z897,(R u100 Z1798 100),(R u127 Z2850 127),Z4126⟩⟩,⟨⟨(R u1 Z103 1),Z1128,(R u57 Z2074 57),Z3447⟩,⟨Z473,(R (R Z1340 u92 92) u122 122),(R u48 Z2330 48),Z3895⟩,⟨(R Z643 u5 5),Z1620,Z2647,Z4029⟩,⟨(R Z932 u81 81),(R u100 Z1868 100),(R u121 Z2939 121),(R Z4158 u62 62)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1170 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3560⟩,⟨Z499,(R u85 Z1478 85),(R Z2381 u112 112),Z3923⟩,⟨(R (R u15 Z749 15) u143 143),(R Z1658 u92 92),(R u120 (R u100 Z2690 100) 120),Z4068⟩,⟨Z989,(R u101 Z1898 101),(R u121 Z3137 121),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1041 u92 92),(R u37 Z1959 37),(R u127 (R u120 Z3292 120) 127)⟩,⟨Z289,(R u120 Z1227 120),(R Z2221 u123 123),Z3668⟩,⟨Z542,Z1536,Z2511,Z3953⟩,⟨Z815,Z1755,(R u120 Z2795 120),Z4097⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1078 21),Z2011,Z3327⟩,⟨(R u65 Z441 65),Z1296,(R u37 Z2285 37),Z3817⟩,⟨Z595,(R u15 Z1556 15),Z2594,Z4006⟩,⟨Z903,Z1808,(R u120 Z2901 120),(R Z4131 u62 62)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),(R u121 Z2096 121),Z3501⟩,⟨Z479,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u48 Z2344 48),Z3904⟩,⟨Z689,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2662,Z4036⟩,⟨Z946,(R u37 Z1874 37),(R u121 Z2943 121),Z946⟩⟩,⟨⟨(R u100 Z177 100),Z1188,(R Z2166 u122 122),Z3604⟩,⟨Z503,(R u85 Z1488 85),(R u48 Z2387 48),Z3929⟩,⟨(R u15 Z780 15),(R u37 (R u1 Z1677 1) 37),Z2700,Z4073⟩,⟨Z1001,(R u37 Z1906 37),Z3200,Z1001⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1050 21),(R u37 Z1969 37),(R u127 (R u120 Z3299 120) 127)⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1242 57),Z2253,Z3691⟩,⟨(R u91 Z554 91),Z1540,Z2551,Z3958⟩,⟨(R (R Z827 u79 79) u112 112),Z1763,(R (R Z2830 u56 56) u63 63),Z4114⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u100 Z2044 100),Z3373⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3824⟩,⟨Z602,(R u91 Z1584 91),(R (R Z2618 u59 59) u179 179),Z4019⟩,⟨Z922,(R u100 Z1847 100),(R u120 Z2909 120),Z4145⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1145 21),(R u121 Z2109 121),Z3521⟩,⟨Z488,(R u21 Z1452 21),Z2365,Z3910⟩,⟨(R Z697 u142 142),Z1641,(R u120 (R u100 Z2679 100) 120),Z4042⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),(R (R Z3099 u122 122) u123 123),Z968⟩⟩,⟨⟨(R u100 Z182 100),Z1199,Z2170,Z3635⟩,⟨Z507,Z1503,(R u127 Z2420 127),Z3934⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z4081⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1910 37),(R Z3207 u122 122),(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 (R Z1059 u5 5) 21),(R u37 Z1973 37),(R u120 Z3308 120)⟩,⟨Z401,(R u121 (R u91 Z1265 91) 121),(R u100 Z2263 100),Z3746⟩,⟨Z566,Z1544,(R (R Z2565 u58 58) u178 178),Z3987⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1787 u36 36),(R u127 (R u120 Z2840 120) 127),Z4119⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1108 85),(R u120 (R u100 Z2056 100) 120),Z3413⟩,⟨Z469,(R (R Z1336 u92 92) u122 122),(R u101 Z2316 101),Z3868⟩,⟨(R Z615 u92 92),(R u127 (R u91 Z1597 91) 127),(R Z2642 u123 123),Z4024⟩,⟨Z926,(R u100 Z1859 100),(R u57 Z2926 57),Z4151⟩⟩,⟨⟨Z149,(R u85 Z1159 85),Z2126,Z3546⟩,⟨Z495,(R u21 Z1462 21),Z2375,(R Z3916 u62 62)⟩,⟨(R u15 Z737 15),(R Z1654 u92 92),(R u120 Z2686 120),Z4047⟩,⟨(R u91 Z979 91),(R u101 Z1892 101),(R (R Z3104 u92 92) u122 122),(R u91 Z979 91)⟩⟩,⟨⟨(R u100 Z187 100),(R u120 Z1217 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3644⟩,⟨(R u15 Z513 15),Z1517,(R u48 Z2439 48),Z3941⟩,⟨Z789,Z1732,(R u101 (R u85 Z2746 85) 101),Z4087⟩,⟨Z1019,(R u101 Z1933 101),(R u127 Z3246 127),Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1038,(R u101 Z1939 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z284,(R u120 Z1223 120),(R Z2217 u123 123),Z3663⟩,⟨(R u15 Z530 15),Z1530,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3948⟩,⟨(R u48 Z796 48),(R u100 Z1752 100),(R u120 Z2792 120),Z4092⟩⟩,⟨⟨(R u65 Z63 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1996 101),Z3322⟩,⟨(R u1 Z420 1),(R u121 Z1280 121),(R u37 Z2278 37),Z3810⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1550,(R Z2591 u122 122),Z4001⟩,⟨Z898,(R u100 Z1799 100),(R u120 Z2887 120),Z4127⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1130 21),(R u57 Z2076 57),Z3491⟩,⟨Z474,(R u91 Z1384 91),(R u48 Z2333 48),Z3896⟩,⟨Z651,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2649,Z4031⟩,⟨(R Z934 u81 81),(R u100 Z1869 100),(R u121 Z2940 121),(R Z4159 u62 62)⟩⟩,⟨⟨Z172,Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3598⟩,⟨Z500,(R u85 Z1481 85),Z2382,Z3925⟩,⟨Z777,Z1659,(R u120 Z2691 120),Z4069⟩,⟨Z990,(R u101 Z1901 101),(R u121 Z3138 121),Z990⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1044 21),(R u37 Z1960 37),(R u127 Z3294 127)⟩,⟨Z292,(R u120 Z1228 120),(R Z2222 u123 123),Z3670⟩,⟨(R u91 Z546 91),Z1537,(R u121 Z2516 121),Z3954⟩,⟨Z817,Z1756,Z2797,Z4098⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1080 21),(R u48 Z2020 48),Z3328⟩,⟨(R u65 Z443 65),Z1305,(R u37 Z2290 37),Z3820⟩,⟨Z596,(R u15 Z1561 15),(R (R Z2615 u59 59) u179 179),Z4011⟩,⟨Z904,Z1817,(R u120 Z2906 120),Z4141⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R u121 Z2100 121),Z3505⟩,⟨Z480,(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2354 u62 62),Z3905⟩,⟨Z690,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2674 120),Z4037⟩,⟨(R Z957 u27 27),(R u37 Z1876 37),(R u121 Z2944 121),(R Z957 u27 27)⟩⟩,⟨⟨Z178,Z1190,(R Z2167 u122 122),Z3613⟩,⟨Z504,Z1496,(R u48 (R u15 Z2389 15) 48),Z3930⟩,⟨(R u48 (R u15 Z781 15) 48),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z4074⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1907 37),Z3204,(R (R Z1010 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1052 21),(R u37 Z1970 37),(R u120 Z3301 120)⟩,⟨Z372,(R u57 Z1245 57),(R u100 Z2257 100),Z3694⟩,⟨(R u91 Z558 91),Z1541,Z2560,(R Z3959 u62 62)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u127 (R u120 Z2837 120) 127),Z4116⟩⟩,⟨⟨Z88,(R u85 Z1104 85),(R u120 (R u100 Z2049 100) 120),Z3380⟩,⟨Z460,(R (R Z1313 u58 58) u154 154),(R u101 Z2310 101),Z3825⟩,⟨(R Z612 u92 92),(R u127 (R u91 Z1586 91) 127),(R (R Z2619 u59 59) u179 179),Z4020⟩,⟨Z923,(R u100 Z1848 100),(R u120 Z2910 120),(R Z4146 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),Z2112,Z3522⟩,⟨Z489,(R u21 Z1455 21),Z2372,Z3911⟩,⟨Z713,Z1646,(R u120 Z2680 120),Z4043⟩,⟨(R u91 Z970 91),(R u101 Z1889 101),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u91 Z970 91)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1206 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3637⟩,⟨Z508,Z1511,(R u127 Z2425 127),Z3935⟩,⟨(R u48 (R u15 Z786 15) 48),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z4082⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1911 37),(R Z3209 u122 122),(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1060 85),(R u101 Z1985 101),Z3317⟩,⟨Z402,(R u121 Z1268 121),(R u100 Z2264 100),Z3747⟩,⟨(R (R Z586 u28 28) u140 140),Z1545,(R (R Z2567 u58 58) u178 178),Z3989⟩,⟨Z883,(R Z1788 u36 36),(R u127 (R u120 Z2841 120) 127),Z4121⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1109 85),Z2064,Z3417⟩,⟨Z470,(R (R Z1337 u92 92) u122 122),(R u101 Z2317 101),Z3870⟩,⟨(R Z616 u92 92),Z1606,(R Z2644 u123 123),Z4026⟩,⟨Z927,(R u100 Z1865 100),(R u57 Z2927 57),(R Z4152 u62 62)⟩⟩,⟨⟨Z155,(R u85 Z1166 85),Z2135,Z3547⟩,⟨Z496,(R u21 Z1464 21),(R Z2377 u112 112),Z3918⟩,⟨(R u15 Z743 15),(R Z1655 u92 92),(R u100 Z2687 100),(R Z4048 u62 62)⟩,⟨(R u91 Z980 91),(R u101 Z1894 101),(R u57 Z3124 57),(R u91 Z980 91)⟩⟩,⟨⟨Z247,(R u120 Z1218 120),Z2200,Z3645⟩,⟨Z516,(R Z1524 u62 62),(R u48 Z2444 48),Z3943⟩,⟨(R u48 Z790 48),(R Z1734 u36 36),Z2753,Z4088⟩,⟨Z1027,(R u101 Z1934 101),(R u127 Z3247 127),Z1027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
