import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2693040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660629778496) (lf 57349) (lf 57349)) (lf 91277957943850287122137102) (lf 6107586579) (lf 1157563659344281792)) (node (node (lf 43432789811215) (lf 16108052592) (lf 43432789811215) (lf 43432789811215)) (lf 136901614280873) (lf 139103053717709) (lf 3375425)) (node (lf 10404369013426501148690) (lf 141300197728433) (lf 1612345298024710182) (lf 3342701)) (node (lf 3154452519) (lf 1925327) (lf 1657386792527724592) (lf 10604077086))) (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 62126769446957) (lf 120960574963908) (lf 3383707)) (node (lf 7674638256168252833928) (lf 1548349) (lf 6375989279) (lf 3162443)) (node (lf 6241624077) (lf 1630403) (lf 16712081577) (lf 3539315)) (node (lf 1333091880732508196) (lf 15906611405) (lf 1859795) (lf 14228414548))) (node (node (node (lf 1006706695) (lf 14227955796) (lf 1006706695) (lf 1006706695)) (lf 8855301943827497320616) (lf 1108007568553951382) (lf 3490079)) (node (lf 5704425491) (lf 4362592315) (lf 1585320401457348688) (lf 3359063)) (node (lf 123708011454623) (lf 1630279) (lf 13429734148749316948012) (lf 3473791)) (node (lf 1433763) (lf 14966972559) (lf 2056315) (lf 2064419))) (node (node (node (lf 2751602697) (lf 15772418144) (lf 2751602697) (lf 2751602697)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3457327)) (node (lf 118208171532435) (lf 105015844126878) (lf 55531981545509) (lf 3514795)) (node (lf 29139809902597) (lf 1712327) (lf 7449927759) (lf 15771762704)) (node (lf 15906250925) (lf 123709085573265) (lf 210014909087838) (lf 105565196386356)))) (node (node (node (node (lf 1204357) (lf 12885778496) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 14698602707) (lf 3195139)) (node (node (lf 113809185431687) (lf 2064619) (lf 113809185431687) (lf 113809185431687)) (lf 136352328261800) (lf 53332690034775) (lf 3506497)) (node (lf 102265185853586) (lf 7121298999747529801888) (lf 1892581) (lf 3309935)) (node (lf 56627600613383) (lf 1679437) (lf 1007699) (lf 16912728094))) (node (node (node (lf 78582687194285503361908741) (lf 1597547) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62126769446929) (lf 120960574849172) (lf 3522833)) (node (lf 10134659219) (lf 35738221977645) (lf 123710025162959) (lf 3293515)) (node (lf 1302559) (lf 55531042086981) (lf 1925227) (lf 3424633)) (node (lf 11879653543) (lf 5436465223) (lf 16712130791) (lf 15033720928))) (node (node (node (lf 4765048839) (lf 16913170516) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 6376104027) (lf 3227943)) (node (lf 696341) (lf 532543) (lf 141302345490593) (lf 3490135)) (node (lf 1335331) (lf 12027736546106338197510) (lf 139104396091565) (lf 9663963152)) (node (lf 1053944579064430754) (lf 62128917192783) (lf 16980599003) (lf 11274838056))) (node (node (node (lf 11342520455) (lf 126459138850916) (lf 11342520455) (lf 11342520455)) (lf 846777897163571348) (lf 6241869909) (lf 3391797)) (node (lf 117658348609670) (lf 175926223028284) (lf 13134568224772871192612) (lf 3391845)) (node (lf 55528894275589) (lf 745549) (lf 1080995317913796814) (lf 10603487262)) (node (lf 12684992653) (lf 123709085556881) (lf 1720442135247568958) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 16913006656) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 51132995510293) (lf 3326211)) (node (lf 96217938911367) (lf 8254906427) (lf 6510338127) (lf 3195205)) (node (lf 981886983952621714) (lf 9445602264933327044768) (lf 16711999657) (lf 3441009)) (node (lf 783718705347707014) (lf 6241755205) (lf 679987) (lf 12080930868))) (node (node (node (lf 10000375941) (lf 16643981379) (lf 10000375941) (lf 10000375941)) (lf 132504104607919) (lf 188022797295698) (lf 3424537)) (node (lf 10403111059) (lf 106115557187765) (lf 122609976598687) (lf 3244369)) (node (lf 88521357615255) (lf 14295867589) (lf 1007723) (lf 3539321)) (node (lf 12416524425) (lf 6375989319) (lf 3080313) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 14362173526) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 14967087323) (lf 3424553)) (node (lf 3556941829) (lf 516155) (lf 9445746397716005126304) (lf 3277149)) (node (lf 811043) (lf 15503909063) (lf 8855504637150434525356) (lf 105562780467216)) (node (lf 3288702989) (lf 62127843418129) (lf 139104127525053) (lf 123156577386536))) (node (node (node (lf 756683911430455428) (lf 136354743648356) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228276263) (lf 6241820749) (lf 3359031)) (node (lf 18790645768) (lf 106115691421857) (lf 15906676901) (lf 3408231)) (node (lf 99517145063557) (lf 745539) (lf 62129856946257) (lf 105563719991326)) (node (lf 3288719399) (lf 16174948497) (lf 141304224686305) (lf 12080472116)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416605737) (lf 12544200348022960848916) (lf 3449251)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 6376087583) (lf 3211591)) (node (lf 6241624091) (lf 581699) (lf 2040037) (lf 3539313)) (node (lf 26940786663461) (lf 15906513101) (lf 2023603) (lf 1597475))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (lf 132504104607917) (lf 122609976533143) (lf 3244315)) (node (lf 7748434236364146507923) (lf 139101174472885) (lf 53332690051153) (lf 3391829)) (node (lf 8191210140627843104910) (lf 14295801989) (lf 2056427) (lf 3359103)) (node (lf 1433773) (lf 7449731087) (lf 3080313) (lf 16107044899))) (node (node (node (lf 1122313) (lf 16913186902) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 16846151899) (lf 3195179)) (node (lf 98966046916740) (lf 516127) (lf 6913040483) (lf 3408225)) (node (lf 1859747) (lf 118211393151111) (lf 62129856897103) (lf 117657408552976)) (node (lf 7315365933) (lf 15101206735) (lf 1139548160517701820) (lf 15771959336))) (node (node (node (lf 112711552868493) (lf 131956831289446) (lf 112711552868493) (lf 112711552868493)) (lf 20804255782) (lf 139103053766869) (lf 3506487)) (node (lf 2080595987) (lf 141300197744801) (lf 56631493189671) (lf 3539303)) (node (lf 6641602578041397330052) (lf 1679555) (lf 1657386792662171728) (lf 117658348077086)) (node (lf 3154436111) (lf 6107603027) (lf 141303956250817) (lf 16912908340))))) (node (node (node (node (node (lf 286725) (lf 123158187999296) (lf 286725) (lf 286725)) (lf 11879702695) (lf 14430150867) (lf 1157561459784024256)) (node (node (lf 9961593105863934074886) (lf 16643981419) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 136902151184553) (lf 1008927827197329612) (lf 3408193)) (node (lf 102815008776339) (lf 106115288670369) (lf 1612349146650951718) (lf 3211631)) (node (lf 56628003282983) (lf 1794243) (lf 17248952497) (lf 15771877406))) (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 35737416572945) (lf 120960574963860) (lf 3178761)) (node (lf 1204243) (lf 35738222026805) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 1279072875734843412) (lf 1728707) (lf 1974441) (lf 3252619)) (node (lf 1333088032240467976) (lf 15906480269) (lf 1859763) (lf 14362001443))) (node (node (node (lf 2617319431) (lf 15772319828) (lf 2617319431) (lf 2617319431)) (lf 8855234388183685070992) (lf 1108003719927611542) (lf 3522847)) (node (lf 3556941843) (lf 4362592315) (lf 193520556818512) (lf 3408215)) (node (lf 123708011454609) (lf 56630687948871) (lf 13429720636300764741676) (lf 3506559)) (node (lf 1532079) (lf 16040714383) (lf 1007707) (lf 2064547))) (node (node (node (lf 9740061023700435124228) (lf 131956428636256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1387141674136010772) (lf 1810525) (lf 3178801)) (node (lf 118208171532423) (lf 1581121) (lf 1603340847750594628) (lf 3539297)) (node (lf 55528894308389) (lf 1613961) (lf 7449927727) (lf 131951059927056)) (node (lf 12684992677) (lf 132505178595473) (lf 210014909087806) (lf 12080144436)))) (node (node (node (node (lf 1335429) (lf 15772155968) (lf 1335429) (lf 1335429)) (lf 12819226767) (lf 14430134419) (lf 3227907)) (node (node (lf 96217938927759) (lf 136355548954736) (lf 96217938927759) (lf 96217938927759)) (lf 4228358203) (lf 6510338139) (lf 3522881)) (node (lf 119857371898002) (lf 9445602264933595545776) (lf 15504023721) (lf 3342703)) (node (lf 6912598055) (lf 5436448837) (lf 1007667) (lf 11274616867))) (node (node (node (lf 9463472261) (lf 1925315) (lf 9463472261) (lf 9463472261)) (lf 91882494649641645491191824) (lf 1761367) (lf 3391763)) (node (lf 10403094675) (lf 4362575925) (lf 123710025162911) (lf 3342667)) (node (lf 52231030431771) (lf 55531042021381) (lf 893035) (lf 3449251)) (node (lf 12416524455) (lf 6376005711) (lf 16712130775) (lf 15301640227))) (node (node (node (lf 10134560903) (lf 123159664394326) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 6376087635) (lf 3309863)) (node (lf 3556941829) (lf 4362592303) (lf 1153045214564942032) (lf 3539287)) (node (lf 303139) (lf 14430101703) (lf 139104127590605) (lf 10939924496)) (node (lf 1417261) (lf 62127843434513) (lf 16980598971) (lf 13087604776))) (node (node (node (lf 9731907717) (lf 15301697636) (lf 9731907717) (lf 9731907717)) (lf 828761849185206420) (lf 53332555767885) (lf 3473717)) (node (lf 18790645768) (lf 175926223028272) (lf 1603340847750348836) (lf 3457381)) (node (lf 88253503491431971867082756) (lf 876621) (lf 1080995317913796782) (lf 10940039198)) (node (lf 15906349229) (lf 132505178579089) (lf 141304224751857) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 14227767363) (lf 1597575) (lf 1597575)) (lf 35737416622121) (lf 1531274456545771588) (lf 3350935)) (node (lf 113811198828687) (lf 8254873627) (lf 6510338079) (lf 3227973)) (node (lf 4093861909) (lf 9445602263833815416992) (lf 1892521) (lf 3457393)) (node (lf 1035923583082487970) (lf 7315497029) (lf 1666398938913718322) (lf 12885426211))) (node (node (node (lf 11074117765) (lf 16644595832) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 188022327492678) (lf 3473689)) (node (lf 12013723795) (lf 139101174472891) (lf 1008928926708908190) (lf 3293521)) (node (lf 88521357582479) (lf 15369609413) (lf 1941739) (lf 3187075)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 3080313) (lf 1925155))) (node (node (node (lf 11208417415) (lf 15772336214) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 14832853203) (lf 3457321)) (node (lf 5704687637) (lf 4228341791) (lf 1153045214564843680) (lf 3211615)) (node (lf 1351843) (lf 14430036103) (lf 9298240007368015970476) (lf 9664225296)) (node (lf 7315267629) (lf 62128917192721) (lf 1153060609606910172) (lf 125355600674856))) (node (node (node (lf 1140957189) (lf 16913301604) (lf 1140957189) (lf 1140957189)) (lf 170428463464486) (lf 12839366271999406669900) (lf 3408183)) (node (lf 2293768) (lf 106115691389105) (lf 15369543845) (lf 3424615)) (node (lf 125906229469349) (lf 876635) (lf 62129856946225) (lf 10603749406)) (node (lf 4228259887) (lf 132506252353681) (lf 141304224686273) (lf 15772057652)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 26941055115281) (lf 1531274456545656852) (lf 3482023)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 6376054863) (lf 3227975)) (node (lf 4093812749) (lf 680003) (lf 16711983273) (lf 3359091)) (node (lf 22542605918217) (lf 14832738501) (lf 2056419) (lf 1335363))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 106114751733905) (lf 135804653068439) (lf 3440925)) (node (lf 1220629) (lf 139101174472877) (lf 1585320401457348688) (lf 3473749)) (node (lf 8191210140627843072142) (lf 125908377247941) (lf 1941613) (lf 3383707)) (node (lf 1417379) (lf 14966989007) (lf 3080313) (lf 16107462768))) (node (node (node (lf 2751537159) (lf 125359358771296) (lf 2751537159) (lf 2751537159)) (lf 33538661834789) (lf 14967070875) (lf 3244331)) (node (lf 116558232961156) (lf 4228243487) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 1351717) (lf 127008023044231) (lf 62129856897071) (lf 123154966773776)) (node (lf 7315234829) (lf 16174948559) (lf 1153060608667254972) (lf 131952670539816))) (node (node (node (lf 112161729912964) (lf 136354877866086) (lf 112161729912964) (lf 112161729912964)) (lf 170428463464486) (lf 123709890928845) (lf 3522871)) (node (lf 3959676955) (lf 106115557171377) (lf 61029808136231) (lf 3178861)) (node (lf 8412490009117514285188) (lf 1794253) (lf 1657386792662171696) (lf 123155906297886)) (node (lf 7449468967) (lf 5704933395) (lf 141303956119745) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125357211287616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 14698586323) (lf 3162371)) (node (node (lf 87420906365063) (lf 16644923512) (lf 87420906365063) (lf 87420906365063)) (lf 105565532881064) (lf 1135030266232520908) (lf 3440961)) (node (lf 120407194820755) (lf 141300197695665) (lf 13208364209366475784230) (lf 3244399)) (node (lf 2751782919) (lf 1925339) (lf 9445818464107209818288) (lf 131951999451166))) (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 62126769446953) (lf 117112082825364) (lf 3293455)) (node (lf 5570207763) (lf 4362575931) (lf 123710025195735) (lf 3244363)) (node (lf 1279072875734843404) (lf 1859779) (lf 2039977) (lf 3375481)) (node (lf 1333091880732508168) (lf 8707854109071898083468) (lf 1728691) (lf 14362632278))) (node (node (node (lf 4764803079) (lf 131955623329876) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 1108007568553853078) (lf 3178789)) (node (lf 172037) (lf 4362592303) (lf 193520556802128) (lf 3424599)) (node (lf 105563922088080) (lf 56630687883271) (lf 139104396091621) (lf 3539327)) (node (lf 1925295) (lf 8781650092566125265038) (lf 1007675) (lf 98967321215016))) (node (node (node (lf 92918464454791) (lf 136354475212896) (lf 92918464454791) (lf 92918464454791)) (lf 103916265447573) (lf 53332555817045) (lf 3211569)) (node (lf 86871553228934) (lf 1441187619047702576) (lf 1603340847750594596) (lf 3342691)) (node (lf 55528088969221) (lf 114362498449544) (lf 110620845065368920025317422) (lf 136349106503696)) (node (lf 11611185293) (lf 15101206733) (lf 210014908956734) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 131954281152576) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 1744981) (lf 3252619)) (node (node (lf 113810124972175) (lf 16913399920) (lf 113810124972175) (lf 113810124972175)) (lf 4094124083) (lf 53332690001999) (lf 3547567)) (node (lf 119859250970779) (lf 9445602264933595545760) (lf 1974503) (lf 3375473)) (node (lf 6912532487) (lf 6241787981) (lf 811091) (lf 11275624488))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (lf 106114751783081) (lf 52232641470535) (lf 3375385)) (node (lf 12013707411) (lf 4362575917) (lf 123710025097375) (lf 3178833)) (node (lf 1288081174635470874) (lf 11953868503918561476612) (lf 909419) (lf 3473785)) (node (lf 11879653541) (lf 7449747535) (lf 16577781975) (lf 15302156388))) (node (node (node (lf 13355786375) (lf 125358687682646) (lf 13355786375) (lf 13355786375)) (lf 483379) (lf 6376087579) (lf 3375401)) (node (lf 5704425477) (lf 4362592287) (lf 1013431976714698912) (lf 3391835)) (node (lf 319523) (lf 15503843527) (lf 139104127590573) (lf 92368640737296)) (node (lf 3288703013) (lf 62128917192781) (lf 1135045110511911098) (lf 116559507521576))) (node (node (node (lf 11342520453) (lf 15772450916) (lf 11342520453) (lf 11342520453)) (lf 846776247694688404) (lf 6510321749) (lf 3506485)) (node (lf 18790645768) (lf 175926223011888) (lf 130307497681061) (lf 3539301)) (node (lf 88255274378863047984037892) (lf 647235) (lf 1080995317913600174) (lf 92369580261406)) (node (lf 15906218125) (lf 16175079633) (lf 141304224751841) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 1531274456545771540) (lf 3375365)) (node (lf 927828394321764486) (lf 94905178124558541550665754) (lf 6376087639) (lf 3293509)) (node (lf 6241345557) (lf 1597507) (lf 16712081637) (lf 3482023)) (node (lf 1035920284480454790) (lf 7315628109) (lf 2056439) (lf 12886237248))) (node (node (node (lf 13221601413) (lf 2064451) (lf 13221601413) (lf 13221601413)) (lf 106114751766697) (lf 188022797295686) (lf 3490073)) (node (lf 12013756563) (lf 139100906021045) (lf 1004422578034032798) (lf 3342673)) (node (lf 122606352326807) (lf 13758931077) (lf 1958123) (lf 3219847)) (node (lf 876603) (lf 5302181903) (lf 3080313) (lf 1335403))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 12550824083) (lf 16846135515) (lf 3522857)) (node (lf 117110136283283) (lf 4228243487) (lf 1153045214430625952) (lf 3318163)) (node (lf 1368227) (lf 15503777927) (lf 1957999) (lf 13087408144)) (node (lf 4094009381) (lf 12396644407632502292496) (lf 1153060609606910140) (lf 126455112319016))) (node (node (node (lf 3020038157) (lf 15435915366) (lf 3020038157) (lf 3020038157)) (lf 20804255794) (lf 123709890978005) (lf 3424567)) (node (lf 18790645768) (lf 106115691389089) (lf 1062975421309026468) (lf 3457383)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 62129856716849) (lf 13087522846)) (node (lf 7449485359) (lf 1728595) (lf 141304224555201) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 62125695672361) (lf 117112149942421) (lf 3514795)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 52232641437727) (lf 3293511)) (node (lf 6241296397) (lf 811075) (lf 1876137) (lf 3391859)) (node (lf 26940786663433) (lf 15906480325) (lf 2056403) (lf 1597603))) (node (node (node (lf 7231862348606289805445) (lf 125358553464916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607913) (lf 1108007568553951430) (lf 3522845)) (node (lf 172051) (lf 139100905971885) (lf 1585320401457348688) (lf 3490133)) (node (lf 106113677910161) (lf 125908377182341) (lf 62129722662989) (lf 3408255)) (node (lf 1532077) (lf 14966972615) (lf 17249018041) (lf 16643981347))) (node (node (node (lf 1140924421) (lf 126458870415456) (lf 1140924421) (lf 1140924421)) (lf 1387141674136125476) (lf 14698569883) (lf 3309867)) (node (lf 116560313360530) (lf 106115691405471) (lf 8634112179769926238370) (lf 3473761)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 7584211023) (lf 125353990062096)) (node (lf 11879686309) (lf 14027448465) (lf 8255168575) (lf 136350717116456))) (node (node (node (lf 17043571204103) (lf 16913317990) (lf 17043571204103) (lf 17043571204103)) (lf 106115288703145) (lf 139103322218709) (lf 3391803)) (node (lf 6107160603) (lf 106115557171361) (lf 1612349146651181126) (lf 3195245)) (node (lf 8412526040113556504708) (lf 1925325) (lf 13577312605488510795824) (lf 125354929586206)) (node (lf 4228243471) (lf 6107619411) (lf 141303419248833) (lf 13087801408))))) (node (node (node (node (node (lf 1106053) (lf 126456722931776) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 14295916691) (lf 3187075)) (node (node (lf 96216999387271) (lf 2064491) (lf 96216999387271) (lf 96216999387271)) (lf 136351858458792) (lf 1826911) (lf 3473729)) (node (lf 120409073901723) (lf 141300197695649) (lf 9076870067985174806694) (lf 3285391)) (node (lf 6912548903) (lf 1053962173398220994) (lf 1007715) (lf 136350046027806))) (node (node (node (lf 4630814725) (lf 1925187) (lf 4630814725) (lf 4630814725)) (lf 62125695639569) (lf 990909030104334484) (lf 3457297)) (node (lf 10109185075051814354963) (lf 4094124085) (lf 123710025195679) (lf 3260747)) (node (lf 1279072875734794252) (lf 1613893) (lf 1117024664420122792) (lf 3408249)) (node (lf 1333091880732491784) (lf 1695823) (lf 1126035161941164210) (lf 15033172003))) (node (node (node (lf 2617368583) (lf 136353669906516) (lf 2617368583) (lf 2617368583)) (lf 434227) (lf 1794139) (lf 3326245)) (node (lf 434197) (lf 4362592287) (lf 123710025212065) (lf 3473751)) (node (lf 123156108132496) (lf 12027664488512300269574) (lf 139104396091597) (lf 86871082516496)) (node (lf 1532067) (lf 1712209) (lf 8255135803) (lf 105564391079976))) (node (node (node (lf 9731907719) (lf 16913268832) (lf 9731907719) (lf 9731907719)) (lf 846777897163571364) (lf 6510321755) (lf 3375413)) (node (lf 117658348609682) (lf 1441187619047702576) (lf 1603336999258325028) (lf 3375461)) (node (lf 55528894341157) (lf 630851) (lf 132507191861423) (lf 16912613392)) (node (lf 15906218149) (lf 132506252353741) (lf 210014103650366) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 51132995625029) (lf 3293443)) (node (node (lf 113811198713999) (lf 16913465464) (lf 113811198713999) (lf 113811198713999)) (lf 4228341811) (lf 6510338135) (lf 3178821)) (node (lf 119859250946194) (lf 9445602264933595480224) (lf 2040039) (lf 3408241)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 811059) (lf 12080021539))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 106114751783057) (lf 1540282755446358086) (lf 3408153)) (node (lf 14161191059) (lf 4094074925) (lf 122610245099679) (lf 3211601)) (node (lf 1288081174635470862) (lf 11953940561512599404548) (lf 876643) (lf 3506553)) (node (lf 11879653513) (lf 5436465167) (lf 2039929) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 126458199326806) (lf 10134610055) (lf 10134610055)) (lf 417811) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 5704687637) (lf 4228341791) (lf 1153045214564941984) (lf 3440987)) (node (lf 417827) (lf 13893165191) (lf 139104127393965) (lf 98965710602256)) (node (lf 4094042157) (lf 53331750395921) (lf 139105067180221) (lf 117659019165736))) (node (node (node (lf 11342585993) (lf 131956697071716) (lf 11342585993) (lf 11342585993)) (lf 846777897163456660) (lf 6510321741) (lf 3522869)) (node (lf 2293780) (lf 106115691421873) (lf 15906676933) (lf 3359079)) (node (lf 99517413531813) (lf 745551) (lf 1974385) (lf 98966650126366)) (node (lf 1433647) (lf 15101206673) (lf 141304224751809) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 1531270608053633044) (lf 3416479)) (node (lf 10035389090457605734408) (lf 12685107355) (lf 52232909938719) (lf 3342661)) (node (lf 6241345549) (lf 565315) (lf 1974501) (lf 3506545)) (node (lf 1384489) (lf 14832771277) (lf 2023635) (lf 548899))) (node (node (node (lf 11074183301) (lf 2064579) (lf 11074183301) (lf 11074183301)) (lf 106114751766673) (lf 1540282755446358086) (lf 3522841)) (node (lf 14161240211) (lf 106115557138605) (lf 1843297) (lf 3375445)) (node (lf 105014031999119) (lf 15369674949) (lf 1925347) (lf 3416479)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 3080313) (lf 1925283))) (node (node (node (lf 7305658333200028598407) (lf 136353804124246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837768498751226002) (lf 14832853147) (lf 3162411)) (node (lf 117110136283269) (lf 516143) (lf 1859683) (lf 3375457)) (node (lf 1466531) (lf 127008023109831) (lf 7584211047) (lf 116557896908816)) (node (lf 7315234853) (lf 12396716465226540220432) (lf 1153060609606779068) (lf 11275165736))) (node (node (node (lf 5167521805) (lf 15772467302) (lf 5167521805) (lf 5167521805)) (lf 20804157478) (lf 139103322218715) (lf 3473719)) (node (lf 1269787) (lf 141300197744817) (lf 1892455) (lf 3506535)) (node (lf 125906229436549) (lf 1695949) (lf 62129722499121) (lf 116558836432926)) (node (lf 4228243495) (lf 5839167571) (lf 141303956250849) (lf 136351522422836)))) (node (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 35737416605713) (lf 121510330671253) (lf 3547567)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 6376054815) (lf 3342663)) (node (lf 6241624085) (lf 1614019) (lf 2040049) (lf 3506547)) (node (lf 26940786647049) (lf 13758931085) (lf 2056371) (lf 14227767331))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 132504104607889) (lf 999917328870719638) (lf 3359007)) (node (lf 3556941843) (lf 1564735) (lf 193520556818524) (lf 3539285)) (node (lf 123705863954577) (lf 8412670172895966150788) (lf 62129722662957) (lf 3441023)) (node (lf 1925293) (lf 16040845519) (lf 140754200477880) (lf 16644333688))) (node (node (node (lf 2751537157) (lf 15033262176) (lf 2751537157) (lf 2751537157)) (lf 1387141674136125460) (lf 16846119067) (lf 3326251)) (node (lf 116560313360516) (lf 106115691307167) (lf 1876069) (lf 3490145)) (node (lf 55528357437477) (lf 1630405) (lf 7584210991) (lf 126453501706256)) (node (lf 11879686285) (lf 132506252353743) (lf 7449862207) (lf 16912810024))) (node (node (node (lf 25840603766799) (lf 16107044971) (lf 25840603766799) (lf 25840603766799)) (lf 136902151184565) (lf 139103322218701) (lf 3350935)) (node (lf 6107127827) (lf 106115557105825) (lf 1612349146651181094) (lf 3309933)) (node (lf 1368103) (lf 1695939) (lf 1657386792661942320) (lf 126454441230366)) (node (lf 7449600047) (lf 5839151123) (lf 1157563659344281824) (lf 116561118134336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba448c2c705d1 0x1b6a449c343091a 0x10c244ac6310e56 0x16242f2489787ee) (w 0x226e39b86e89133 0x33c12f470f8e1e 0x1b0244fc247113b 0x1cec33848a18e76)) (q (w 0x9d4452c62d1147 0x33c453c24701de 0x16c02f80049153 0xb5c0c082729157) (w 0x191432d816d036e 0x181430586070c1a 0x155c2f148ad800a 0x1ec044809a915f))) (q (q (w 0x2ac0844089870e 0x22ce450862c9163 0x162c13a48b58862 0x19e445cc5e5116f) (w 0x1b2430c861d0e7e 0x164421848bb8d8a 0x174c2ce8422917b 0x23061238274917f)) (q (w 0x1112461c73b0e71 0xd2c21fc43f0b2e 0x32407544458952 0x231e19c8424918b) (w 0x31c12f48c981ae 0x179a466c2ab1197 0x200a467c6210e72 0x2042468c5ef0bda)))) (q (q (q (w 0x234e46888670bf6 0x1e2246ac5950ba5 0x235e43388110282 0xb7e16e82df0391) (w 0x1c9246cc4d909f9 0x236e2da87390e76 0x186630c87290b6d 0x1cec35b48dd8db6)) (q (w 0x50440748df8d82 0x1a0a470c8650f0e 0x1cd435148e38e6e 0x239e39d86d691cb) (w 0x23ae26188e98e72 0x1c6e310871b0b25 0x23b637a87150d8d 0x1ae2477c8a30ccd))) (q (q (w 0x23ce36c88f18e6e 0x1b5a473c8e70d81 0x1b8436f48cf919e 0x23d647186688dbf) (w 0x1b7c26048f785ca 0x23ee1a8844291f3 0x1af430e866d04c1 0x23f625584408c3b)) (q (w 0x108247fc5890bc1 0x1c9c2db49018662 0x105c35c89038c2e 0x10fa483c3f7120b) (w 0xb242f2490986a6 0x186630c86849217 0x1a04175490d85d6 0x178c487c7390c42))))) (q (q (q (q (w 0x244e45186809223 0x72248ac59904d1 0x240c3344917846a 0x9ca481c24704c2) (w 0xbaa0fcc1fd03f2 0x246630c81fd8592 0x9ca48dc23d0625 0x91c130491d8ce2)) (q (w 0x118c29d85d8923f 0x248e2c585e09243 0x178a492c73b0e19 0x15142ed49278b16) (w 0x24ae2cf85d49253 0x1aa2496c8dd0985 0x6dc1ba865d0daa 0x24c62d585be925f))) (q (q (w 0x24ce06a825304d1 0x175a49ac3530031 0x184c32f49378572 0x1cdc393465f836e) (w 0x163c27349398cd2 0x24f62e581c89277 0x130a49fc22d046a 0x155c2f34941891e)) (q (w 0x25160ee81c89287 0x624a3c7370cd1 0x176a419c7bf1066 0x1b8433649498a8e) (w 0x187420b494b8d7a 0x1c5435d461d848e 0x253627384170dd6 0x179a4a7c3530885)))) (q (q (q (w 0x1b8435e490f921e 0x24d619089348d7b 0x254631087391285 0x176a264c4c90bad) (w 0x1cac39449538a76 0x1c9a4aac6850e53 0x1cec377495791e2 0x256e2e185e492b3)) (q (w 0x11824aec58b0bc9 0x11fc265495f8b92 0x258e2c8841692c3 0x1ce232ec65d036d) (w 0x186c3964925924a 0x186e2bf87130b66 0x1ce44b2c8990861 0x624b3c6210d82))) (q (q (w 0x95a3b5c76b0eea 0xa0c13f81910386 0x244c17441c382aa 0x1dd616482e884af) (w 0x19c44b4c2c904e5 0x1cac342496b8c42 0x25ac340496d8ca2 0x123c217496b83fa)) (q (w 0x25c631086c112df 0x1b124b9c59104bd 0x25d639f86c58e56 0xb341754977885e) (w 0x19d6395867492f3 0x1794139897b8e7e 0x25fe391860a92fb 0x7224c0c0050cb6)))))) (q (q (q (q (q (w 0x1cac3284983857a 0xad615a89828ca3 0xdd4002897f0d49 0x260e123825c92ff) (w 0x13924c2c7230d49 0x188448e49878b0e 0x26262c78272923b 0x139a4c5c24704e5)) (q (w 0x23a42f2498d82c6 0x18463098610931f 0x138a309c2530171 0x1ae437484130b1a) (w 0x1b8436446178c2e 0x12fa374c6790d93 0x58c0d04991891e 0x188436b84be9327))) (q (q (w 0x262a360c42f0d82 0x17242d349958592 0x11b40698414932f 0x266e0b184ea9333) (w 0x23d612f88f505d1 0x9da4cec22505d5 0x187c31b46e98dd2 0x267e1e984c28c6f)) (q (w 0x2686306860b0009 0x10524d1c2a1113d 0x123c36049a58b22 0x2676164899c8d83) (w 0x1de24d3c06101e5 0x1c2a4d4c48f0926 0x32420d470b8cbe 0x195630f86549357)))) (q (q (q (w 0x9cc33dc61f0cf5 0x247e067891e935b 0x6da30fc61f0cdd 0x196c0db466f9302) (w 0x1a9635283748cb7 0x1c4a4c0c2b10391 0x26be36e87138e2a 0x9b24d8c4c50b02)) (q (w 0x70c2d349b38b3e 0x19a439b862e8387 0x26d611289928cd3 0x9a24dbc89b0c9d) (w 0x33c13041e383c6 0x26ee2c5890a9373 0x1884338873912d2 0x26fe34282ea937b))) (q (q (w 0x182e306860b1155 0x3d2306c46d097d 0x25744b448ab914a 0x9e445280f29383) (w 0x2716478862e9387 0x124e3c46b0825 0x106a302c6070c0a 0xb6413c460788da)) (q (w 0x272e23684149393 0x194a4e6c0c901dd 0x273e31986538e2a 0x274607788b30865) (w 0xfdc4b749d387ee 0x275e374843293ab 0x10544ecc9c501dd 0x277616488a893b7))))) (q (q (q (q (w 0x1a14318c72b0c61 0xbac4f0c0ef13bf 0x279605d80ee93c7 0x9da4f3c2c704f1) (w 0x18b407749e98b22 0x1ae647186b893d7 0x3ba471c0c91395 0xb0c38549ed8c5e)) (q (w 0x17842f281ff0aca 0x6460aa81908e17 0x1dda4f7c24704ed 0x16407949f18926) (w 0x27d62ba84c293e7 0x3ca4f4c9e90865 0x27de17689df93be 0x1886310867104ed))) (q (q (w 0x239e21a88e70985 0x9aa4fcc48f0f9d 0x1cec32649fb848a 0x1102338c67113fb) (w 0xa6c2d349ff8806 0x23943694a01853a 0xadc4c046d386ea 0x1784492857a91cb)) (q (w 0x1d6a4c0c55f042a 0x23bc12f4a0380c2 0x281e4898278940b 0x22940774a0985d6) (w 0x283625584cc9417 0x682507c0c913a5 0x27841764a118caa 0x284e201842493c3)))) (q (q (q (w 0x179250ac73b0dcd 0x139250bc49f059a 0x286e1308a198b1e 0x13f250ec43d0fd1) (w 0x239250fc4330b1a 0x2886188830d045e 0x16642ea84f104cd 0x36a278c5bf0b2a)) (q (w 0x7741334a238152 0x28960f085d50b3e 0x1782513c8b301d9 0x3f44974a298aae) (w 0x285439c4a2b81f6 0x2856395873e8e73 0x28b644b89750bd1 0x10f2517c5fb1261))) (q (q (w 0x129421e4a318952 0x102c2214a338812 0x28de24f88e0946b 0x237e44b88df0829) (w 0x28e615c888911c9 0x1abc348c7350d21 0x140c47684329477 0x9440bd8266947b)) (q (w 0x1cac3884a3f837a 0x1c4627f86f30af6 0x17a413dc58b04f5 0x1cac38a873f0cee) (w 0x15ea520c6f30dea 0x155c27e4a438e1e 0x291e2ab857a948b 0x1352524c58709f9))))))) (q (q (q (q (q (q (w 0x293623f8a4b87ca 0x1bca527c51f1101 0x8e416f4a15942a 0x1bd2528c30d0626) (w 0x12ac26946f58e2a 0xf7c25484d294a7 0x1bbe4fe86ee94ab 0x19ba4fec07f1455)) (q (w 0x3ec07c807d00fe 0x106203ec12d025e 0x1c54375407f9296 0xb7c10183108dd7) (w 0xb7a101c2b711ca 0x295e1868313046e 0xb7c117808b041d 0x295c15b88e50406))) (q (q (w 0x29662cf82688407 0x10c452dc8a10e49 0x297e1fb8a5d8b62 0x10524bac975112d) (w 0x255e1fb85b112ae 0x29864228557107d 0x9bc12882051289 0x4ea4a2c31304d2)) (q (w 0x296c2d840918122 0x298e2d6850694b7 0x1ea532c39909a9 0x18440024a678746) (w 0x49c03a8a2a8c23 0x61c43d40758246 0x29ae252843e94d3 0x16c2536c4d909fd)))) (q (q (q (w 0x78c1354a6f8e4a 0x79c23f855083c7 0x16542ea85d709e2 0x29c62df859904ce) (w 0x29ce11282230ec5 0x1402345c68d0d15 0x17042ea4a7589b2 0x2341e24a778a76)) (q (w 0x109419b817a94f3 0x89c4464a7b84d6 0x89c4224a7d8ece 0x89c3ae4a7f8eae) (w 0x3c0734a8190de 0xb7c18840e781d2 0x28542f340e98282 0x1bce39586f29507))) (q (q (w 0x722395c47d0845 0x237a542c2bb0566 0x89c40648df87ee 0x190a544c751150f) (w 0x261434946438d1a 0xc4a4c2c32f06ea 0x13d215bc2b70472 0x2a362e98a8b8b36)) (q (w 0x25142cf85330ba9 0x251615c830d04d2 0x54c01981e502f5 0x6560aa8194951f) (w 0x17320c9c1550325 0x14d42b445cd8a72 0xd76190835c8ad3 0x13722b5c5350ad5))))) (q (q (q (q (w 0xc7c19f44dd864a 0x15b629a856c867f 0x154a2a8c5330aa1 0x54c0bd45538a66) (w 0x5e60a9817882f7 0x150a0bec15302f9 0x14ac2a045438a56 0x63e0a6818e8a83)) (q (w 0xd1a197c317065d 0xc641a443478632 0x5ae0a5816a8693 0x1592196c3170659) (w 0x14bc26d45658a5a 0x5b60a5816c89b7 0x28fa512c2bd1449 0x4f452b4a3f838e))) (q (q (w 0x80e09e820294af 0x22b2044c0130111 0x183c00248ad8296 0x1630480048c1f) (w 0x29a014c6150051 0x195c0db40a78c56 0x6de32c81b68c13 0xa52100c6610401)) (q (w 0x1a841ba42958cfa 0x18ae35183748c2b 0xdd232bc6a706e9 0x1aac1ba46598d52) (w 0x1986366844e86eb 0x136a227c6cf089d 0x1c742c944db8dca 0x1a8639085928cfb)))) (q (q (q (w 0x18fa2c9c71f0b25 0x1cdc053463f8e76 0xa5639b8294814f 0x19f2330c7370cc1) (w 0x1c54313467d8e6e 0x80638a82008c4f 0x190231ac6e10c69 0x1a3431e46418dc2)) (q (w 0x18a634686288c7b 0x1852304c7330c11 0x1cd437e46158e66 0x1639a80048d1b) (w 0x18aa0dbc735036d 0x1c8c324462b8e6a 0x1a4e39186928c93 0x195a34dc7230d35))) (q (q (w 0x1b5431246578e0e 0x1a5636a86948c4b 0x1aca34ec6d50d39 0x1b5430746a38daa) (w 0x196636a86588c1f 0x62323c67f0c8d 0xdfc00c467f9056 0xc8e191801886ff)) (q (w 0x6218fc31f0031 0x20a400c46a78f32 0xc5618a80188d53 0x62190c3210031) (w 0xde400c4325864a 0xe0e1c1801886f3 0x62355c7cb0031 0x205400c46b39042)))))) (q (q (q (q (q (w 0x1b3e3fe80188d9b 0x6236ac8370031 0x206400c46e1905e 0x1bf641280188dcb) (w 0x62383c81d0031 0x1d5400c47158fca 0x5e00b83868033 0xe1a38ec79d070d)) (q (w 0x4c1c3400d801a 0xe1e3db871c8027 0x137233fc7b70cfd 0x52435344dd82b2) (w 0x1aa63da86a88d4f 0xc9218ac79b0629 0x54426d432582b2 0x1aae3c686aa89b7))) (q (q (w 0x1b32359c7ad0d65 0x1e5436746cd8f42 0x1b563e186d48d9f 0x1b92370c7bb0dc1) (w 0x1ec437e46e58f4a 0x1c1e3d487068dfb 0x6238ac7910e29 0x1c04440198e96)) (q (w 0x1c760b18a1a8113 0x97230cc61905d9 0xc8a38fc1631276 0x108c21484070672) (w 0x924337472188fa 0x97c0b087238496 0x226c38f473384c6 0x5c419471f928e)))) (q (q (q (w 0x1cd6442800d0026 0x97239bc89b09c9 0x19ec13a473b9432 0x7ac2eb474b8e8a) (w 0xe742ce87558aa2 0x11f445f84230852 0x1e7616c88c08f33 0x1ede2d9893904bd)) (q (w 0x255417447cb848e 0xaac30c47e58b6a 0x74c1c9892e8ffb 0x205627284e70a56) (w 0x125e24e84970cb1 0x12763fa85570fdd 0x174a40cc2291219 0x27f409747558eaa))) (q (q (w 0x2060978081025a 0x12fa40ec8bb112d 0xc9c213482188c6 0x20a61228274904b) (w 0x944415c03704cd 0x8140e4882f947e 0x2514189830d144a 0x24e6347832c906f)) (q (w 0x24ee1fd83f912fd 0x32407a89c50835 0xf344d8494588da 0x79c2a849558a7a) (w 0x26c602d893a92ff 0x175c13383a112fd 0x27162ca85990baa 0x251c478896304bd))))) (q (q (q (q (w 0x175c0f0893c92c7 0x1a2c4ce493d8bb6 0x20da4fec5bb0e62 0x4f44f848378572) (w 0x131425f83d30eae 0xdc0f3817a93e3 0x175c2cf826704d2 0x27c42318a1b8bb6)) (q (w 0x27f43ff82b9106e 0x1b7c42187a1032e 0x180a4f8c5bb0e5e 0x15bc25b8a9185c6) (w 0x94441782689527 0x8dc11781c8905f 0x69c02c80a0952b 0x2a5e0cb815b151e))) (q (q (w 0x9d454a82bf0611 0x9140d380610eae 0x2ec137826902b6 0x20bc07788430f42) (w 0x9a254cc1970572 0xae418482bf1052 0x15dc4c385e29537 0x93440a49878aea)) (q (w 0x12441398a9d8b1e 0x261c26284c30892 0x2ec07a819f033a 0x85418482bf1536) (w 0x1e7c41e8a990422 0x226c33d82b91026 0x1b7c39288c30e4e 0x27c454987ff0e5e)))) (q (q (q (w 0x16ec39886370caa 0xb643bb4987908e 0x1843ab8275027a 0x9a40ad8245034e) (w 0x2a6607780bb04de 0xdd42f382d30cbd 0x11bc23383c90aea 0x1ddc24984bf0986)) (q (w 0x85410e8a7f027a 0x204c3cf89871532 0x1c94461867b1082 0x1ffc15c872f0dbe) (w 0x1cc431b86551526 0x211c4f8856f0b76 0x155c0c384fe930f 0x2a4e41f89f189b2))) (q (q (w 0x15b42834a998b5a 0x20fc045808d06a2 0xb640bf81870eee 0x9142d1827504ee) (w 0x15b654b809f04da 0x2a6e13a824d0cbd 0x177c2af8a9f86ea 0x1124248853f0a7a)) (q (w 0x131426185810afe 0x15bc02c856d078e 0x2104409879f107a 0xd44283456d8176) (w 0x19ec2b680f29543 0x1b7c39886550c6e 0x16ec39687130e5e 0x122c4ad456d908e)))))))) (q (q (q (q (q (q (q (w 0xf241e6837492b7 0x25c08e84c49547 0x2a963ab806107a6 0x18a431b80ef0ada) (w 0x16ec39786df0e62 0x170c2f0456d908e 0x2aa629e8578954f 0x179a555c59d0885)) (q (w 0x67413c4aad8aea 0x122c5534aaf81e2 0xdd2553c5751546 0x124424585df1552) (w 0xb4432f8aa70986 0x178c2e2865e9563 0x2ace4ad85751546 0x2a7a55ac0c501e9))) (q (q (w 0x130c2488a9f88de 0x2ac44ad8ab3098a 0x15b455bc215043a 0x2104409879f107a) (w 0x1c9446187310cf6 0x1cb4389872f0dbe 0x29b255cc8470b76 0x2a6455c4abb830e)) (q (w 0x256441e87ff060a 0x261c42385bb0e4a 0x131449085809573 0x12dc5488ab89243) (w 0x180a548c8390ade 0x15bc25b8a91060e 0x2a642b64a91930e 0x16ec3928959107a)))) (q (q (q (w 0xe84241456d908e 0x94414f81070baa 0x8bc54a893d0b96 0x1d5a54cc8430f42) (w 0x1ddc54c8ab9934e 0x124c0964abd85b2 0x94414f877701ee 0x12dc54a8a990b96)) (q (w 0x2af455c88430f42 0x18dc25b856d05e6 0x261c2dd87310c86 0x4f4552456d908e) (w 0x2a9616c88b89533 0x3bc54c87770926 0x18a431b867b0ada 0x1b7c39288c30e62))) (q (q (w 0x15b642385bb0e5e 0x2a8254cc5c10bad 0x5fc0cc84e509ae 0x2ae6126866e89af) (w 0x135e2aa857309ad 0x29de2bc8a770bc5 0x20fc26bc5ad09ad 0x2af613c883d030e)) (q (w 0xafc55e8ab314ed 0x2104409879f061e 0x1c9c44d87310cf6 0x1cb438987251186) (w 0x85410888470b76 0xb3c32e4a77843a 0x67405e860f04f2 0x3cc077805f00b6))))) (q (q (q (q (w 0x29fc53b813d0eee 0x1e7c2b68215043a 0x18dc33d88411026 0x211c2b785bb0e62) (w 0x15fc2ef84c28adb 0x2a442b682888f3f 0x15b641c8987032e 0x1ffc4c3c22505d9)) (q (w 0x1a2c2b682a10572 0x15b642385bb0e62 0x29de295852d0af5 0x2a460a6814b0341) (w 0x2e255ec6370e31 0x20ca55fc40b01c2 0x1d92560c06b00ce 0x2b0e3df8885152a))) (q (q (w 0x238a562c63701e5 0x2a4439388f11276 0xf341e48a770caa 0x1b7c39687130f3e) (w 0x2b1402d805f0e5e 0x32420b4ac78e62 0x2b2e18d83171593 0x2b1e39388f1158e)) (q (w 0x2b363be813d0eb9 0x3ba563cac70b75 0x1c642bd4acf8c6e 0x177c551865f0a7e) (w 0x1b8c20a84bf07f2 0x11b40648acf0d7e 0x220c3de82d105ae 0x1c643cf4ad19062)))) (q (q (q (w 0x3245674ad38dc6 0x21c45688ad315ab 0x17c4d84ac7958e 0x11b406480f5082a) (w 0x2b1e563856c9363 0x150e32c86ff0a85 0x1842568c0c101dd 0x3cc569c05f00b6)) (q (w 0x12441ba4ad795a2 0x2a8c26284c308d6 0x176256dcad715b3 0x14ec23180bb1366) (w 0x138c209841702b6 0xc5c18e881f09ce 0x256c53b8adb0636 0x230c36f87131522))) (q (q (w 0x18dc32a88f11136 0x1c9c392872f0e5a 0x12fa4d9c5bb0e62 0x122c4ad8add91d2) (w 0x15741ba4adf88ca 0x1c4c2c0857f0a7a 0x2b5c56d8aa30dba 0x57c0c08a9a8dbb)) (q (w 0x9d254dc1a7034a 0x2b4c54d4ae1849e 0x2b643298a9b95c2 0x18cc31888a30db6) (w 0x1b7656f86dd0c5a 0x1ef4441883110e2 0x194c39649b39366 0x2a442ddc5bb15c7)))))) (q (q (q (q (q (w 0x26cc2b64ae58f7a 0x122c25f49b3958e 0x254a232c465158f 0x2b9e262858108c6) (w 0x1754574c3a10aa1 0x230c44c841495d7 0x12fc36c86d711e2 0x2bbe2c8827495db)) (q (w 0x2b62578c5cb0bad 0x11ac4aa4ad988ca 0x2b1e2338ac692ab 0x2f43088af39546) (w 0x2bd602d805f01de 0x94c22080e3063d 0x7740bd4af78b32 0x121c57b826d152e))) (q (q (w 0x10942318339097e 0x195420181970846 0x77639786df0e62 0x7721cfc39f00f5) (w 0x18dc57a4a9793ca 0x1cc4562872f0dbe 0x1cb4389879f15ef 0x1d7257cc72f0dbe)) (q (w 0x2a8c54d87ad03ba 0x1cc432a867b12b6 0xf4c1e387251186 0x4b408a84be95f7) (w 0x1df424980ef022b 0x19ec4ad8aa31536 0x1cc432186550c6e 0x1cbc36f87251186)))) (q (q (q (w 0x2bf44f28afa95fb 0x184257dc7310c6e 0x6840d3818500be 0xdd454d854303ae) (w 0x130c233846f076e 0x2bec2c0857f098a 0x195433d8af915c2 0x1cbc36f872d0e26)) (q (w 0x2bd45624af98e62 0x2bdc2dc4afb8c6e 0xc1c4f2826895ef 0x2bdc4908ae70b3e) (w 0x18dc36f871315f2 0x16e4398872f0e5a 0x13940b2832c860f 0xd4421e4af789c6))) (q (q (w 0x29dc548830695f3 0x1cc432a872d0e26 0x2bea183c9b30b72 0x2bee53b86551522) (w 0x1c4c398872f0dbe 0x180c57385b90e5a 0x1cbc36f856f096e 0xc1c2dc872d0e26)) (q (w 0x2b9e05e80ee860f 0x182e562860b0cb5 0xab417582c1058a 0x1954548868b05da) (w 0x140257ec63715ce 0x2c0626c8aff830e 0xf1c1e98a970ea5 0x1d4e3cd87310c6e))))) (q (q (q (q (w 0x155c21e83511045 0x130c2bf8595090e 0x124c2f34a979242 0x4d43a94b0385b2) (w 0x2c0c21e84430ee6 0x13f441185ad06a2 0x230c4ac8a970ae2 0x1cb438986df0e4a)) (q (w 0x1cbc18c831d0806 0x1c9c44d881f09c6 0x1d4e18b831d0b72 0x2a5e06a80d70629) (w 0xc1e4d98753060d 0xdd23a9c81715f5 0xe541db84491536 0x130c2c0857f0f3e))) (q (q (w 0x1e7e53b8a91098a 0x1cbc36f867b0ea6 0x1cb438987310caa 0xc1c42688170b72) (w 0x1d4e1a78364860f 0x38c07080d7063d 0x118c22184230842 0x21ec25f85ad06a2)) (q (w 0x14fc2bd85570bbe 0x1efc16b82d10cbe 0x2c1620188830f7a 0x2c1e33d86551535) (w 0x19e431a8af501e5 0x2bd65638aa31536 0x2c2621e84871171 0x27c443d85ad06a2)))) (q (q (q (w 0x1d1457a864d1146 0x2a8c3de8b070df2 0x2bd64188883158e 0x2bd416c8b050f0d) (w 0x20c44418ac71546 0xe6c39a4af58806 0x12c425783650846 0x2b3c3c380590176)) (q (w 0x10f458482d9158a 0x27c443d85ad06a2 0x1b5c33d89591186 0x2b4a582c4030dc6) (w 0x1c6431b8ac515ce 0x2c145638af51546 0x20c444187bd078e 0x130c2438af895a7))) (q (q (w 0x155c43d85ad0806 0xb443054af58afe 0x256c58383748c17 0x18dc4618ae70c16) (w 0x157457a86e30dae 0x15fc29f853d0abe 0x20c444187bd0b02 0x16b457c460b90e2)) (q (w 0x130c43d848715eb 0x1c5c4ac86df13e2 0x21c4569860b0e1a 0x1204480460b8806) (w 0x2c1606b842295f3 0x2c1e25884af0e69 0xc1c4d9860b10ad 0x182e05e860e860f))))))) (q (q (q (q (q (q (w 0x1cd419084791609 0x11041a9834b01c2 0x2be458387bf087a 0x136452249b38806) (w 0xd041a8887b1617 0x26c41e484c4961b 0x1e7a4aac95508da 0x26c632a867b15f6)) (q (w 0x3400980170d9d 0x1fec36f89b095f7 0x1cbc3968713100a 0x1a2c17685b90e62) (w 0xae415085b90e62 0x2b4c3cf49b1860e 0x1ef44aa88471062 0x1b7c43888311106))) (q (q (w 0x23c431886510e26 0x1a1434386891146 0x203c17686810d06 0xa8415c89b110ae) (w 0x66454e4307860e 0x25560c282768f3f 0x9d406681851571 0x26c65708aaf04f2)) (q (w 0x2a7623683cd0989 0x3ca557c2d30bc9 0x103c33e4ab980b6 0x1eac13984e70bba) (w 0x5340a7814b02a2 0x1c9c44d87310cf6 0x14ac2968578881f 0x130c2078adb15a7)))) (q (q (q (w 0x1c4c3988637098a 0x1cbc36f84650e5a 0x13943d5440f8b72 0x3ca587c14b02a2) (w 0x21ac2728b11833e 0x15dc5878adb0a5e 0x1cc431b8465081e 0x1cbc36f87271136)) (q (w 0x23c4565840f8b72 0x15b418385b90e4e 0x8545588a9e8adb 0x230c398867b043a) (w 0x112439687130e4a 0x1b7c2618491098a 0xc7a54fc5b90e5e 0x108406a80d706a6))) (q (q (w 0x2a7c3d68423087a 0x121c26284630806 0x16e439786df0986 0x3d40cf84ea953f) (w 0x108c21080bb064e 0x14ec2bc855710d2 0x100c2ca85ad0bb2 0x5340a782769563)) (q (w 0x2c4c5698a9e9627 0x19ec26284631562 0x1cb438987271136 0x1cc431b872f0dbe) (w 0xb4432f4a9f8b72 0x2052553caa71566 0xdcc297886b1622 0x15dc5878aa7036a))))) (q (q (q (q (w 0x87410a8a9f0792 0x1c9446187271136 0x6d62dc87310c6e 0xc7440f8b1109cd) (w 0x1c9c44d81b5062e 0x6d62dc87310c6e 0x118c1b9c9e50845 0x2a7e20184c5102b)) (q (w 0x230c398867b156d 0x1c4c39786df0e4a 0x205c3d185b90e5a 0xc1c0da884d10a2) (w 0x27d458141b58ada 0x2a9c54f4ab18926 0x1e4c3fd821d042a 0xae440082251012))) (q (q (w 0x230c36f856d036a 0x1cc4392872f0c6e 0x6d618382250b72 0x27c42f184d710f5) (w 0x228c4ac88c304e6 0x171412682d11136 0x2b6c32f862f0c5a 0x87410a846515b2)) (q (w 0x21c441888830f7a 0x15b616c89b089af 0x135e26b8ad50dc5 0x20cc4d8c0e31211) (w 0x1084211833901aa 0x118c2438ab38806 0x2ade42b84c50986 0x9cc569c19d01e5)))) (q (q (q (w 0x19ec31b824d05a2 0x2a9c55187450cbe 0x1e1a553c21d042a 0x130c55b8b158926) (w 0x220c3de8ac7154e 0x2b4c4e44aa79062 0x21ec2d689b30f0e 0x19ec31b895913e2)) (q (w 0x215c55386e30dae 0x2c0c1dc8a2a954f 0x190439f812f025a 0x124c16c86790cea) (w 0x2ade461862c8773 0x6742c580eb0bca 0x2ec1dc89c904ea 0xb64231846f0846))) (q (q (w 0x190c09643b98926 0x22e258bc74515a7 0x1b8c36b867b1186 0x211c55388709173) (w 0x6d4183885709ae 0x20d42078848836b 0x2b5c56c4307836a 0x1cbc36f840f8c6e)) (q (w 0x1cc432a8a91106a 0x16e4396871314ee 0x6d44248307036a 0xd4446c887c860f) (w 0x27c443e44d78682 0x38c4a74aa78b5a 0x14040cd84e4929f 0x21f42b880f309b2)))))) (q (q (q (q (q (w 0x10f41a0835109ae 0x205425f44d7954e 0x21cc54f84d7090e 0x1c9c44d87310c6e) (w 0x1cbc36f872512b2 0x6d418384030b72 0x20ca183c1b510b2 0x223a26bc0e101c6)) (q (w 0x178a0dac1b5060e 0x104a183c1f303ea 0x179a40ac31b062e 0xf5a54fc1f303ea) (w 0x150437f86a3134e 0x131425f838f0756 0x1b7c398863703a6 0xdd2553c5b90e5e))) (q (q (w 0x2c6643f8ad995ae 0x1cc431b8ad70d69 0x2c76144826e9637 0x231258fc6371571) (w 0x18dc58d83d700c2 0x131425f83ab0e62 0x23c440a872f0dbe 0x185c194889b161e)) (q (w 0x16e439381b5154e 0x15043468664954f 0x19960e9838f0456 0x2c6e30a86fb0a81) (w 0x2c8629581d3071e 0xc3a58dc52b1635 0x74c58d4b2385be 0x7c413d8306964b)))) (q (q (q (w 0x18243314b2783e6 0x1854356422b8456 0xb44139466387ae 0x18ac18e8af68d5b) (w 0x2ca61eb86af0d22 0x13ac2c7819904e5 0x226c398867b09c6 0xb441154b2b8e4e)) (q (w 0x13ac59581cd165b 0x1502597cb290716 0x9343564b3183a6 0x1bec27386090332) (w 0x15043cb8317063a 0x1cc433d852b1636 0x1a5a356c7271136 0xc5c012832d0c22))) (q (q (w 0x2ca42978af68f2f 0x1abc348868d1662 0x2cb4595469187ae 0x7340cc830712d2) (w 0x13ac587858f0b0e 0xdac1c5838f09c6 0x226c398867b0d22 0x16e439288c30e4e)) (q (w 0x1cc431b848b134e 0x9da1b5c3ab0b72 0x18dc33d80f3033a 0x2a9c0da836a9653) (w 0x1cbc36f84bf098a 0x14bc272436b8b72 0x1c9c44d8b2e954f 0xeac3988637134e))))) (q (q (q (q (w 0x178a595cb270916 0x7c413c4b2d8aca 0x28ec1eb4b2f83e6 0x2cce0ad8b1c9477) (w 0x2cd60fa81f114d9 0x2cde02f80cd01e9 0x1394375c6eb0e59 0x24ea59cc4d90b6e)) (q (w 0x205420a841b0652 0xec41db84fc9677 0x2cf631b8730876f 0x139259fc5b701e6) (w 0x2cbc0cf858f0cca 0x18dc33d80f31652 0x2d061c5832c8ccb 0x138a5a1c38f1661))) (q (q (w 0xda41eb4b4589b2 0xe54275436986de 0x2f44d0436f8722 0x17cc3fd4b478d4a) (w 0x108a5a4c835105a 0x163c5944b4b8806 0x2c441b78b2509ca 0x2c4631b84490922)) (q (w 0x1cc4393889b0cc9 0x104427146658b72 0x269c332441195ee 0x2d2458886658986) (w 0x1cc431b836b036a 0x1cbc36f87271136 0x2c443984af78b72 0x2c462dc87271136)))) (q (q (q (w 0x2d36136859f0bad 0x2c443324b4f8572 0x1cc431b836b036a 0x19962dc872f0dbe) (w 0x2c4627182b912a5 0xc5c18e88350ff6 0xdac2318af70cca 0x19962dc87271136)) (q (w 0x2cb257bc3951649 0x24bc31582c30e06 0x139459c85870a5e 0x230c393889b06de) (w 0x27ea1b7c5b90e4a 0x3d44b480bb0512 0xdbc0ad819f0332 0x11242488af7161e))) (q (q (w 0x19ec1b581b5032e 0x1c9c44d87310c6e 0x86410982e30b72 0x197c38049fb8cca) (w 0x1782596c52b1662 0x17825a8c5310a5a 0x24bc1d684110b0e 0x2cb432f869708ce)) (q (w 0x2c7415082e90586 0x52c0cf80f50176 0x18dc345819702b6 0xb8c393889b0e62) (w 0x130c1c682190426 0x230c5a8872f0dbe 0x256a34bc5b90e4a 0x2bde5968af70586))))))))) (q (q (q (q (q (q (q (q (w 0x139459c85870e15 0x2d44393889b15ee 0x1c2e2dc87251186 0xb0c2c38b2d09c9) (w 0x1c2c1d685e70bc2 0x1c9446187271136 0xcb2385c38d0b72 0x2cc437f869508da)) (q (w 0xc0a88b0f09ce 0x130c1c686970e16 0x226c1b581b513f6 0x16e439786df0e4e) (w 0xe33282190426 0x178c2b284d90821 0x1c0c34982c30b8a 0xdae31586a5125e))) (q (q (w 0xb0c208c5c50bc9 0x130c34b870a8d2b 0xdc435684e28d2f 0xdb418b831d06ce) (w 0x199410982190006 0x6d42dc87271136 0xdb61ca84e28007 0x17821b8cb3d0b71)) (q (w 0x199624884c3075a 0x130a356c52b154d 0x100c1b943af875e 0x1bfe2a4817a86e7) (w 0x1cc4381c63706e5 0x27ee231870b8b72 0xc4fd846d1079 0x2a9e01181a293f7)))) (q (q (q (w 0x3cc127805f0c1d 0x1eac435865d1652 0x2bde31b8ab9103e 0x2bdc16082a505d1) (w 0x1cc434582190426 0x124c25f4af78b72 0xda40958100961f 0x73c31c86b1024a)) (q (w 0x8ac4d0827903a2 0x93c02f8061033a 0x2cbc59480f3049a 0x1b7c55c84bf098a) (w 0x1cbc33d86370c7a 0x1eac43585b90e62 0x1aca080caf7103e 0x49600680170026))) (q (q (w 0xc0da89fb0201 0x59402f81a68007 0x4ae20188fa8203 0x24620e8c19b04ed) (w 0x18d407746398006 0x2bde06b86d493f7 0x2ec1b8c37101dd 0x18cc32981a49653)) (q (w 0x16e457181a696a7 0x2d564e781a695c7 0x1f0c51c4b5781ea 0xdcc3ff4a398572) (w 0x2a6654c866486e7 0xc7441a8b491621 0xae454c4b11862e 0x211442486a50be6))))) (q (q (q (q (w 0x2ae44d0870b1082 0xdcc393889b1622 0x1cbc36f87310c6e 0x2b9c2db87251186) (w 0x2a44080846708de 0x16dc39886370caa 0x18e42318003036a 0x69c05d8b3286e7)) (q (w 0x11b41b9463981ea 0x18dc32a863886e7 0x1cc42dc4639832e 0x2a664058afa8e17) (w 0x13aa57dc48b0c55 0xe3c30b4b1182b6 0x1ac41eb46178716 0xfec02d80611342))) (q (q (w 0x185c064841501ea 0x205426284bf0756 0x18dc47886df166e 0x2b9439887270e5e) (w 0xc358c1b50b72 0xe2c51d4ae586e6 0xc7457e4a3b9682 0x2c7257ec6ad09ce)) (q (w 0x28ec57e815b13ca 0x1864150863900c2 0x1c9c44d8637032e 0xeac39886550202) (w 0x1cbc36f84c5097e 0x2bec35746398b72 0x74257dc3ab07ae 0xe3c27184eb0b1e)))) (q (q (q (w 0x28ec44d867b15f6 0x195408083ab00c2 0x14ac29784e295f7 0xeac0308a3b15f6) (w 0x1954393889b0202 0x150257dc5b90e62 0xf5c0af86af0d1a 0xc741b384e309ce)) (q (w 0x226c0308a3b15f6 0x1cc432a81010e4e 0x178a1b3c3ab0b72 0xd9c079468d8b8a) (w 0x12fc2dc87310c6e 0x16e439786df098a 0xd9e1b98003036a 0xdce212839b0909))) (q (q (w 0x16dc51dc6f50e59 0xd9e572836695f7 0x2012572c0170641 0x2bf61b380031232) (w 0x124c5668b230ef9 0x11ac26284bf079e 0x20f42328ad706ea 0x19940e482310e06)) (q (w 0x175c2a485c10b96 0x21ac43687ad0bb6 0x21bc2f9881f0f56 0x7721e7c6370572) (w 0x2ec030875d159a 0x18dc3d680ef01e6 0x7763be83c70e62 0x2b5c1ba838b1355)))))) (q (q (q (q (q (w 0x122c24981dd107a 0x118c26284bf0756 0x21ac43982b9079e 0x1cc431b881f0f56) (w 0x1c94461872711e2 0x7762dc872f0dbe 0x2bf21e7c69b0d49 0x6d4001836703ba)) (q (w 0x84c10c865c8007 0x1cbc36f869683bb 0xd9e10c82130b72 0xdbc0cf836b01e9) (w 0x226c3988637164a 0x16e439288c30e4e 0x112424882190426 0x1e8c23781fd06ce))) (q (q (w 0x1cc43458851102e 0x25a21b3c8010b72 0x13ac27181990b1e 0x88c59086910716) (w 0x13141d5848b0c72 0x6d42068367097e 0x226c398867b102e 0x16e439786df0e4e)) (q (w 0xd9e001884d1002 0x185c11183ab0cc5 0x11b435884bf098a 0x6d41b3883908ca) (w 0x1b7c3938851102e 0x213440085b90e5e 0x4c37243678006 0xdae4298017001a)))) (q (q (q (w 0x2a3c03d8031169d 0x1d641ed808f0136 0x8c459f805900c2 0x172c2e4836b0392) (w 0x176c2eb85470a92 0x1e94429819708c6 0x2caa018c5f30572 0x1cc433d87251186)) (q (w 0x185c56c436f8b72 0x205c3d18b2106de 0x18dc39382e310a2 0x122c26283ab0e62) (w 0x215442c8031097e 0x21342dc872f0dbe 0x1364286884e86df 0x1a941c7838b09c6))) (q (q (w 0x205c3d18ae71342 0x2154393889b10a2 0x1b7c26284bf0756 0x2ae432a81010e5e) (w 0xdbc2dc87310c6e 0x216401884bf0916 0xd9c2dc872f0dbe 0xc42681b510aa)) (q (w 0xbac4b681a48007 0x3540f18a7a8063 0x2c521b3c8c904a6 0x20cc1a9843f01c6) (w 0x1efc243828906ce 0xd921b7c4031192 0x1a2c17446398662 0x1a5e23688468d23))))) (q (q (q (q (w 0x1a14096811905d1 0x1d142f246b18c7e 0x1e8e34a892e8e07 0x25b6318868505d1) (w 0x26ae49780f3054a 0x1b8c53dc6371189 0x2b661948944959b 0x1e8a573c5cb0bb1)) (q (w 0x84c10c866311d6 0x183c0ee48eb8446 0x19ec1748ae1054a 0x16c59d86bf0d16) (w 0x26aa57ec0c900be 0x86457e89450652 0x20c444187bd0426 0x185c1ba494588da))) (q (q (w 0x18c436f8ad7098a 0xbac34186850d12 0xdbc423846d128a 0x1ef40cb84910916) (w 0x203c16488311106 0x25165838ab286df 0x3bc31686310d61 0x108c05d89450f0e)) (q (w 0x25a2358c40308c6 0x2c242c585ad14d2 0x1b5c33d88c31216 0xd4c35884bf0dc6) (w 0xd9c4648af91066 0xb243df81970806 0x251644786970d63 0x25144d5c0c915d9)))) (q (q (q (w 0xa241b786b1108e 0x215c44788710592 0xdbe001880f032e 0xee610982190771) (w 0x10fa358ca831575 0x9d226bc4d7160e 0x251645188c31376 0x6924ddc2eb0d02)) (q (w 0x26dc0d146ef8dde 0x26de26c818709ce 0x17a431287090ac9 0x61c0c0858b0106) (w 0x4bc4e48275008e 0x18b431f88a31186 0x1cd2023c2d901e6 0x152403c85d50b92))) (q (q (w 0x223c2f9830f05be 0x4f411f88850f7e 0x22c04688e50107 0xfc409e80a1013e) (w 0x1640308765047e 0x17a644588850f7e 0x24c1a583db0789 0x17240e487350ace)) (q (w 0x175c2a385490b96 0x24e44287bf0bb6 0x2a6c13a81810f3d 0x226c451865304f2) (w 0x2b5c317862d0c66 0x20c444187bd06ea 0x18964d9884715b2 0x2b5c10d815f16a9))))))) (q (q (q (q (q (q (w 0x2b643318375125e 0x189416882d7098a 0x1ef44d98847159a 0x122c24888311106) (w 0xae42f9809308c6 0x222c24384930f0e 0x9e42ef8aba8437 0x18b445189590c4b)) (q (w 0xc3a384c18701e6 0x1c2443d479f827a 0x215c447821b0b5a 0xae42f980928437) (w 0x86a049c463111e 0x21c424987870bd2 0x86e1b781b50006 0x136455d83b30a01))) (q (q (w 0xb5433745e9830e 0x9dc13c824d049e 0x6840e984e48cdf 0x195444d866f02be) (w 0x19be37c86f10cf6 0x222c384c5f3111d 0x29a62018af49367 0x3542e480891065)) (q (w 0x176c21185d70a92 0x1bfc1364a9b910a 0x16542cc841f0baa 0x1cd41a5843d06ca) (w 0xae457c8a9b08f2 0x100c46489b3111e 0xfc411f8059032e 0x26ce44580610eca)))) (q (q (q (w 0x1404559c69f068d 0x18dc4ac8ad70bd2 0x61c26c86e30dae 0x185c3788500959b) (w 0x1a7c26c8663068e 0x28230bc6b506d2 0x19bc3c3813d0106 0x220c3de83a70bd2)) (q (w 0x223c15c823f1062 0x2cea041c18709b2 0x2b5c060862f11e2 0x12f404186170c22) (w 0x21ec0c3846d159a 0x26cc041c8470a1a 0x21c441888830f7a 0x17c02c88570436))) (q (q (w 0x1d941f8836f00b6 0x6d4001888b00c2 0x10f41a58734897b 0x272230bc5950b92) (w 0x1e1c337c0f3114a 0x11e439a834b09ae 0xae457c86170bae 0x21ec0c38709111e)) (q (w 0x185e20188c914d2 0x1ad63718b1f1599 0x1e1c04989b3897e 0x143443d81870cde) (w 0x20c43de8617108e 0x21c425e888b10ae 0x86c1b781b50006 0x26c2a4807a8127))))) (q (q (q (q (w 0x12cc1df83c10b0a 0x2be454d8b0708f2 0x2324384888f0572 0x8fc42b84b70806) (w 0x220c3de808307e2 0x86c04988711062 0xdbc02d805f00b2 0x222c030876507e2)) (q (w 0x223a041c1b50006 0x26ca25ec40315f2 0xae42a385db08c6 0x1c2425e8847111e) (w 0x61c3378787160e 0x1ef4041850d10f6 0x86c04988711062 0x215c0da888b06de))) (q (q (w 0x172c2ea40038006 0xbac0ce89c88107 0x2b82049c68b0cf6 0xdd44d08ad7114a) (w 0x11bc331419d8d4a 0x15407241b588ce 0x268210dc441087a 0xdbe55c8ad1166e)) (q (w 0x9cc30bc67b0df1 0x124424586a48cdf 0xcac194819c8e13 0x1b6c1d7812e914b) (w 0x3cc31686310c7e 0x1b6e23689aa875f 0x11c3188223137d 0x1932023c3af01e6)))) (q (q (q (w 0x230c4e043af923a 0x12c454c491d9146 0x273c07949ab895e 0x1b8a4dfc1a51367) (w 0x83447249c1958a 0x4f452b82031442 0x12fc235819c8407 0x8c40e4420d88ca)) (q (w 0x54c13342398472 0x225426148e582ae 0x1c242f049cf81ea 0xd2c1a98ae49537) (w 0x5c00986e0958b 0xeb45814acd9102 0x1b8c3a2820d0986 0x11c02f805b0126))) (q (q (w 0x20b443f87b9108a 0x26ea023c2d90926 0xb642498047044a 0x2ac455b8ada808f) (w 0x15b2106c2d915be 0x834371867b0c6e 0x2012106c215043a 0x1ffc406820d0dba)) (q (w 0x11c3c987fb1012 0x228c13a404785b2 0x3aa2b6c681041b 0x190c049812d0226) (w 0xe2c271409385b2 0x242c1d685870f46 0x24c37687451606 0x1a8c38083691686)))))) (q (q (q (q (q (w 0x124c15281dd0cbe 0xee426082190426 0x18b436b889105d6 0x1ee424989450d02) (w 0xb1c437882d10fe 0x44e20188c88127 0xda61a584b10879 0x110c22d83311589)) (q (w 0x38405c842513fe 0x44c201825301aa 0x116c1be84848773 0x2e41dc8b4b13fe) (w 0x5412980d501c2 0x253c08984b70daa 0xe1a380c5ab0806 0xc941908157132e))) (q (q (w 0x251616489448f47 0x265e16482250db9 0x1a9c18a86a90dc2 0x1a9e36686cf0d66) (w 0x1372558c9d90835 0xb244dd4ab78a6e 0x21f2568c4871377 0xbac340891d030e)) (q (w 0x277c1754ad78592 0x88c54349df8592 0xb34249890e950f 0x24e049878495b3) (w 0x1052572c0d50849 0x20ac1344aed91e6 0x1e144cb87769057 0x1df43b987810ed2)))) (q (q (q (w 0x1b6a023c0470ee2 0x102c0708441090e 0x18b458c49978592 0x24743588389075a) (w 0x121c2588acd0986 0x38c4a7843f0812 0x21bc02386a706a6 0x2b7c0c387b9105a)) (q (w 0x23aa353c8450592 0x1ac44dd846b0ac2 0x2b7c21e8487097e 0x208c36e446b8592) (w 0x1c4c4f88a9114ee 0x1a1434389590ca2 0x89416482eb0d02 0x1ad420786f88dbb))) (q (q (w 0x1ffc406880713e2 0x20143c987fb1012 0xd7c5728320881f 0x23ae089840306a6) (w 0x39248ec04b06c9 0x10f402a88eb002a 0x2b5a57ac40313fe 0x121c408888d044a)) (q (w 0x143c2d5870115ea 0x1b7442447018a3e 0x147c2878701111a 0x1c0640888730006) (w 0x24c1dc894f0dc1 0x10f424389bb0446 0x100c44087bb11d6 0x2b4457a40938226))))) (q (q (q (q (w 0x1e8a1dcc093044a 0x2be44ff843d01c2 0x2b44201894f06d2 0x44c04982250772) (w 0x19ec4e487708127 0x27c421e86f91356 0x203440388eb030e 0x2be404988050f2a)) (q (w 0x185c13c40938806 0x11ac1a085010773 0x11ae26c81870592 0x67c44d88a509cd) (w 0x9e44e1867300b6 0x67e3dc887f105a 0x26ae24885610d61 0x22940ce88f1138d))) (q (q (w 0xc4175805b0d06 0x21fc23583f5033e 0x20b435a84d9030e 0xb244d58adf0f72) (w 0x11c4cb86a70036 0x1ee442288790d6a 0x1c04049886f105a 0xc2d5851f0a1e)) (q (w 0x11e549883c8063 0x11c36e881f15b5 0x1b7c4ad8a9114ee 0x230c31886510e26) (w 0x1a14343868912b2 0x89416482eb0d02 0x143c38080930062 0x103c00185ab0a3e)))) (q (q (q (w 0x147c28787010126 0x1732018c0030b56 0x23ac21081c708aa 0x15ea023c40306be) (w 0x24e2728a6d0332 0x17820cec40b0645 0x1e220cfc4bf11d2 0x155c358840f85b2)) (q (w 0x2bd4243887d10e6 0x11c0ab85a688ab 0x1b52023c40311d6 0x253c023844301c2) (w 0x100c089888d08aa 0x2adc2df85ef0bf2 0x11e2d5827f0a1e 0x119441a888715b5))) (q (q (w 0x18dc36f88490f82 0x21f44f886f90dee 0x143c023888d10e6 0x9fc2df85f90bde) (w 0xc600185ab0062 0x27c417586f30d09 0x213c023c2250592 0x200428f850f10aa)) (q (w 0x1156018884d0006 0x175441586ff04cd 0xa235c5950b32 0x155c04945f98a3e) (w 0x27142df409389b2 0x17e442c85ef0572 0xc018845504fe 0x17e604687348007)))))))) (q (q (q (q (q (q (q (w 0x9d2353c8151025 0xedc26146b1858e 0x1ad60248346876f 0x9da36ec2c7025d) (w 0x1bfe32e860f031a 0xedc1d683a909f9 0x27c015809c875b 0x87e10f82ec876f)) (q (w 0x12fa0b5c1d702d5 0x1b7c397470191ba 0x229619b817a902b 0x27404f802b00f5) (w 0x23a603d80a08057 0x12b4475c3d909a5 0x26ae33e873c932f 0x237a4e3c5ed0b7d))) (q (q (w 0x131c2644a93893e 0x2b462f885d28993 0x174a56bc47d0851 0x13bc3aa4adb8a8a) (w 0x2bf614b810e95eb 0x2c2636b88a10861 0x12fa58ac5890861 0x1bd45854b099612)) (q (w 0x2c7629d84e29633 0x131258fc5ef0b7d 0x18324d7c57f135e 0x11ac4e248dd91ba) (w 0xec279817a88d7 0x2c862c48b0889e7 0xcba452c3391149 0x5ea197c6050d1e)))) (q (q (q (w 0x110a347c26b03c6 0x22942144b238806 0x35c06a86aa964b 0x263e4c784be9657) (w 0x13f2599c55d0bc1 0x23b42804b3b91da 0x28a4492857891db 0x100c21049258aae)) (q (w 0x4f454a83089687 0x2d6619b842096ab 0x287a592cb2504d5 0x15fa50fc8a112b2) (w 0x11f42ed4b5b878e 0x2d7e08c812c96bb 0x13925b0ca150bc5 0xff45844b6389b2))) (q (q (w 0xf6448e844496cb 0x11d420f847b0026 0xfb4269491d86a6 0x1124225841496cf) (w 0x5340a782728897 0x2dae52d843296d3 0x16c25b6c31b0632 0x33c4824b6f8dd6)) (q (w 0x246a5b8c3170636 0x23c4564491b84fa 0xc5c18d85b50e4e 0x2dce2fa88349593) (w 0x16d45bac8a30e49 0x97a5bcc27516ef 0xb2413a4b7b848e 0x27ee4fd866c96fb))))) (q (q (q (q (w 0x2e060638b7f84be 0x11025c1c2470556 0x16ac22d845d0162 0x27664ec8416970b) (w 0x2e1e06383170636 0x108a5c4c5fb099d 0x204c5c5c4210072 0x11745c28315170e)) (q (w 0x146426e4b8588ae 0x16ac41385a706a2 0x19dc37a8500970f 0xc640c38277171b) (w 0x9141a88823063a 0x117422f843d170e 0xa043e485ab08b6 0x2ac25c2cb850fc6))) (q (q (w 0x20d25c3c0c908da 0xc5c5c3881b138e 0xc545c58813170a 0x16ac22d84410162) (w 0x3ba5c2c45d08ae 0x283c4094b8f818e 0x181e06486069723 0x2e2c21180ab0629)) (q (w 0x22ea5c9c45708ba 0x204a5cac48f0592 0xc642194b978c0e 0x123c3064b998636) (w 0x2e6456a86ca9737 0x205c5c9881315ab 0x252c12f4b85970a 0x16d44b887249297)))) (q (q (q (w 0x204c5b887e292e3 0x2e4e38d8a6e96e3 0x108a5cecb6d102d 0x11745648813152e) (w 0xfb42654b9f88ae 0x1cc431b8b8e9743 0x2e963f18ba38b6a 0x2e165c28831173e)) (q (w 0x232e2eb82a11195 0x1c9c5cfc8f10c0d 0xaac3ba4ba78b6a 0x1dd25d5c68b1753) (w 0x16d439887758d16 0x2ebe37584e2975b 0x175c5d8c2a11759 0x2ece22b845f0be2))) (q (q (w 0xc5c5d7cbaf0b65 0x94c0874bb5863a 0xc644b84bb784a2 0x2b4c36549718636) (w 0x12a41ec84cc95a7 0x2ed65da881e9773 0xc6c18c8ad3086d 0x1fc12f4ad3893e)) (q (w 0x2eee23e883480ff 0x1bae2db86eb09cd 0x2ef618e83171319 0x2bfa47dc5ad11f5) (w 0x9ba57fc31d0632 0x9b25dfc17304fa 0x2ede15c8b85176e 0x1bae18e83170dd5)))))) (q (q (q (q (q (w 0x10925e0c81f02b6 0x14244114bc3866e 0x16d4392895915fe 0x2edc5e08bbf0f92) (w 0x1bac40f4bb78572 0x2ede5db88348dd7 0x2ec54b89051025 0x2e9418b831b176e)) (q (w 0x2dae5b58816920b 0x1baa3dbc0c70f6d 0x9b4144815b02e6 0x2bec27e46eb84d2) (w 0x11042d688230aae 0xc645b688170956 0xa843754ba5863a 0xb243fd85af05d2))) (q (q (w 0x1fec2da87310d16 0x1bae05a80ab120a 0x2eae2da8bab0e61 0x1fec3758bb78fc6) (w 0x100c5ce46eb920a 0xc5423e8b8b173b 0x9b40b88288977f 0x2b244094bc184d2)) (q (w 0x1bac41a8bbf1593 0x2e9e18b8ba6977f 0xa5c5db8a971781 0x16bc5c2810f0536) (w 0x206c5d388130ff6 0x24143758315177e 0x25bc24788ba8dd7 0x832482c31b0632)))) (q (q (q (w 0x1f8c106c62d048e 0x109405d8a9701de 0x10f41ab84dd067a 0x42c0068a010962) (w 0x100c5c58481021e 0x209c48288170b56 0x175a5d3c2c9062a 0x2e2c2ce8bb795fa)) (q (w 0x2efe18a85ed08fa 0x2e9e5df8ba71035 0xaac20c86b905d1 0x1ae618b831b01a6) (w 0x1f24482851908a9 0x1ae43f1882b0502 0x43c23682970592 0x143c41144558ff6))) (q (q (w 0xc6c2e0871a8d73 0x16f40d94905863a 0x5fc0cd82110f92 0x175c164899505d6) (w 0x227c02c82a1120a 0x19ec31b861f01ea 0x1afc35b815b0d16 0xc6c06784170c3a)) (q (w 0x130a30ec247062e 0x1b5c3a182eb155a 0x1b2c45086c90d16 0xc524eac9d5091e) (w 0x1fec5d3881308aa 0x11565c286eb1062 0x118c18b80c91561 0x2bf4087829d0bae))))) (q (q (q (q (w 0x204c22a881b0bda 0x1bac4188b85174e 0xa6c08744558ff6 0x20aa22acb8508aa) (w 0x1adc20b4aad84fe 0xc5c18d80cf120a 0x2bf64098905848e 0x15425d3c3e109a5)) (q (w 0xa0c185823d0a36 0x2f0630f86ec977f 0xc5c0b184e904c2 0x1f2428c881f063a) (w 0x17541d0853b177e 0x3ba274c5ef0bae 0x274440b4bbf9166 0x91c06384e8978b))) (q (q (w 0xa7414c8aad0fc6 0x43c0de829b052e 0x20c45c2831508aa 0xef422142998dd6) (w 0x205c2d5829b8882 0x31c4988bc4853b 0xc6c18c82690fc6 0x13a62d5844088ab)) (q (w 0x31c18d831913a1 0x9fc3f1829d13a3 0x17541d0801708aa 0x2ac41385ef0bae) (w 0xa7605a80b1016e 0xe8616388b9097d 0x12a4258881b0ee6 0x16ac22ac441090e)))) (q (q (q (w 0x2d2c30e8812955b 0x25fa30ecaad08c6 0x175c2ec85eb09da 0x13b4231845489db) (w 0x169c30e87e304da 0x2dc05587fb0b56 0x209c00b80b50162 0x152c47d8ab688ab)) (q (w 0x16ac05a85a70bb2 0x181a276c0b1016e 0x206c40984bf11e6 0xc5c231847f0902) (w 0x187424384408c3b 0x2dc2d5845509da 0xc6436044558162 0x2e42276c4630636))) (q (q (w 0xc64276881b08fa 0x206c4ea882c89db 0x108c2f685eb1026 0x2dc18c84ed0bae) (w 0x115440b82c90156 0x204a14ec29d0ff6 0x2ac05b8ad50e56 0x179439c84e288ab)) (q (w 0x176c29d854b103e 0x121c254801708fe 0x17b422a88170882 0x2dc18e8317104e) (w 0x179222ac2c90162 0x145441644ed962e 0xa043e482250062 0xbac15587e304d2))))))) (q (q (q (q (q (w 0x17943a2868b05d2 0x205c2208817090e 0x25dc2f240318592 0x115440d8031091e) (w 0x2ac18d83190592 0xc605a80b1016e 0x1f8c0638bbf086d 0x2c7c18d831904fe)) (q (w 0x9fc1344455891e 0x206c3958afc8c3b 0x18743f1859508aa 0x1b062408b4a88ab) (w 0x12c400b89051026 0x205c2ca88270882 0x2c405b810d08aa 0xc43fd861d0fc6))) (q (q (w 0x2d42ca85c10b96 0x1fa018c29d0156 0x1fe18b831b01a6 0xb241748b9f0d05) (w 0xc5c08688fd1036 0x5c36088130b56 0x209c2208443077a 0xa8405880b70156)) (q (w 0x1dd205ac5ab052e 0xc6421986cb0542 0x2d605a88170636 0x5a03fc46d00fd) (w 0x204c27486c10962 0x16ac47e881b00fe 0x1f8c12389d1102e 0x2d43fd82b9021a)))) (q (q (q (w 0x2c401882a1052e 0x209c14c80ab016e 0xc63758831170a 0x1fe211839b0849) (w 0x1f2205ac3730845 0xba214cc82315fe 0x285427e429d8ada 0xc7418c8557115e)) (q (w 0x1156123867c86e7 0x2e622b6c2d915a5 0x205c41185571676 0xc642df89310b52) (w 0xc441a46c1863a 0xc6c18c84368063 0x10f402a8440886f 0x1374500811080ab))) (q (q (w 0x3c28c850f129e 0x100c2d5805508b6 0x1376255810a8223 0x1bae25589c90ee5) (w 0x44641381110061 0x175239cc39d0aa1 0x43c14b8a3f0b7a 0x1f8c29d859d0812)) (q (w 0x207c5de84e300aa 0x1c007831d062e 0x10fa2dec7c90b56 0x42c00980e306b2) (w 0x16f23bac00f08fe 0x61c37545bd8a32 0x206c18b86068dd7 0x23c444d85bd0dd6))))) (q (q (q (q (w 0x2bfc37c86f10cf6 0x1aec56545bd8f92 0x146c40f83191632 0x208c2de8521105a) (w 0x20d408888130a1e 0x100c02a41118062 0x190433c45bd8b56 0x1bae2f688348d77)) (q (w 0x1c3e271870f0af1 0x23ce18e83191489 0x23f6003800f01b1 0x241645f84ef15ad) (w 0x205c3b980f70ad9 0xae428f8a7081ef 0x19ec4b4456d84fe 0xdcc282858b0df2))) (q (q (w 0x61c18e83190aae 0x147c41645058592 0x15b43fd850512ef 0x25fe41385250f92) (w 0x9d433c86c91731 0x25fc3f182470592 0x208c40d86eb106a 0x25fe08888170a1e)) (q (w 0x4c22d84571711 0x27460a08997149a 0x20d44e8897f0ff5 0x206c37580f7104e) (w 0x25ba07bc0310222 0x3dc4bfc31b0632 0x1bdc3648111102e 0x208c29287c915fe)))) (q (q (q (w 0x25c441840f78a1e 0x124c3b9411181ee 0x118c25f84871362 0x204a4b8c4030846) (w 0x1cbc36f8971170e 0x205c01883170b6a 0x18dc07780bb0222 0x20c438580f71062)) (q (w 0x100c57c411181ee 0x27462c58b7892e3 0x1e6c16f80910391 0x117c0874091904e) (w 0x91c5c9445f8b96 0x175a4eac31d0636 0x12c44d84a018b3a 0x291612285a6947f))) (q (w 0x29c607b8b6d1061 0x175a22dc45b09b9 0x17d45db44dd852e 0xaec2eb4aad88be) (w 0x38c0a081070122 0x137408440918bea 0x117c2fa8aad0122 0x48c00f08b6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,14499438098204019703812),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(20,124521868339641412000743429),(21,62871669684270893737582734),(24,10402971715),(35,508963389520224297),(42,1108007568553951367),(58,3166850113202627131669033295454383770228129809),(62,47522051017481406482645616093443530756),(63,117112082899092),(64,47522051017484428944849675547108958225),(65,1153060608666992827),(68,4746623651983288989274405549965447),(72,626465670073291514455396507715),(73,911232080909486138256526188585),(83,15384953880132746117139),(90,9298167939327208341652),(115,14362591383),(116,5192876282482411811793592086970527),(123,16711376963),(128,1333121018260430853),(136,10402668611),(137,118211795656837),(138,106396024100598374300114965),(146,8634103167071704154212),(149,1108012516356300950),(181,10773389459995748507652),(182,10773348923201055662084),(188,810742502202318980),(189,1026915284316102788),(190,1026919682631049348),(199,10847144907794660253702),(200,95668787273862),(201,126455515512999),(202,126455112851590),(206,968389929234120836),(207,549499634189058140),(218,277330608913232198850987966480),(219,14499618255385133416482),(225,41543425797404741679896662700199133318),(232,1396143375027314697),(238,122105418783587037975224354),(241,828761849185280148),(252,170427658133519),(254,21475369008),(256,128452426897000134244352014),(257,633896029395834130855070261393),(262,18858098741),(269,9076798001593969787026),(271,1441187618913361937),(277,2271892338242268744948661323317264),(284,8892384591956164354210),(299,170978420703292),(317,170432557203494),(330,126035017979635242799349786),(332,196828017786947),(333,1108003719927685270),(334,35738289143858),(346,9335106447525834768546),(347,77380144655275690485457056),(367,8633945526239057166495),(387,210014908588079),(394,80273342496835),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(406,1459212463857246212),(407,247610979993596671374374518788),(415,1026937276964839556),(419,1468220762757849094),(420,1468229558850871302),(430,1035945575865442438),(435,64383048355751810078883987),(436,1108003719927685279),(437,981902380337037398),(438,13134536697925876686916),(439,14647975849154721423394),(440,991252),(441,549501283858931774),(442,15053020595190753755202),(444,923326993851793540),(447,932334193106534532),(449,986377388634980484),(451,119860593524899),(463,108313439215748),(464,436900847075991583),(470,13209454080476299665487),(471,163281637883942),(475,7674638256168252850309),(476,24092590118),(487,12064648055249806393410),(519,16912728127),(520,210013029646395),(539,188022797295683),(543,122060220711062),(546,123709488226454),(549,1531276106215890964),(551,126941712488478997090025498),(554,1878068121400131637),(557,1013432526134534290),(559,139105066508434),(562,193520556793941),(565,633901773785923822537653264552),(587,122407650373614628820762655),(590,1080990366486618164),(606,1117010919383736440),(612,9335178524913900683425),(619,74961333834901890245099640),(621,1837524729771876418),(628,1121518367436062870),(630,549490835746709530),(632,77380587629359778128920757),(633,108313439436965),(642,508963387238522921),(672,1639371844329504812),(673,269902968788186869195566759980),(680,1080994217999302828),(681,1135039063399170220),(690,13503521126143398363182),(692,131957436235982),(693,131957436235950),(694,77380587629362529391091893),(713,1927607717301207090),(733,2433145),(734,1121518367436087431),(742,138555311210682),(756,1612345298226110505),(764,74961444515344891086233720),(770,14351864145614343290884),(771,186923486978116),(772,14352044302795457003554),(773,14942159955973250269188),(774,193520556818517),(775,14942159955973048942596),(776,15089733908562725355524),(777,7748447747163028619411),(778,14352044320389790793794),(779,2941239),(780,66524816048176),(781,544997684701429808),(782,9187347846801680384148),(783,3547445),(784,27716370470),(786,108210298300761304390246438),(787,3481873),(788,3547409),(789,14499618272979467206722),(792,3449113),(794,3514649),(795,3547417),(796,959381083598143624),(798,3547421),(799,3383583),(800,3514655),(801,3547423),(803,3350821),(804,3252519),(808,3449129),(809,3481897),(810,3547433),(811,14794766178158820032578),(812,14942340130748496445506),(813,14610298719827390726178),(814,14905446625006743552034),(815,15089914065743839068194),(816,126035018123768025208995866),(817,277330608654923736974124138512),(818,1720568579890094159),(820,2531609),(823,197366498344998),(824,2548009),(826,3449143),(829,3547447),(830,1878068121400131634),(831,129202415255684),(837,3547457),(838,210014103388219),(839,68915560935102388437680260),(840,238048629997628),(841,3252549),(842,210013029670971),(843,1117009263874285661),(845,3252551),(846,3318087),(848,1945622115810689074),(849,3318097),(850,14610298737421724516418),(851,186931204554819),(852,80273342496875),(853,756685010740740136),(854,195720251220004),(856,170428664791071),(857,1026900988382969956),(858,1468220762757849127),(860,16710942787),(861,2547999),(862,3514709),(864,1153058406153461827),(866,3449175),(868,3514711),(870,954843394345042004),(871,864771401797632064),(873,12950091770787864870978),(874,138548264091780),(877,53332622876734),(878,1288081174836797454),(879,3514721),(880,1080944183911415920),(882,963850593599782998),(884,23018749990),(885,141303956119619),(887,1616818657256849416),(889,3449191),(890,3481959),(894,1035908187637710950),(895,421967749342159459622477478531063248732164),(896,66526963810396),(897,237502699651134),(899,1008886589873487968),(900,14610298741271156064322),(901,3539065),(903,34156213174253781957345348),(904,34156213174254881468710950),(905,3481969),(906,810728206269186100),(909,1860053722890649650),(910,107605761626495690282967060),(911,15385039458423552778281),(912,9335065928322052685958),(913,2150098842092411620113824656441348),(916,3449209),(917,1139534415078768788),(921,419245489656327939787882393942537349005318),(922,1117012568181407864),(923,1878060425020194852),(924,1080994217999245484),(925,107605761626495690752827428),(933,25703202866),(937,936862535100989575),(938,77380587633869427754893516),(949,711649014467035166),(954,5132029053672526878334304329621639),(971,25390246427773483916345350),(972,77380587588826834210037908),(974,20804182047),(975,77378373754336014173986961),(977,5132058759699407531524040141357188),(987,66524480446514),(997,66524480446484),(1010,66524816064572),(1022,66524815990832),(1034,3088737),(1036,544997681681383441),(1038,51682885673022),(1040,193528878342238),(1042,990909030103941189),(1044,20805214270),(1045,846777897163571333),(1047,8412562077158187901096),(1049,1116972980930379896),(1051,42540427894171886084087061399695802528),(1096,175926223011871),(1097,12618036870511105556559),(1098,2892057),(1099,188022797295701),(1100,210013029818430),(1101,3416421),(1102,1387155418501259314),(1103,169330495422517),(1104,3383639),(1105,3383607),(1106,959375034069352613),(1107,4161183764),(1108,5704761397),(1109,20871020552),(1110,421967749281312230811522458248172875595780),(1111,1720442135448969278),(1112,102265185853589),(1113,2810137),(1114,154487692648530),(1115,20804755518),(1116,23690199102),(1117,23019110462),(1118,188022797295667),(1119,9445872506202152935572),(1120,20804255797),(1121,3383679),(1122,18791178248),(1123,117112082432133),(1124,117112082702469),(1125,93096733982840345185394738),(1126,169329153187890),(1127,194071185047614),(1128,1157564209166024768),(1129,141303955062848),(1130,1153060609405583580),(1131,1134995623226376222),(1132,1612349146651205702),(1133,3137657),(1134,66526963810389),(1135,423388948346871828),(1136,9150310206077084893214),(1137,186923486978130),(1138,103366442524835),(1139,436900846740570182),(1140,515044718053547161498277707908),(1141,1153045214564835488),(1142,1544791303614152742),(1143,2548021),(1144,3416405),(1145,196820165517379),(1146,2398355985748044693524),(1147,1391648023146627120),(1148,1932097572764876880),(1149,127008023134358),(1150,12080816263),(1151,210014103650387),(1152,120960574963917),(1153,66524010545172),(1154,77380587539285588705976468),(1155,544983389372448788),(1156,122060220317831),(1157,210014908956737),(1158,66524816064560),(1159,495447640419844144),(1160,549499632041312304),(1161,2629943),(1162,1112492474403037332),(1163,70729281728435107755532450),(1164,8120705072),(1165,77380144655277889508679840),(1166,70730462477702705462812807),(1167,169330495365156),(1168,7464798320405253933127126395519024),(1169,210014103650355),(1170,4501514520123564343376),(1171,210014103388211),(1172,9445872508951536042172),(1173,1153060608666992819),(1174,66526963810384),(1175,2150158270771006118241827568320546),(1176,140754200223928),(1177,959370087072440467),(1178,968383332164452484),(1179,9445872513898734166197),(1180,1747442840008957956),(1181,2150145892881844370974053398265860),(1182,633901773306272447823716139170),(1183,76473819410098725051506850),(1184,193520556761168),(1185,1720437186975481918),(1186,27716730945),(1187,3416373),(1188,9445872508950931939516),(1189,1535760461839351828),(1190,30528992889958886600376340),(1191,1108003719927292039),(1192,1860048775423967294),(1193,1153060607593250925),(1194,170427658084359),(1195,544986138285875220),(1196,3383655),(1197,210013231210558),(1198,210013029646387),(1199,9335052421375286984858),(1200,9445872500154973159629),(1201,15384967400829514850324),(1202,1720563080452825150),(1203,227055460081726),(1204,170428664791078),(1205,35737483739174),(1206,154485746286652),(1207,1540284404713799750),(1208,139102651064525),(1209,1387154318989631508),(1210,210562785665109),(1211,16711024707),(1212,175926222913567),(1213,3137847),(1214,549490835746865190),(1215,188022998622275),(1216,4501514520122959978537),(1217,169328817643556),(1218,262473514794756239832709087236),(1219,1441214007528095785),(1220,170430946590758),(1221,170428463489062),(1222,13134536697924198768681),(1223,549492487162134590),(1224,193520556802135),(1225,10920927384338698674214),(1226,170428664815654),(1227,1153045213557817503),(1228,1531277205324841013),(1229,13134568224770857803817),(1230,175929444278313),(1231,1585329197751713809),(1232,14647012050793696116740),(1233,169337474949173),(1234,1531274456545517588),(1235,18790817809),(1236,117658348167263),(1237,1724945734069534770),(1238,238048428572710),(1239,4169459609949858037808),(1240,122060220391559),(1241,2433032),(1242,89464680070542517336350758),(1243,3800484180132679155720),(1244,1387155418031472676),(1245,6308765744),(1246,227055459901478),(1247,26391030841352),(1248,2891784),(1249,4161060872),(1250,633901773785977887723682726069),(1251,1139547611433017528),(1252,20804059167),(1253,1531277205324840980),(1254,2293845),(1255,436900846270316552),(1256,8255381566),(1257,47834460635156),(1258,67078330015797),(1259,391858252256002086),(1260,46734747664404),(1261,50583239802900),(1262,5704785973),(1263,4362469384),(1264,35738154827796),(1265,35738289045524),(1266,2293909),(1267,170428664692767),(1268,1540401502702059558),(1269,3375124),(1270,3407892),(1271,20804182054),(1272,1612350795918647337),(1273,2293897),(1274,12987016795678822875185),(1275,35738154827784),(1276,963862685744357416),(1277,2531348),(1278,66528037314601),(1279,1108007568553975958),(1280,1153060607593439420),(1281,1008885487810977801),(1282,1400652473018236948),(1283,21542453286),(1284,35738289045542),(1285,2547732),(1286,8302025743298779676831),(1287,5839167558),(1288,1950085029682266148),(1289,118211795779732),(1290,3137895),(1291,1720442133703827487),(1292,1603340847750209572),(1293,633901773084911518939671339176),(1294,74357129206533206764601396),(1295,1860047126156468294),(1296,5192876272810894574414864539975825),(1297,116558367203460),(1298,9445872477612233072813),(1299,23018504200),(1300,1720442135448969310),(1301,2150128559605231334346751276736539),(1302,4501501001627027021886),(1303,1121520016703365304),(1304,9076811512392852299974),(1305,1108009218089869510),(1306,1108003719121911955),(1307,74959341208183481526050880),(1308,106115557138606),(1309,3088743),(1310,4058747614811979825190),(1311,118211392823431),(1312,1616852745674276902),(1313,1607847196761096240),(1314,1126035161941164083),(1315,1657386792527913008),(1316,1612356293946564678),(1317,1153045214430601376),(1318,1153060607928934560),(1319,16712032368),(1320,5192893616363044919269152202686623),(1321,9445746393866908729503),(1322,9445818456958974943392),(1323,633896029395852146902847185041),(1324,1130506872912519316),(1325,2809977),(1326,66526762426450),(1327,66526762426453),(1328,1080990368634101844),(1329,8781690634858913120422),(1330,9445800442560800989344),(1331,130303671771268),(1332,127008492937429),(1333,1013430327111630998),(1334,1612349146651205670),(1335,3375225),(1336,10402586691),(1337,1080943079768596521),(1338,1612345298226036774),(1339,202317723689008),(1340,71939277558301698171330705),(1341,29058834440),(1342,1135039057156775977),(1343,8855391997672062066729),(1344,8855464055267173736489),(1345,197369719930942),(1346,9335106449725394895010),(1347,1080969466973855761),(1348,8855301925678172479529),(1349,1130533264211607716),(1350,77380587570812985120686244),(1351,125355601207437),(1352,162730942472227),(1353,414379000178401300),(1354,8633945523490613641361),(1355,959366236432547907),(1356,981897982156210240),(1357,980563968031295383031058628674),(1358,1585329197751640141),(1359,210013029539887),(1360,9076870067985174945958),(1361,123314603042287727034376258),(1362,210027525423135),(1363,10920657160112907026437),(1364,13577312605488041033805),(1365,1130538760830238870),(1367,1720442134173540383),(1368,50583239688212),(1369,1837515932202229766),(1370,18790547461),(1371,15436906723),(1372,18790817799),(1373,1612349146651205673),(1374,3023129),(1375,7932901679850289528979),(1376,1116972981668618360),(1377,9150454357554480742416),(1378,70730204196258027511496836),(1379,23623114843),(1380,14228070467),(1382,8855419053362740494448),(1383,3547156),(1384,9335178533710866424028),(1387,1139534415078654100),(1388,495449289687171103),(1389,9445872513900143747292),(1390,210562987049052),(1391,53332421550142),(1392,20804255763),(1393,544961945942654984),(1394,959382182505652371),(1395,1139540462862303419),(1396,1080994217999442092),(1397,633901773896658352168154661036),(1398,1589821251701587988),(1399,20804427838),(1400,1153060607593251003),(1401,123323420617485105863729218),(1402,633901773896658357115890008261),(1403,9298118379386046660742),(1404,139102516822221),(1405,2941049),(1407,196819494133801),(1408,1612345298226036777),(1409,210014103674911),(1410,990909030104211589),(1411,9150589481488032718968),(1412,436900847076171858),(1413,1612350795918647366),(1414,108208011408953200419414117),(1415,193520556802079),(1416,1603372184301772868),(1417,2539555),(1418,188024743510103),(1421,33853944744784538091667500),(1422,1603411766250586180),(1423,1139547611432755384),(1424,553996086789505111),(1425,1108003720128938134),(1426,544757999374678868484915789972),(1427,210027525054511),(1428,1220729),(1429,7859128219301800099880),(1430,277331514832676015145776152610),(1431,20804149295),(1432,1639371844329504817),(1433,1720442135448895567),(1434,1612345298225864751),(1435,153937332477957),(1436,544994935452770340),(1438,3088665),(1439,991240),(1440,1459212464192790532),(1441,120960709206212),(1442,1603340847884836932),(1443,2150158270771006118228631750754308),(1444,141294760910912),(1445,120960709206164),(1446,77380587498732848476881044),(1447,77380587498735597255950484),(1448,25636462686),(1449,1265537886321950728),(1450,4746561749540568281227065086435473),(1451,216195324518236168),(1452,125908847075538),(1453,1657439569421647920),(1454,9445872506202488479932),(1455,10551960999658288291871),(1456,197370525368382),(1457,1603340847884836900),(1458,436900847076204631),(1459,1153054010859307168),(1460,20804255779),(1461,963836846214266947),(1462,8120885315),(1463,2924665),(1464,116560313131075),(1465,141302345244739),(1466,3088695),(1467,2547833),(1469,169328817643540),(1470,20804280370),(1471,32988906012692),(1472,4026966066),(1473,532533),(1475,6510256196),(1476,9187491980684071280800),(1477,120960574963845),(1478,1400676115538296870),(1479,2293813),(1482,188572754436161),(1483,1531340428048629827),(1484,22951944259),(1485,193520556761173),(1486,117112149319747),(1488,1153054010859307228),(1489,991285),(1490,68009825701988661333991491),(1491,9445746397715132317841),(1492,21475369013),(1493,8120705077),(1494,8120705084),(1495,544994935318528068),(1496,12684566593),(1497,76473450434699146388512833),(1498,125352446623811),(1500,1013430876867518624),(1501,123709890928707),(1502,1603336997177827369),(1504,2924853),(1505,125908377288852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693040,get4 s2693040 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693040 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24422bc4570ee9 0x246007882708b6 0x115e007845b08ad 0x14ec009854b1769) (w 0xa5c21f85d906b2 0x117c085810f01c6 0x209c22b800f08b6 0x1be433d86b086b3)) (q (w 0x155c1b984fd0b16 0x2ecc2d6882d1046 0x41c3b982c700aa 0x3c22d831d0632) (w 0x2443fd835908ba 0x2ecc5d2882c820f 0x2443fd835908ba 0x3c083810901c6))) (q (q (w 0x16542ce80548123 0x29c40488816820f 0x3dc41881111036 0x1aec13a40318062) (w 0x29942ed4091825a 0x44625589b081ef 0x10a2018c0311069 0x2bec57f4359866e)) (q (w 0x115e41187c906e7 0x208c1b985230f91 0x16459f43738a1a 0x117e534882288b7) (w 0x115a041c5450105 0x154a22bc5090a3a 0x247421044dd83da 0xc6454b8b6b0806)))) (q (q (q (w 0x20d22a9c31b104e 0x257a35dcb9d0e56 0x2c2c4114773894a 0x1dcc00984a914d2) (w 0x205c41a872512b2 0x107c20e8b6d0b66 0x1aec54b85530662 0x207c01888270632)) (q (w 0x2b241b9882d08ae 0x10762fa89368063 0x2dc22a9c94b082d 0x232c41a46bb8062) (w 0x1cc430f85c1048e 0x232e46687fa8eeb 0x1dd62da877513a9 0x91c3ba8b731195))) (q (q (w 0x1f8c2da87310c3e 0xc635d8bbb0062 0x1ae235dc59d0ba5 0xc4418895915fe) (w 0x208c585881e8eeb 0x1dd43e485110a36 0x256401888310632 0x23361238b7c8eeb)) (q (w 0x1f2448ec18704ed 0x1f2428287fa9297 0x14163f1828104fe 0x1dd433382831195) (w 0x252c12380311062 0x13f437c867b048e 0x141418e83190aae 0x20c436080311062))))) (q (q (q (q (w 0xc441886b90062 0x1bac018883112ee 0xa62018c0311062 0xa6637a85250a1e) (w 0xc440d8b990005 0x1bc444d8bbd0fc6 0x1f24411881f15fe 0x1b1c292850f0a32)) (q (w 0x8942bf42998532 0x1ae612387b68a0b 0xdce14c83731061 0x115e14c84571061) (w 0x1b0614c8b291061 0x20c45b68b4b102d 0x23c45cb86c10532 0xc440d85b50e4e))) (q (q (w 0x1b0614c8831062e 0x12fc585848708bd 0x1b7c36084630d4e 0x1c9439788f112b2) (w 0x2db42da88170e4e 0xdcc4168457103e 0x20c4018881b0632 0xeec1b240318532)) (q (w 0xdce19b8b428533 0x24a222bc4090881 0x1144259445f8be2 0x1b0623e84208d4f) (w 0xd92081c103053d 0x33c07746eb80d6 0x208e45e82768eeb 0x4c00680170d99)))) (q (q (q (w 0xd6c0ce48cb9086 0x6762d6843f0882 0xd6e0b9825104cd 0xcfa48bc22d122d) (w 0x4aa494c039083e 0xb5c497412b8b5a 0xf7453c494b85a2 0x11dc204877292ef)) (q (w 0xf641f280128ee7 0x22040068acc93ab 0xdc01681b294cb 0x1c8e391825e94e3) (w 0x2a42480c47b1201 0x1ee411289690ce2 0x29e60a7814d0a3e 0x226254bc5770981))) (q (q (w 0x296e52d843111b6 0x225c45086d71735 0x3ba564c48f155b 0x147c3dc496d92da) (w 0x2b3606483709597 0x155c2d98a3b09fd 0x16d459e80f49477 0x23fe47f843095a7)) (q (w 0x25a256ac06101e9 0x53c0a68afd96ee 0x2c5e37a84fe95ff 0x53427f85571595) (w 0x16941354acb82a2 0x16dc5ba82769633 0x2cf60a7814d1677 0x2dae23f85510ba9)))))) (q (q (q (q (q (w 0x17d43de8afd0f25 0x2bf60a7814d0bda 0x1ecc2b68a790f25 0x15b659e87bd15fa) (w 0x1ef42b685250f15 0x1ba4218456d967a 0x143c56587ae8dd3 0x53413b86770dea)) (q (w 0x1e7c3a44a79829e 0x68c54880610422 0x5342dc87310caa 0xae413e878b0296) (w 0x1ef415f82c90f26 0x2ddc5b4474994f2 0x29e43de87490f3f 0xb644e8897c8e93))) (q (q (w 0x5343a487690926 0x1ef42b687a7029e 0x100c5e1456d94f2 0x1da657f87928e93) (w 0x245c18582bf0f3d 0x15b43d9814906b6 0x1e7e15c8a790f7a 0x14ec185893f0ba9)) (q (w 0x226c5b484e5057e 0x16d439887270cf6 0x1ecc0a4879f0f56 0x1ef42b681510296) (w 0xc2a0a4c2b914f2 0x2da454882bf0422 0x16d4398867b0caa 0x15b415c81490f16)))) (q (q (q (w 0x1ef43b48a790f7a 0x2cf43de414994f2 0x1ee451d87bc8adb 0x5440a685f30bde) (w 0x1ef42f587b88ed3 0x1c9427f85b90aae 0x25a433b88a30dea 0x1e4c0a8814f029a)) (q (w 0x143c2b6414d8ed2 0x5260a4814d0f5e 0x1f020a6ca8309fd 0x25ec2f141498292) (w 0x15b639b864e82a3 0xd6a1b3c40706cd 0x9821adc27d0562 0x251c0a58737818e))) (q (q (w 0x5260a781490f1e 0x254a0a5c337084d 0x7b42a8414f8542 0x52433947698746) (w 0x187c37c41499626 0x1e3e1dd84d48f17 0x25ba3c9c3ed09a9 0x1e7e33283a90b12)) (q (w 0x3da3d3c3c70985 0x285451440f788fe 0xc7618e84da8f57 0x24a226dc3a309b9) (w 0x100c27444dd8736 0xd9e00a836689d3 0x2c922a1c52b0a85 0x2406f41e383c6))))) (q (q (q (q (w 0x1bc3b240dd81ba 0x1a441940df8fba 0x2a451a47af8fba 0x1ee60b189028f67) (w 0x182a3dec4d91319 0x1ef2305c149018a 0x19ec13b47c196de 0x682481c187048e)) (q (w 0x61c59a81ff075e 0x188432643af9576 0x2cc2494c187048e 0x139c27283930ae6) (w 0x24a40d089030dda 0x13640c386090df6 0x14b40b18247075e 0x1a821d7c1491576))) (q (q (w 0x2c6a200c5c70802 0xfe449c49298726 0x171c20086a10c0a 0x15cc0e983af1252) (w 0x1bb427384e50726 0x2aec2f480311206 0x14040d180450342 0x10060a484d9030e)) (q (w 0x98218ec31d0e35 0x52419745c782d2 0x123c23688de865f 0x24a61ce85da8d43) (w 0x24fe45188a11045 0x139a4c6c3ef09a9 0x134251ac2611782 0x22cc44b4a3b87da)))) (q (q (q (w 0xa3413948b381de 0x262427f428d8516 0x7d60fa81f31313 0x176a092c86d0249) (w 0x131253cc549057a 0x9da40ac5b1102a 0x24fc3924a83849e 0xb644b24a918b66)) (q (w 0x22844618acb893e 0x6257ec5b10e4a 0x1d84009800d002e 0x1e3e3c784ce95ff) (w 0x7c60f881fb0afd 0x1c720fdc5891665 0x1c9c30f8b139136 0x2c9606785b70e62))) (q (q (w 0x15e42bf81d30a85 0x12c026843e9663 0xe4c29f892e809b 0x2cce0a484e709ca) (w 0x2cd62d683511465 0x1782375c3390dd5 0x23fa59ec5c3092a 0x27442f14b69893e)) (q (w 0x1a7e34f834896df 0x325b8c2491139 0x12fa5b9c3e907c2 0x1f25bcc4c3071a) (w 0x524515407d8292 0x1d60a480749457 0x1812399c1490e65 0x52400246058292))))))) (q (q (q (q (q (q (w 0x24ee0a4893a800b 0x2682308c1490c21 0x52430749a18292 0x19760a4865c8c1f) (w 0x197a040c1490101 0x52432d465f8292 0x18260a486088cb7 0x24ba0dbc149036d)) (q (w 0x5240ee492f8292 0x8ae0a4822a83bb 0x2d1a1b7c14906dd 0x5243cb4b478292) (w 0x2cb60a48b2c8f2f 0x252a37fc1490dfd 0x524391494b8292 0x124c4ae88f48293))) (q (q (w 0x192c0c74723859a 0x195c3684b858c1e 0x1a0431f81148caf 0x124c17486890dbe) (w 0x197208ac723059a 0x1a443a2463f8c1e 0x45616681150d23 0x1ef427283930a81)) (q (w 0x5322a0c16309b2 0x188a368c4d90aae 0x179a031c0630c0a 0x32445946238936) (w 0x3400987068e47 0xdd23dec861002e 0x163c27f4b918c22 0x1c9433d895904ee)))) (q (q (q (w 0x5444c54b938e62 0x5460c5856305ae 0x9821cdc39b1251 0x1174087492982c6) (w 0x78418740b7816e 0xeac2bc445d83d6 0x1c94461855d0bc2 0x1a925cbc72d0e26)) (q (w 0x22425ccc48d0912 0xb1e16382751226 0xd9244ec2ab1139 0x2e7619c8429005a) (w 0x2e7e29985390ba9 0x169421281ad09e5 0x13ce0df826f04d2 0x2e96352869b0691))) (q (q (w 0x28462d98a110e61 0x20525d9c1871315 0x61c13c4bb587a6 0xbbc17b8b9e976f) (w 0x2e7c44442ef9112 0x2ef623688149777 0x140430885591565 0x105c2c683fb09fe)) (q (w 0x23c4413890700b6 0x16cc39289590e4e 0x34c13787f28a03 0xcdc42185010176) (w 0x140619388810fb2 0x13d428085191109 0x6840d2815b003e 0x61c3ec85370a66))))) (q (q (q (q (w 0x1f6443685170422 0x2222280c3050602 0x16e444289078bde 0x140628086530e5a) (w 0x12dc44484830ba5 0x14cc1c2837d0a72 0x2ace06987ca8907 0x222415082b90fe6)) (q (w 0x120c4308143061a 0x2eea241c8851086 0xbbc24182fb85f6 0x145c0e281bf0486) (w 0x13d2241c50110da 0x2eee29b8533066e 0x162c1e689a11535 0x9742bf81890186))) (q (q (w 0x230c38981a104c6 0x1c9439686550c3e 0x6c3de85b30e62 0xa843f9817908fa) (w 0x6fc5cf82b90ba6 0xe141c0837d0a72 0x1f6441385330a52 0x2eec444855702b6)) (q (w 0x220410888850906 0x6e280886d0a2e 0x6a241c8f90e2d 0x2a4200dc86d0a32) (w 0x61c0d24501830e 0x1d8411f85268e2f 0x137c3ec84f700c2 0x1c5a47cc5af0036)))) (q (q (q (w 0x1f6410888f90b76 0xbee18282fa8b77 0x97416881d9075d 0x228c4a382471766) (w 0x226c272864d12b2 0xebe26c81630c9e 0xe141b589071261 0x221417d837d0702)) (q (w 0x28e45cf42fb8b76 0x29b22ddc1c51112 0x256449f82790bbe 0x1840d2864d1146) (w 0x241c2dd464d830e 0x23e62ef82788e2f 0x25640c386250a01 0x16dc39887250cf6))) (q (q (w 0x1c5c44282fb0fb2 0xebc0d042fb8036 0x1fcc312c163030e 0x6c10882fb0e2f) (w 0x248c12f401b8fb2 0x1cc4392861f1186 0x28e43f980c70b66 0x71429c85d50542)) (q (w 0x2ed217dc8890a66 0x17d42ec87bd08c6 0x14cc29c82fb0602 0xe141c0823b15fe) (w 0x2204444855706fa 0x186a17dc01b047a 0x8442fa87bd07a6 0xe141c0823b15fe)))))) (q (q (q (q (q (w 0x8f4440855706fa 0x1244d0461b8036 0x13fc27e86a5120f 0x1dc039844d0796) (w 0x48c2bf858f0496 0x2564389825f024e 0x1c94396861f0c7a 0x1fcc06385b30e62)) (q (w 0x174c1508a3908c6 0x14a40e285390baa 0x186c44488270a66 0x8ec57f821105f6) (w 0x155c1be83850702 0x6c11e88811112 0x1cc292888480e7 0x58c4c1401b8036))) (q (q (w 0x6c287887680e7 0x177c5ad84d28247 0x121c3c182750282 0x10cc21a8acb0b22) (w 0x19ec45088c30e26 0x16d439887250e5a 0xf2e247893e85f7 0x90a226c0610349)) (q (w 0x1fca121c5130a1a 0x121c4c98a910006 0x4f4284813b024a 0x14c02880610ec2) (w 0x1f640c88783034a 0x8440bf81a91392 0xe141c0837d038a 0x221400d887705de)))) (q (q (q (w 0x184434f40518246 0x64623e88888277 0x143442982fb1101 0x2214108834106a2) (w 0x6a600d88770246 0x141c3c1817f1391 0x14dc29a85ad0956 0x297c0c8884285df)) (q (w 0x135424382ef10a6 0x90c0a183ef09a6 0x1cc433d81c5037e 0x221400d88770b6e) (w 0x2a820c8c1a90246 0x21dc29b85350b5a 0x40400241a98036 0xd243ec81250d32))) (q (q (w 0x1241d985130a12 0x10d449f88ff07fe 0x6a4429848f14ba 0x230c0c887bd00a2) (w 0x1c9433d86551142 0x209c10885b70e62 0x48c442801b10ee 0x1461be8381070a)) (q (w 0x6c0c8c51310ed 0x118c4ab80028353 0x14e42fa85d90f7a 0x14cc1c2838106fa) (w 0x5fc13b42439112 0x35c33f83550a0e 0x91405682431086 0x9bc05d82670b32))))) (q (q (q (q (w 0x14d40ad81630fe6 0x16e4398867b0a6e 0xe041be8385024a 0x99c2cc850685df) (w 0x35c33f817b06aa 0x14dc29a81bf01aa 0x1ee20bdc50909e6 0x5ec3f982fb818e)) (q (w 0xe1428481250fb2 0x90a0bdc38106fa 0x210c48f87f30192 0xbbc508817f02f6) (w 0xc1418082110a12 0x21dc2dc87310c3e 0x1f6409188850036 0x210a00dc1a900a2))) (q (q (w 0x84448c4051882a 0x24ec20941239016 0x209c29484910972 0xe4055832082f7) (w 0x6a624789ba8073 0x90e2478b950869 0x174a177c2a10c31 0x2212180c5330a72)) (q (w 0x2bbc21943819232 0x2284398867b070b 0x6c09144f38e4a 0x186e20186c08247) (w 0x139233fc4631321 0x197a34fc1d503b2 0x293a3dcc2a30552 0x7140df82410ade)))) (q (q (q (w 0x221200dc5250036 0x99a00dc01b0246 0x2ddc13c41238b32 0x1cc433d82788483) (w 0x16e4491c1870592 0x95e12b88c092af 0x2e5445e874b0bcd 0x25f24c9c48f0592)) (q (w 0x2e5412188bd09f6 0x90e1648993091e 0x199c4ac89f1149d 0x14943ec816304ba) (w 0xa842878877048e 0x17bc5cf82b90fe6 0x25f6444851910da 0x202a4ddc5250fb1))) (q (q (w 0x293c2ab897d1326 0x2846429850f10ee 0x10ac43680030e2d 0x202c4dd82251422) (w 0x21dc28c8a4f12fa 0x14f449747178a1e 0x25644f84a118a7e 0xa84176868114bf)) (q (w 0x293c11285ed173e 0x1c5c430897d1016 0x143c43b88891376 0x1d2a38bc51910da) (w 0x58c12e497d917a 0x221415087b69377 0x269c3b047b78e2e 0x161429183f10fb2)))))))) (q (q (q (q (q (q (q (w 0x18dc00d85330a6a 0x221429ac5b10e62 0x5e2527c8810e2e 0xa8412f4a9b806e) (w 0x2bbe24784349543 0x5ae273816b09c5 0x158624885610bc1 0x222257fc48f0a01)) (q (w 0x22044058a4f0be6 0x57c10c81a6949f 0x58c067826296b7 0x59419584e6976b) (w 0x6241a28a749777 0x2efe24d837494eb 0x130c07980610369 0x209c294848f1322))) (q (q (w 0x13641d687310c6e 0x1c944ac851710da 0x21dc2dc872f0dbe 0x1c5c44288810a1a) (w 0x1cc431b8774836b 0xc5d487f29783 0x1a2c3ec8517036a 0x218452785b90e62)) (q (w 0x221444088890be2 0x29ec39841b58e2e 0x6d429a4a4f8b72 0x6d638b88851102) (w 0x6d229ac0bd06e1 0x10ba0dac8810a46 0xe02440c3a903f6 0x6d43ec82250e2e)))) (q (q (q (w 0x118c23e80508703 0x1edc2c880c70ba6 0x17d42dd87f3173e 0xf52028c5330a72) (w 0x15742bf4a7b80c2 0x1444444b9f8756 0x1c9c47883811016 0x1c5c44288610b72)) (q (w 0xe0632f8aa280a3 0x104c20a80cd1309 0x15c42f085890b86 0x14a425d83cd0792) (w 0x22125d4c1b5104e 0x1fca5e2c71711ba 0x2f142478003176a 0x16e4398861f09be))) (q (q (w 0x22125dac717110a 0x6825dec717177a 0x75c0bd81a70086 0x2ef41e68543130a) (w 0x2cdc5da860d0922 0x18dc413852908ca 0x1c9c47887310caa 0x6d42dc872f0dbe)) (q (w 0x1fca0bdc717110a 0x2f1424780031782 0x1c5c44285b909be 0x150c1e68920966f) (w 0x118c5d4848b0922 0xa840ec8b370bb2 0x209c299853902f6 0x1c94461872711e2))))) (q (q (q (q (w 0x1cb4389872f0dbe 0x221444481b50b72 0xa2c5b8417b8e2e 0x24bc001868d0fe6) (w 0x14a42458491091e 0x24b4028428b904e 0xa2a490c717110a 0x1cc430f84df0a7a)) (q (w 0x6d42dc87251186 0x2682145c717110a 0x2052496c65b030a 0x12441458b31072a) (w 0x15cc2bb89210916 0x209c0bd8215043a 0x1442dc872d0e26 0x1c5c44281b50fb2))) (q (q (w 0x162c3db87f282f7 0x17642f086031472 0x130c23185710602 0x14cc0e28539097e) (w 0x1c5c25b81b50ade 0x1f0443b428b9112 0x1fcc349832d14d2 0x40429e80030e12)) (q (w 0x1954413852909be 0x22140da85b90e62 0x214c24388430e2e 0x118c1b94921891e) (w 0x16e439786df098a 0x49a59bc717110a 0x2f0c0ed81d90176 0x2cdc1e684b90a86)))) (q (q (q (w 0x18f4413892110da 0x100c248848b0e62 0x1b7c145848f10a6 0x16e439288c30e5e) (w 0x210c0da8717110a 0x1fcc14787b683b7 0x17644978a390d1a 0x202c2628463072a)) (q (w 0x85410e85730aee 0x122c24881db044a 0x71429c817b0516 0x230c41385330a52) (w 0x16e439786df0e4a 0x22140da87d900a2 0x1fca0bdc8890e2e 0x21b40edc003164a))) (q (q (w 0x21dc5e2848f0a12 0x16e43968713148e 0xa2e38b8885036a 0x17842e185c5125d) (w 0x14a41e683c90aea 0x1c9446184c3104e 0x22142dc872f0dbe 0xa2c10e82150e2e)) (q (w 0x137c0ed428f836a 0x21da0edc717110a 0x1c4c2bc85570a12 0x22140da85b90e5a) (w 0xb4434645738e2e 0xf342ba892f0aef 0x76c43685730c7b 0xa3c2458491091e)))))) (q (q (q (q (q (w 0x14a41458215043a 0x16e439288c3104e 0x76e38b8885036a 0x98c4c0815d0cbd) (w 0x31c2c582491546 0x28e43f987b7158e 0xc042ec86030542 0x14e425f84c308c6)) (q (w 0x209c2998529038a 0x1cc430f84b70ade 0x6d42dc872f0dbe 0xa2e4448717110a) (w 0xa3e5238a6910ed 0x1fcc2d68a450f6d 0x118c00188770bb2 0x15e426285730aae))) (q (q (w 0x1b7c29b85330a72 0x16e439687130e5e 0x214c38b8885036a 0xa3c10a821d0c7a) (w 0x124424788530806 0x210c14584870916 0x14a4444817b03b6 0x1c4c39288c3104e)) (q (w 0x1f6402885b90e5a 0x14638b8885036a 0xc3a0bdc47d0601 0x227c3c182a10282) (w 0x1cc430f81db85b2 0x5ec3f988430b6a 0xb2440585f50b76 0x1c5c442801b057e)))) (q (q (q (w 0x2434442428b9112 0xa842ed428f8e2e 0x257420a825f08c6 0x187c47888c31132) (w 0x16d439887270e4a 0x5ec3f98843019e 0xa3c40585f50b76 0x1c5c44285330516)) (q (w 0x1792145c88910c2 0x16d439288c313a2 0xc0638b8885051f 0xafc0ed45378592) (w 0x17d40bd88430036 0xe440e7892e83b7 0x170c2e2825f0aba 0x25742f38417082a))) (q (q (w 0x2a7c0ed88990bca 0x1c9430f88f11186 0x33c2da87310e4e 0x16ec0bd87f31086) (w 0xa2c29b880b0bea 0x1c5c44288270a52 0x76e4448861036a 0x1440da8a290321)) (q (w 0x228446184310b12 0x1c5c44285b50e4a 0x15fc0e985788323 0x14de5e281da8517) (w 0x4f40508b8b00f5 0x118c1e3876100de 0x100c25f84c3133e 0xb6429b87831086))))) (q (q (q (q (w 0x214c36f82c91016 0x6fc2dc81910e5e 0x6d4028801b06fa 0xc0438b888503b6) (w 0x1c5c56688848323 0xa845d6880a83b7 0x11f40bd85d90bea 0x14cc29c81db1086)) (q (w 0x21844448717110a 0x14e430185d482f7 0xb8c25b856f0a66 0xc0616482e90542) (w 0x9d229bc48f0321 0x124441385291296 0x10c4f445298322 0x14dc0bd4573808a))) (q (q (w 0x1c5c18081b48a6f 0x232409e88e88603 0xf1c1e9876100de 0x124c2318783098a) (w 0xc044058a390bb2 0x6fc29b88530806 0x14cc1be81c50a72 0x1a2c0c880510036)) (q (w 0x16e439786df0e62 0x210c0da8717110a 0x6e0bd888903b6 0x1f2c1e682af0a51) (w 0x118c063848b098a 0x1fcc12387b70bb2 0x1cbc33d86df0036 0x14e40bd85b90e62)))) (q (q (q (w 0x6d438b88850a66 0x134200dc8890322 0xb0c32e405187de 0x574399417b8596) (w 0x161c27f419184c6 0x6fe2ab8a29036b 0xd920e2caf30985 0x57c32e41db878e)) (q (w 0x16c07843018cb2 0x11402481a486fb 0xab40bd45298692 0x89448645338c32) (w 0x18441a284328a6f 0xca41b684128a73 0x104e299890c86db 0x68a299c061034d))) (q (q (w 0x16ee02d84330092 0x18f615c85f51435 0xc3a197c317065d 0xb242f147178422) (w 0xec401089848e67 0x225c225843301e2 0xfdc20a84170722 0x2dbc27d82788ec3)) (q (w 0xec409d82c90f07 0x104e0ee84128f6f 0x1f66154816704c5 0xc4a3f9c24d0cb9) (w 0x29da405c2b90bea 0x14ec5884827844a 0x2a9a421c5db169a 0x14bc38d4853803a))))))) (q (q (q (q (q (q (w 0xecc2bc48618a62 0x1714557486d8752 0x2216168841090ef 0x58c123815d1159) (w 0x9cc148871a9113 0x17c42f98802915b 0xdd41c9858091d3 0x96c38d49219546)) (q (w 0x574157826284b7 0x61c2ee831c9303 0x140a18ec27704ea 0x17c43fa4503830e) (w 0x177438d49858fd6 0xba24f4c24f15c2 0x6c0e44a45823e 0x22600d80888393))) (q (q (w 0x294216fc01b05bd 0x6c52b4a518036 0x3a600d80e894af 0xad2542c01b1509) (w 0x6c51042b58036 0x3600d800c9443 0x24f241bc01b106d 0x6c54a493d8036)) (q (w 0x4e00d8012952b 0x80a00bc01b002d 0x6c11c42038036 0x2a9e00d8ac48473) (w 0x245a557c01b16a9 0x6c4ea49178036 0x6e00d8b7293ab 0x1c6a456c24d1159)))) (q (q (q (w 0x3438a427184e2 0x20de47288368e37 0x34562c0170da9 0x2bce1f283d913aa) (w 0x3400b80130df9 0x5c009871a9623 0x2c96389857a8e37 0x2cde00680170d55)) (q (w 0x24f41ad85cb16d5 0x246c1168a25122e 0x10ca405c2b91016 0x4c562491b808a) (w 0xaa432e4a25801a 0x33c3f542a98546 0x2d3626c84e6958b 0x105a0b6c22102d9))) (q (q (w 0x1640ed4b558722 0x2cde0098b3683b7 0x202a5b5c32b1721 0x296449b480b8bea) (w 0x23944054a598572 0x192c34e834896e3 0x334308464b831e 0x157c2f14b738182)) (q (w 0x23c426c836c9753 0x12b438d436d9136 0xc1c1734bb5894e 0xc1e1e989ae85cf) (w 0x26be1f2833506c9 0x2bb65cd846d15d9 0x1b2437a8743037d 0x2ef644b8b9b8d8e))))) (q (q (q (q (w 0x10ca4ecc3f713b1 0x12b439a48ed91da 0x2b8448382789783 0x18b435288a30592) (w 0x276407783b10656 0x11a40648a0f0e46 0x1612391c03108e2 0x3244ed49078ace)) (q (w 0x2f1e1fb8723178b 0x2f262478b95112d 0x2f2e15080c912d9 0xb6424f89750bc9) (w 0x2a4a4bac41d0b82 0x2384064897508c6 0x203c3df88651016 0x25d604f87649017))) (q (q (w 0x202e4478ac91015 0x1d82549cacd178e 0x19e447886350d92 0x155c5244bcd8ce6) (w 0x9d412282669493 0x3245e682c91796 0x29c410481c8979f 0x94c2ea80db0a9a)) (q (w 0x9bc133830b0b3e 0xae41ad85f5122e 0xc42068bcf101e 0x223c43881730f7e) (w 0x2b244324209959a 0x8265498acd0412 0x1c621adc2c912d9 0x3244ec47198d16)))) (q (q (q (w 0x2a4e0e6857a94e3 0x171412689ab0d19 0x249e49382749357 0x2b244334bcf9186) (w 0xf241a188e697a3 0x62c27f48e7891a 0x1494104455b8ab6 0x2f4e29287f68413)) (q (w 0x203a104cacd0412 0x2b34438827d0e46 0xfdc5e282090502 0x2f5602482788e47) (w 0x9b45ebc0bb1165 0x9d412282e90542 0x225c365867b0d16 0x222c10b82ea97b3))) (q (q (w 0xab422f86890cbe 0xec41ba8635054a 0x11c4077896d1796 0x21940648449141e) (w 0x2f142318acd111e 0xb240b983f717b2 0xa0440787231792 0x2b34104803104fa)) (q (w 0x4ea104cacd17a6 0x10cc2f1804909f6 0x48a22fc8a11186 0x11fc38d472382e6) (w 0x1145d24bc988ee 0x3c444b84330936 0x2f2e1fb862f0d86 0x5a40a482cb05cd)))))) (q (q (q (q (q (w 0x1afc30f82630fb2 0x105c4b186830e7a 0x2f4e566888e85cf 0x2f2c44b8539177d) (w 0x96c35b453987ee 0x82212dc417129a 0x1af43b0494d93ba 0x199c33688a10c6a)) (q (w 0x3c25dfc89f0ec3 0x9c00f89630c5e 0x251c44e401f9722 0x2f6606986a092c7) (w 0x13525edc3d30989 0xfdc4ed4bdd87ce 0x19a444f4bdf819e 0x2efe0678bbe97c3))) (q (q (w 0x2f4a5f1c167125d 0xd0c5c84be58a4a 0x23404f4b91868a 0x2dae1948b6a97cf) (w 0x203c2fa848f10c9 0x33c4b189ec97d3 0x162c12d82e692c7 0x258c1258b6b0b1e)) (q (w 0x96e10480cf07ee 0x18bc361891b01e1 0xaac0bd896c85cf 0x1f6420b83290cb2) (w 0x96c173894711e2 0x2fa4067883107ee 0x2f9424a849b0412 0x11c400f425b959a)))) (q (q (q (w 0x22745e282630496 0x1d8406788310556 0x2fa4067883107ee 0x2f9424a849b0412) (w 0x278200fcacd04b6 0xaac323826302da 0x105c20a839106ea 0x4173876111e2)) (q (w 0x126c24a825b003e 0xfdc43285f11116 0x2fa40678831032e 0x123c1048acd17ca) (w 0x82406788b28003 0x11fc39a40018002 0xb344a1401f88ee 0x96e116893c82db))) (q (q (w 0x227a173c49f1165 0x251c4a58647855e 0x276c31783910762 0x1dd44ec89d31152) (w 0xf941ec8735088e 0x33c41883f709a2 0x13464328141090e 0x134444ec46313b5)) (q (w 0x1972268c0cf07ee 0xb3c16a89470c8e 0x11c4454862f092e 0x13443c38bdf171e) (w 0x33c00088b31062 0x2b344a6880f0412 0x8241fb80cf15da 0x82616f830c8003))))) (q (q (q (q (w 0x1b2c2eb861f1345 0xfdc46f843108c6 0x27a429c42cf819e 0xca419588a31142) (w 0x227c2a98667128e 0x125412380cf07ee 0x125e4ac840085ab 0x98451a86670656)) (q (w 0x91c0b184d9075e 0x13460b088888657 0x10ba102c2051279 0x195424b442f8d92) (w 0x58c27286ed0dce 0x22b224bc24709b2 0x2bac49e45399146 0x2a5411782370b96))) (q (q (w 0x13843e94237861e 0x3c448f84170336 0x164c31b861f11e2 0x170436586c30d92) (w 0x91c16788970dd2 0x1b1a270c0cf07ee 0x1ba444b858f162e 0xfdc3f7849d030e)) (q (w 0x2f2c19484168aa7 0x247c33689470d7a 0x58c48f459382c6 0x191e3398bcd128e) (w 0x164a336c0cf1182 0x225a2c9c0cf07ee 0xc7431646bd944e 0x5740cd865f01e2)))) (q (q (q (w 0xb4416b8277123e 0x91c3368bcd0ec2 0x138218ec0cf07ee 0x164a3b0c5190bde) (w 0x1d8424a831d0656 0x2cda18ec031019e 0x3dc267859388ee 0x1db41508141132e)) (q (w 0x121c24f84d905aa 0x17bc28c84e10fa6 0xc418e87d50fa2 0x2eec5c844e18a1e) (w 0x19ec44d836d1506 0x125426c86f90de2 0x1fb40c38abb147a 0x14643f7849d0aa6))) (q (q (w 0x143c58f827f0a3e 0xdb601884e107ee 0x16fa3b0cb5301e1 0xdb43e2888984fe) (w 0x149456484e10bde 0x123c28f855286db 0x118c05d88de89c3 0x138415c89370c3a)) (q (w 0x16a42cc85950bde 0x13865ec836d091e 0x1f1415c8bd70c39 0x14942478bd909c2) (w 0xc72270c36d0b32 0x164c2eb431d8a4a 0x154e1508a4d132e 0x127c3b684d905aa))))))))) (q (q (q (q (q (q (q (q (w 0x154c5df42d5859e 0x127c3b6814105aa 0xc743e887d5059e 0x16a42ca85ef0a4a) (w 0xb3e270836d0062 0x17bc13f82b908d5 0x265c5e48b8885ab 0x5042f78a4d176a)) (q (w 0xb9c235c76f063b 0x146416a87eb0192 0xb3c270836d0a4a 0xb5627882d4859f) (w 0xdb6123864704ed 0x1386131814f0e39 0x4fc3a88a870c99 0x20142878807099e))) (q (q (w 0x127c44e87710a32 0x1a8440188b3090e 0x1f1c064851f07ee 0x2342167c2cf0a4a) (w 0xdb2167c2cf1592 0x74448f436d819e 0x18b4333867301e2 0x1f5c12388610cfa)) (q (w 0x33c29785310506 0x2c7a0e8c3f7163e 0x7443f8455384fe 0x74616788090aa6) (w 0x24522a9c6c30861 0x1fc415c827f17ae 0xfdc247855308aa 0x133a2d4c52f0a62)))) (q (q (q (w 0x10543c084630282 0x154c35b8487093e 0x91c22a80d310c2 0x1156297853107ee) (w 0x28b2104c1410411 0x8243c0849f05b2 0xae409185d503ce 0x217c22a87f104fe)) (q (w 0x17bc0e885950b52 0x1ed4298852d1012 0x134413041d1859e 0xc2c2a482de8413) (w 0x5043b642618baa 0x115628f87f4859f 0x6fa297c745037d 0x1d20dfc9591186))) (q (q (w 0x1f7203ac12700ee 0x96414340778002 0x154e0e88127832e 0x1afc2d4c63715a9) (w 0x238409e89990eca 0x33c1fb82e70f0e 0xc3415f866c8c3b 0x154c41888830c3a)) (q (w 0x220c000455383a2 0x191e3ee81d10003 0x20722a9c1d10aa6 0x6145d2466d891e) (w 0x10cc0d283290d43 0x23c44508653082e 0x1254317862d0c66 0x18435e80f10936))))) (q (q (q (q (w 0xc3c11b82110eca 0x1efc418888307ee 0x123c51b41a589be 0x17e404f42379166) (w 0x1441f7847708fe 0x105e02c80610eca 0x9e421984710d41 0x23c445188a1082a)) (q (w 0x105c078862f0c5a 0x22cc243849b092a 0x19b443282e70f0e 0x8dc0d282bf05e6) (w 0x220c1fb80c90a1a 0x6960e8887b1062 0x6940e8850910e1 0x20da0d2c1d110f6))) (q (q (w 0x32428481d1046e 0x154c3fb887b034a 0x202a0d2c19703a2 0x6943ee827d03a2) (w 0x6960e885530fee 0xbce15c8197050d 0x3d220bc947113d 0xc44561806117c2)) (q (w 0xb9c3c382df05e6 0xacc15d82a10c3a 0xae43fb80c90f7e 0x1f720d2c1d1034a) (w 0x60e881a50002 0x17d44328be91559 0x2272000c00103a2 0x61c1b641a587ee)))) (q (q (q (w 0x118c118893c85cf 0x32411b88df061e 0x13fc15f85571116 0x163c33d86f504f2) (w 0x225c37486cb0d8e 0x61c0e887bf07ee 0x9e42ef84fe846f 0x1afc35b867b12b2)) (q (w 0x222c113864c85e7 0x118c0288a3b0eca 0xfdc26c82f3082a 0x123c4328487030e) (w 0x6944a9871080a3 0xafc2c7830f0422 0x155c5e6827904ee 0x14443885171116))) (q (q (w 0x123c24f88e10192 0x20c44418187046e 0x744441807703a2 0x1dc0c38bbc80a3) (w 0x17cc4458be91106 0x1460e8800100a2 0x20c415c82e70fed 0x74400080511106)) (q (w 0xc3a000c1d10c8e 0x2b34000405184b6 0x1de04182388003 0x4041cacd101d) (w 0x15240e4400183a2 0x7465268592834b 0x132a11bca4316c5 0x262a12dc3d9095a)))))) (q (q (q (q (q (w 0xb140c089b50ce2 0xbce3178ad485cf 0x250a1b6c5571649 0x11c65d983f792f6) (w 0x1d522a9c4d104b9 0xe7a2c9c5d30732 0x16ac4e34035806a 0xc6e18d893a873f)) (q (w 0x4ea2fcc1d31659 0x9f45b8413b8632 0x191e18c8ba48c3b 0x2e42326c52b1421) (w 0x62c0fa466d8632 0x19c616889aa83eb 0x2202200c1630801 0xc5c49043ab8756))) (q (q (w 0x1af63568b328d43 0x154218cc3190f6d 0x13bc2eb81eb0a3e 0x174c2cb8421073a) (w 0x17b42df859508fa 0x187615c861c8d87 0x191a350ca770d41 0x18b424a88a317aa)) (q (w 0x3bc45983b10652 0x1b1e1648a0f14e2 0x21a2374c22513c5 0x9e2363c8750d8e) (w 0xb2436381871416 0x1b1e28785190002 0x5343a2858f1359 0x2f3a0a6c5571286)))) (q (q (q (w 0x155c077862d1146 0x1f6c164850f0faa 0x1b1e36380010a3e 0x175c2ed85cb0349) (w 0x1b1e29286c6834b 0x1c464ac86530801 0x4ea38ec4a71781 0x15ea3dbc55d0aae)) (q (w 0x220c5e3480b83b2 0x21c240ec6c70002 0x2076363881d0a2e 0x222c16486e90fb9) (w 0x25343638001103a 0x636380011106 0x1b1e1f283d90019 0x2374c6210c59))) (q (q (w 0x163c4eb40018192 0xee44f8481d91da 0x6d445743b9830e 0x2430c187106f) (w 0xe2c1974001959a 0xad457881c8865f 0x225e24d813a9103 0x130c56383a90cc5)) (q (w 0x226c27043a996f2 0x3ba270c163128e 0x52244ec3ff116a 0x5263ec826302d2) (w 0x211a3ecc9471625 0x17243aa48ad8a1e 0x11e42408b369167 0x18dc3718940916b))))) (q (q (q (q (w 0xdc21448df81ea 0x293438e84ce806f 0x21942fa88e10f0e 0x138443848ed901e) (w 0x19fa48dc62f0a12 0x24862da872f0dbe 0x4ea49dc79f0985 0x1edc47f493d8766)) (q (w 0x11dc23f88ca9283 0xc341028312929b 0x18dc3718990840b 0x11e42408734861b) (w 0x172457c873492a7 0x118c38049638b3a 0x268e110817a9323 0x19720a4c2a90291))) (q (q (w 0xbb2154c2a5055a 0x113a4d1c2e91346 0x113e24a83fd0b86 0x26ae15382af0cb9) (w 0x151c57c859d15a1 0x26d61ff8b84935b 0x26d24e9c511101d 0x259c49f843105ae)) (q (w 0x23324dac0311142 0x2766077862d1146 0x1c0a4e9c37113a6 0x2a8402847038cf6) (w 0x230456582bf11c2 0x251c45188a11186 0x91c077862f0c5a 0x11f43df84b705c6)))) (q (q (q (w 0x42fa8511108e 0x21c42e389b480a3 0x24fc577850b0092 0x18bc31689471142) (w 0x13dc432848f01de 0x14440288247032e 0x1fda028c37113a6 0x1461b880510a22)) (q (w 0x251c284892910e1 0x14463ee82470ce6 0xdc428789d9101d 0x18448d80f093a7) (w 0x81418882b31586 0x230415f82d911c2 0x12dc3ee82e30a22 0x4423847d0bea))) (q (q (w 0xffc10440f18f7e 0xc424782d10862 0x23041238277030a 0x18b44a388a31142) (w 0x219407788830c5e 0xdc43ee828701e2 0x14628789d300a2 0xdc4028850f0fed)) (q (w 0x3c6024843480a3 0x1cea104c2290c31 0x5c18f431182c6 0xcf419d83870026) (w 0x4ee022813a8677 0x10c219ec5090f31 0x18a4371451187ea 0x31c0284629812e))))))) (q (q (q (q (q (q (w 0x23fc02d893c8e77 0x198a02dc0f3086a 0x10c447f83b307fa 0x246e2478435134e) (w 0x1f1219ec5f50679 0x1fd449ec5130a6e 0x1fdc3f0850d0592 0x117a4e9c051018e)) (q (w 0x259c21682790936 0x1cc439284f30cf6 0x3c44da49d98062 0x16a078c8a1127e) (w 0x123c21883ff018a 0x3a202dc8a11186 0x81415d82b30472 0x17d423e8141067a))) (q (q (w 0x2b2c3b7805b0fd6 0x1c9431b88a11186 0xa1c3e285b50e62 0x1fdc3f387910a26) (w 0x13dc00089d30e76 0x14628780510176 0x10c4219848d0275 0xc42b9806280b7)) (q (w 0x11e4240871a8277 0x177c326857a840b 0x166c0d58506850f 0xff421841ab8b2a) (w 0x10c239dc495067b 0x6044c549b587fe 0x8a43a649d385ae 0x21404c49e1844a)))) (q (q (q (w 0x216c29d83108133 0x20924f4cadb0ba6 0x138438f89ed8176 0x23de47b89ba9417) (w 0x1082507c0d10b8d 0x1002508c479080a 0x194c37a892901a2 0x194e3398677128e)) (q (w 0x19a6077866916f5 0x289e12381871675 0x28b615080bb16f5 0x2e0251bc1631671) (w 0x22f412f4a3b848e 0x18bc31689471142 0x266a51ec0c7171e 0x9f418549ed93da))) (q (q (w 0x2e4c2db4a43847a 0x9f40b7826694e3 0x98416f859f14ef 0xae411e827d1486) (w 0x6e40de82e084c3 0xc8c06c842685c3 0xe1c00b800d0026 0x28ea541c54b0676)) (q (w 0x214c4944a878542 0x2d8c37686550c3e 0x61c1238163092e 0x1bb649f89ea892f) (w 0x275c13b858d1719 0x16fa40ec81d0b22 0xb5615c827f05aa 0x1f4442d8a3710b9))))) (q (q (q (q (w 0x642429c7eb10ca 0x16744f4419186fa 0x226c398861f1416 0xc9c4cd437d8e4e) (w 0x176c2ce853b084e 0x2ec1be82a10bae 0xdf6393889b09c2 0x3fc302802101e5)) (q (w 0xe4c58d86fb089e 0x214c3e0854114ea 0x18dc394881b10ba 0x1c944ac87271136) (w 0x1cc430f8983055e 0x1f4442d81630b6e 0x64207fc7eb10ca 0xa8454281ef018e))) (q (q (w 0x64640f87ad10d6 0x28f2227c59d0841 0x2e8c3f54541893e 0x13d454d84268df7) (w 0x1f06594872a8e53 0x167415c88251085 0x21c04d4825926e 0x692043c23300ce)) (q (w 0x2bf43bd41a5950a 0x11e424087bc9087 0x13645c2827690a7 0x109c19384e30b1e) (w 0x2ec06280bd0ae6 0x18dc33d837101e6 0x2284393889b0e62 0x1c122b9c5b70e4a)))) (q (q (q (w 0x9f439146498c92 0x61c40e47058572 0x21bc06384e08e47 0x275e4f288249337) (w 0x18dc44d899b0fea 0x21bc2db87310e4e 0x2d624cdc47d0fb6 0x50425a49e98b3a)) (q (w 0xf642654a378996 0x2a8605480d89537 0xae453b855116b9 0x29de23e87550b3e) (w 0x1352556c3e50995 0x2b0e2eb859305fa 0x1b02482c47d1209 0x11f419d8a830d76))) (q (q (w 0x1aee1c383228677 0x134a1dcc2d90771 0x2202256c3df095a 0x16ec3074a8394f2) (w 0x924125802503ba 0x26ec38f82630b22 0x92e44d81630d5a 0x1f52356c25900a1)) (q (w 0x144434471f80a2 0xaac12587fc9377 0x1cc430f86550e4e 0x92e2da87251142) (w 0x13123fec0c501dd 0x84c1754ac988de 0x19642094213858a 0x130c3cf8413958e)))))) (q (q (q (q (q (w 0x13ec5c24acb96f2 0x23fc02482d7018a 0x2bbc4b380ef1046 0x2284461848f136a) (w 0x1cc4392867b0c6e 0x246a56dc7c90b6a 0x2de4261848f16a2 0x1b7c39886370ade)) (q (w 0x2284247897f0e5e 0x2b6c2d887251186 0x22ec4be896495b7 0xea457748bb85b2) (w 0x18dc45086df134e 0x123c39887250e5e 0xe9c07f43a98b6a 0xdf4028846310a6))) (q (q (w 0x1f442b785af04b2 0x3fe56d885b0b62 0x8fc1f8813d17cd 0x184412875b10a6) (w 0x3bc07980bb00b2 0x3fc3f58afd0ef6 0x226c39886370fa2 0x200c42d85b10e4e)) (q (w 0xeb45f140ff95b6 0x1c944ac84d91672 0x1f542da872f0dbe 0x186416585f900a2) (w 0x1a2c1558ac705d2 0x96434a8b5112fe 0x1cc439288a11186 0x1b7c2478b790ade)))) (q (q (q (w 0x25fc12585b50e5e 0x92e2da87251142 0x198c49782ad043d 0x2a0c0f7821f8f3e) (w 0x130c25f8b7908c6 0x15bc3c687c5158e 0x123c34a8b5112fe 0x2d444bf8aca86fb)) (q (w 0x92c1be848f0d2a 0x2284461872f0dbe 0x16d4398868b0e4a 0x88c331424b81fe) (w 0x1b7c1558ac70c32 0x2de43cf85b50e5e 0x228446186df0986 0x15bc2da87250e5e))) (q (q (w 0x123c3e9881f10d6 0x2de4563821e86fb 0x1cbc34586df0986 0x230c34a88a10e62) (w 0x7bc2dc821f891e 0x1eb44358a8314de 0xdf43f6856f103e 0x3fc125848f1322)) (q (w 0x248c286885c8497 0x92c07f85b50fa2 0x92e305837081ff 0xcdc394437d94ea) (w 0x26d4168855287e3 0x13422a9c24712aa 0x154c12e89550822 0x9765a88247136a))))) (q (q (q (q (w 0xae04e81e90055 0x27207fc51701fd 0x1f12208c08b027a 0x16e43988637171e) (w 0x6460c8880489a3 0x187c31b82a10622 0x16e4393889b0e62 0x22ec208876e8623)) (q (w 0xacc542874f152a 0x1fd43f08791133e 0x1cbc36f84d10622 0x15441d183990a76) (w 0x7ae24785b903d6 0xe663ed8a290e3d 0xc44505857110dd 0x123c26187270542))) (q (q (w 0xc462dc872f0dbe 0xc441d1c0510939 0xa8450581908623 0x123c2f083990746) (w 0x7ac2e9859d0b82 0x1cc430f86370e4e 0x6462dc87251186 0x2ae407780c5168d)) (q (w 0x1c9c44d809283d7 0x1cb4389872512b2 0x130c3cf81ea8127 0x1cc431b8411958e) (w 0x1b7c39288c31142 0x123c40487fb0e5e 0x15c61c485538b72 0xae415e87c70aa2)))) (q (q (q (w 0x17242b88a98857b 0xae43e382bd0ba6 0xe620c8c0ff0322 0xc4424787251186) (w 0x1c94461848f0bc2 0xddc3aa85c10b3a 0x2de42a942bd8b72 0x123c2dc872f0dbe)) (q (w 0x64415e82b90f8e 0x15ca0c8c92101fe 0x17042f285e103fe 0x176c2eb853b0b3a) (w 0x1c9446187d30f92 0x208421589f90b72 0x16e439786df13f2 0x27b427042bd8856))) (q (q (w 0x28a44dd43119136 0x175c2e0848f10de 0xe6418883a28733 0x1c9c2ce85db0a76) (w 0x16c439288c30bc2 0xe662eb85c1091e 0x2d3c21381e71149 0x16e4398863713ca)) (q (w 0x176c2eb859d0732 0xe6607f8191057a 0xe621d1c45d0aa1 0x5945a043999242) (w 0x25bc2c684e509c6 0x1a94349869b0a52 0x130c5bc8ac70aea 0x226c3988655091e)))))))) (q (q (q (q (q (q (w 0x1b7c39288a10e4e 0x2e5c2d880930e5e 0x175c29d85c10bc2 0x1fec24780010bb6) (w 0x16c439288c31012 0x1cbc36f8821100a 0x123c1cc880d0b62 0x24e07f8191057a)) (q (w 0x268c2ba8b3d0cb1 0x104c3ed419185da 0x130c5bc879f0322 0x1cbc36f87310d16) (w 0x1a545a888a112fe 0x16e439288c3091e 0x64607f80930542 0x118c2eb85c11215))) (q (q (w 0x230c39786df097e 0x27e415ec5b90e4a 0x1b7c56543998856 0x22844bf83990e5e) (w 0x230c247869516a2 0x24c0c885b90e4a 0x64605d814a8127 0xedc2a581791519)) (q (w 0xe66045813d0056 0xede3e382b909a1 0x2284461897f04b9 0x1cc4392867b0c3e) (w 0x976150848f0b6a 0x1176028849d16d1 0x8bc22e83990edd 0x267c23183c70e9e)))) (q (q (q (w 0x230c36f84bf0986 0x1c9439783371142 0x1fd43c88a850b72 0xaec1db848f04ba) (w 0x8be07f80930572 0x2de41e48ac703d5 0x1cbc31b86df0986 0x1fec24785b90e62)) (q (w 0xedc117880d1012 0x7409d41eb81fe 0x3cc07789b5133e 0x19ec31b88a10dbe) (w 0x123c39887250e5e 0x52a09dc7db0b6a 0x118c2eb859d1652 0x16e439786df097e))) (q (q (w 0x24e0f5848f0126 0x6fa0f5c44f0bad 0x23943c8422f830e 0xe660c38a7084bb) (w 0x5ec3cf86a307ad 0x1b7c17484c316f2 0x88c34588a11186 0x1cc4392872f0432)) (q (w 0xa8424785b50c32 0x24c07f87db10fe 0x88433d86fe8447 0x32c05f82c50582) (w 0x95c3ea86190e62 0x1442da8669048e 0x95e3eb87c90f8a 0x95c160c2250c31))))) (q (q (q (q (w 0x2b1c110838084af 0x1b7c17686950986 0x1c94397868b1186 0xad40f785b90e62) (w 0x1e343eb848f04ae 0xa8404982c10f92 0x123c15e42238446 0xfc2049c0930446)) (q (w 0x14ec2e9859b0b3a 0x2dc0c84223948e 0x121c2c7813904be 0x260c0cc81bf09fe) (w 0x1dec16f808b027a 0x88c113875b0a82 0xacc028885d0aae 0x216c396871312b2))) (q (q (w 0x1cc430f872500e6 0x2a1415c87eb0b66 0x218c15082bb0f52 0x2de04987d101fe) (w 0x30c06881890c21 0x150c0ae89810342 0x2cf42bf838f06ea 0x187c32a8557148e)) (q (w 0x1c4c39288c30e62 0xaa061c5b30e5a 0x23c3bd813d07ba 0x844113875b0a82) (w 0xe9c028885d0186 0x1cc05b848110a6 0x1fac2d987310c3e 0x217c40d82b9150a)))) (q (q (q (w 0x24c43187d10f52 0x1f42015c2a101fe 0xa8401588030582 0xae04980ff10c6) (w 0x167418889d70fd5 0x1f442ed85d70a76 0x226c39886370056 0x24c42d85b30e4e)) (q (w 0x4f450180f280e7 0x27442c8845e811f 0xafc570827504f2 0x2bf43bd808f0746) (w 0x1c9440187d11036 0x16cc39886370cf6 0x16541a68506816f 0x23e454840c38b36))) (q (q (w 0x30e2aa80c302fe 0x178c29e853f1295 0x21740618b3d0af6 0x1f4442f881b13e2) (w 0x2564398867b10c6 0x1cb438987251186 0x17041d3885b0b66 0x30c05b85d48187)) (q (w 0x1cc432a87d10202 0x2de1d3885b0b66 0x121c1a0855512ed 0xafc52d84f316de) (w 0x844113830f0eb6 0x2bf43bd808f016e 0x230c039848110a6 0x16cc39887250c6e)))))) (q (q (q (q (q (w 0xac07f88630fa2 0x22ea015c0931006 0x155c1cc4073893e 0x30e284885c816f) (w 0x218c3e8802b016e 0xa1a015c09301fe 0x27f401540d1892a 0x24c3e880ff10c6)) (q (w 0x1f1c2f9813a8057 0x23fa049c4b70056 0x2a7c175413b8aae 0x15bc4fc821f0596) (w 0x1a2c3eb87c90856 0x57639288c30e62 0x180a0c4c3cd1591 0x12dc01585af02ba))) (q (q (w 0x24e04982e30b6a 0x123c5bc891b0985 0x2d2440483a882bb 0x12dc015856f0be6) (w 0x21fc0ae41918126 0xf3423784ba82bb 0x6845a884108343 0x2284461843702ba)) (q (w 0x1b7c39886370e4a 0x2ad20aec5b90e5e 0x123c0ae41a180be 0x15641a188d882bb) (w 0x230c450893a843f 0x88e39786df0e4a 0x576049819102b9 0x2d4434a82230825)))) (q (q (q (w 0x1b7c5bc87251186 0x21fa0c8c5b50e5e 0x10dc0c84223904e 0x123c2da87251142) (w 0xbb2049c15d0126 0x15920aec2ad0432 0x162444c85e103fe 0x1f1c2f987da8323)) (q (w 0x95e4d5825e8433 0x1842143c5a109e9 0x2f9a05fc0cb017e 0x17cc13042bd87ba) (w 0x644324818e8583 0x65c47f83b309f6 0x10d402484310126 0x7ec514864a831f))) (q (q (w 0x7dc0248589031e 0x259c49f84350862 0x230c4508093032e 0x24e24785b90e4a) (w 0x63e2c6842d09f9 0x1faa0c8c00d0645 0xb1642e87d11206 0x2e8424385110f81)) (q (w 0x16cc39288a108fa 0x24c47480ff0597 0xc462f882ca81ff 0x24c2d98731058a) (w 0x21744ab87d0858b 0x24c01588e90126 0xa245d88a1a8703 0x3fc16282e308fa))))) (q (q (q (q (w 0x3fe1c085f10b5e 0x3fc2a289e915a1 0x3ba07fc38108fa 0xbb416181dd0c16) (w 0x1cc431b868b0fca 0xb3c3e341dd8b72 0xb3e23e89ac858b 0xbb21c0cafb0a05)) (q (w 0xe3c1d5854303b2 0x1c4c59e8a470a0a 0x1cb434588a11186 0x8942dc87310e4a) (w 0xcc0bc43a38aae 0x5e630582a88067 0x5ec357881907a9 0x14fc29e86590c56))) (q (q (w 0x149a1d4c57b0afe 0xd621d9c0ff0b5e 0x1cc431b83b313ca 0x1f441d9c47d0b72) (w 0x297c39243b78126 0x29ec0d343d78b72 0x150c31581d70d5e 0x291c2bf838f0756)) (q (w 0x1c4c45087310caa 0x230c2ab8b3d0e5a 0x218a1c7c5b90e4a 0xedc07f8093016e) (w 0xfc64cd880c8757 0x1c944ac89f1076d 0x3fc1d583f10b72 0x2a040a0898c8823)))) (q (q (q (w 0x155c5b4838f0efa 0x104440f886b100a 0x11f41db809307e2 0x16e439288c31142) (w 0x20121c7c0ff0756 0xe3c2fa880d07ae 0xe3e1d583b701fe 0x774109837d0551)) (q (w 0x1c4c11187310d16 0x21bc53a882d0e5a 0xe3c2dc872512b2 0xea20eec0ff076e) (w 0x87c4798557167a 0x1c9446189590126 0x16e439687130446 0xe3c0ee822501fe))) (q (w 0x207c1d140ff876e 0xedc1c781dd01fe 0x299412d878481ff 0x3fc594835883bb) (w 0x7fc3ab08fa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1026920227353051177),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,1013429776952729733),(15,9335169517714511872120),(20,124521868339641412000743429),(21,77380587516760990008942679),(24,67),(25,810742502202318989),(26,13221855373),(27,990909029164556421),(28,7342691439533838475398),(35,508963389520224297),(38,122060220211335),(40,139103724535895),(42,1108007568553951367),(45,846781818058660489623374995460),(49,19948751844240868136501252),(57,712735),(58,47189744013587044282383003897085198353),(59,633901773564567400001813487778),(62,5801031618344898252276075981840388),(63,117112082899092),(64,5801031618345267205181845159534609),(65,136352327442496),(67,8892267488467496304775),(68,539804728798110070748749037703),(71,84633072383652313548193833),(72,423372453188984858),(73,1139527811834060887),(76,62870046294216368882516103),(83,15384953880132746117139),(90,9298167939327208341652),(91,66528037625897),(95,1842008535035191302),(97,125909114601568),(104,500914421501820485028089689451089635967022),(110,14228553877),(111,1116968032187777040),(115,14362591383),(116,633893309312739995191319216287),(120,15237470023728966729732),(123,9445872500153832145056),(127,76473044552258289421574231),(128,1333121018260430853),(129,75564874335441879278280851),(131,138003609215111),(136,123709487833223),(137,118211795656837),(138,436884902009806879),(145,1112492474403037348),(146,1026940575633997924),(147,136351857418281),(149,127008023158934),(157,14094852765515978096727),(164,67132261031769992436841700808414363654),(165,1031445275242807444),(166,508963389050437670),(167,1153060607592603709),(168,67077121941551),(174,175926222889001),(181,881501563282706316697627066372),(182,14093821435703147896863),(188,32038969482772916761436166),(189,1819512527936544812),(190,1026919682631049348),(196,193521630584909),(199,13208364209366274596947),(200,65894242622850079749456006),(201,126455515512999),(202,126455112851590),(206,8523395679379461947524),(207,549499634189058140),(208,18790817797),(210,77380587593326033643094178),(212,53332152950832),(213,9261337508720391168169),(218,1612356293946564646),(219,1769972931565568044),(223,1860048775423967270),(225,41543425797404741679896662700199133318),(226,123323420617485105863835714),(228,102266259734690),(232,633901772974235567991572135976),(237,108864805150729),(238,633897843965317323446612262942),(241,66498779220541854063067284),(245,9445872497405590012092),(248,1657386790648406055),(250,1612459097813557295),(252,170427658133519),(253,1720437186371412047),(254,21475369008),(256,128452426897000134244352014),(257,77378373727310567179542673),(258,9335047913926496256052),(260,544997681681367057),(262,18858098741),(265,175926222905385),(268,9482765956958927716392),(269,9076798001593969787026),(277,277330607695589446404865884176),(279,1860048775423967273),(283,34156213174254881670037540),(284,1085473625552068770),(288,8120680486),(289,549495785898303553),(293,222659225337862),(299,122112871452837652644347924),(301,1153045214430617759),(302,103366442377268),(304,633901773564405263816883191967),(312,15237560097920202039335),(317,170432557203494),(323,1062975420302393508),(325,1657386792661942317),(326,170428396429350),(327,8120942654),(330,126035017979635242799349786),(332,1004416529646256264),(333,1108003719927685270),(334,35738289143858),(340,1819512527936528430),(346,1139514621721690274),(347,77380144655275690485457056),(350,7637744768021773295752),(352,76473450290563068531589279),(354,8301791526421677801502),(355,35738154844191),(357,77380587593328783763906647),(359,1139543211977121997),(362,9445872513347166314664),(367,869299742987010207),(368,12819210398),(371,4169419059958408142889),(375,103911969529904),(377,228701170204689),(381,66527231909929),(384,17614319690372888063741565640026431525),(387,4169459609949857775633),(390,154487894016087),(392,9335137992516582711383),(394,80273342496835),(396,7748648027992806282226133677162500),(397,32039670540121858879045636),(398,76473745582590033768210484),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(405,3800484189479333339156),(406,1459212463857246212),(407,3689713644246086500356),(413,633901773121827541579848073396),(414,188022797328471),(415,1026937276964839556),(419,1468220762757849094),(420,1468229558850871302),(428,125908847075476),(429,4362567700),(430,1035945575865442438),(435,959367887847751827),(436,1108003719927685279),(437,981902380337037398),(438,1914091971288031280),(439,1788082989398769705),(440,991252),(441,125908847091925),(442,15053020595190753755202),(444,923326993851793540),(447,932334193106534532),(448,544996034964144169),(449,986377388634980484),(450,1540401502702059582),(451,119860593524899),(460,66527836299305),(461,1153060606586691772),(463,1139547610023649464),(464,436900847075991583),(470,13209454080476299665487),(471,1337625720956297257),(473,76473044606326227115909207),(476,508963389520027679),(485,227055661408294),(487,12064648055249806393410),(507,1400681613432176702),(512,886454532439467931273647169540),(519,16912728127),(523,229253879136309),(526,9335178524913699397813),(535,1932095923027591238),(543,122060220711062),(546,123709488226454),(549,1531276106215890964),(550,1333091880732508177),(554,136901278171188),(555,1108007568822427798),(557,1122425),(562,193520556793941),(565,76473745582590033767333918),(568,4169428083101185515561),(577,1661881595122647120),(587,486445391383273513),(590,1080990366486618164),(598,9445818456958437687455),(606,1117010919383736440),(612,9335178524913900683425),(619,74961333834901890245099640),(621,138554573168781),(622,125359158239381),(624,1032519373351505834276999733268),(628,1121518367436087446),(630,549490835746709530),(632,77380587629359778128920757),(633,207263780880446),(640,544992186069606441),(663,15939599230480971186214),(665,1333091880732491793),(666,991251),(667,544997681681383465),(668,1860040527677186086),(673,32946918338680239438708780),(680,1080994217999302828),(685,1612350795918622767),(688,1720442134777831503),(692,131957436235982),(693,131957436235950),(694,1337628469735735332),(699,25636487227),(713,77380587633869427754893521),(724,238047019040785),(733,103374078441400680801665031),(734,1121518367436087431),(739,11363649242107861958661),(742,138555311210682),(756,1612345298226110505),(770,1751936540138848260),(771,186923486978116),(772,1751958533056086060),(773,222655533981702),(774,193520556818517),(775,1823994134176776196),(776,1842008532686258180),(777,7748447747163028619411),(778,14352044320389790793794),(779,2941239),(781,1139534415213011140),(782,9335065917328211648672),(783,3547445),(784,27716370470),(785,1720435536634175550),(786,463926290513526825),(787,3481873),(788,13023761630398553096200),(789,14499618272979467206722),(792,3449113),(794,3514649),(795,3547417),(796,959381083598143624),(798,626466576952146184164456439976),(799,262463237744553761983627837444),(800,3514655),(801,3547423),(803,32040297760945562395926534),(806,279807395833728110513388732462),(808,3449129),(809,11474338740137854648361),(810,3547433),(811,12876304794493026664514),(812,14942340130748496445506),(813,1783483730447679532),(814,1819512527466643500),(815,1842030525603495980),(816,126035018123768025208995866),(818,1720568579890094159),(822,262474421489161483201370275844),(823,197366498344998),(824,60479716868155),(826,3449143),(829,3547447),(830,1878068121400131634),(831,193528878342231),(837,3547457),(838,210014103388219),(839,68915560935102388437680260),(840,210560839303228),(841,3252549),(843,1117009263874285661),(845,3252551),(846,3318087),(847,1603336999258267693),(848,1010270297401675909507230244912),(850,14610298737421724516418),(851,1008928926910234782),(852,80273342496875),(853,756685010740740136),(854,139103723774005),(856,170428664791071),(857,1026900988382969956),(858,1468220762757849127),(860,8120664117),(861,65894242622850078675615876),(862,59152937974807478921969944492704645156),(864,1139534415078768836),(865,1139547610023633080),(866,3449175),(867,123709689569413),(868,3514711),(870,954843394345042004),(871,864771401797632064),(872,4169428086951623770150),(873,12950091770787864870978),(874,138548264091780),(877,53332622876734),(878,1288081174836797454),(879,3514721),(880,1080944183911415920),(882,963850593599782998),(884,18858000422),(885,959381083127947397),(886,51682885287956),(887,1616818657256849416),(889,3449191),(890,3481959),(893,123157382897760),(894,1035908187637710950),(896,66526963810396),(897,170982246170686),(898,9335165016312028504233),(899,1008886589873487968),(900,14610298741271156064322),(901,3539065),(903,34156213174253781957345348),(904,1052373858783932616013489971204),(905,3481969),(906,810728206269186100),(907,9445602264933595349041),(908,3023169),(909,981897982156111924),(910,9150598493085333971064),(912,9335065928322052685958),(913,56630687875113),(917,1139534415078768788),(921,210014909087809),(922,1117012568181407864),(923,169328347856932),(924,1080994217999245484),(925,22951977047),(932,125908511531156),(933,25703202866),(937,936862535100989575),(938,77380587633869427754893516),(944,216195324652453896),(948,131957302001805),(949,711649014467035166),(953,1139534415481462938),(954,18791178293),(961,14094708654725948563518),(965,2941237),(967,1153045214430617760),(969,1153054010859290784),(971,3099395315889445421062),(972,77380587588826834210037908),(974,20804182047),(977,5132058759699407531524040141357188),(979,193528073035870),(981,1616859344019447902),(983,9150242661430939549736),(985,1108003719121903763),(987,4169464099250867585028),(988,15089914069593136472110),(990,1008926177124515936),(997,66524480446484),(1004,15385071001762416369684),(1010,66524816064572),(1017,1819512526996881452),(1022,2293765),(1029,13577312605485356417069),(1034,66526963794000),(1036,544997681681383441),(1038,56630687875110),(1041,1540401503171960870),(1044,20805214270),(1045,846777897163571333),(1047,8412562077158187901096),(1049,1116972980930379896),(1051,115465624150921100168511526),(1057,1008893186070544471),(1065,9335061429123894853728),(1072,115465624150921100168511529),(1078,1657386792527716423),(1083,210013029621791),(1088,77380587498728999716487330),(1090,25636356155),(1092,1153058410314866869),(1096,175926223011871),(1097,12618036870511105556559),(1098,2892057),(1099,30831113673399250221842436),(1101,3416421),(1102,51682885140499),(1103,169330495422517),(1104,3383639),(1105,3383607),(1107,4161183764),(1108,5704761397),(1109,20871020552),(1110,127007821070420),(1111,1720442135448969278),(1112,102265185853589),(1113,77380587588826833874542796),(1114,9335047913926496157736),(1115,20804755518),(1116,23690199102),(1118,188022797295667),(1119,9445872506202152935572),(1120,20804255797),(1121,3383679),(1122,18791178248),(1123,117112082432133),(1124,117112082702469),(1125,981901280825409620),(1126,20804280373),(1127,194071185047614),(1128,1157564209166024768),(1129,141303955062848),(1130,1153060609405583580),(1131,1134995623226376222),(1133,3137657),(1134,66526963810389),(1135,436896997979619336),(1136,9150310206077084893214),(1137,186923486978130),(1139,508963389251969103),(1140,1157564208629153856),(1141,1153045214564835488),(1142,76473708666543750399918110),(1143,2548021),(1144,3416405),(1146,2398355985748044693524),(1147,250083535267882063511752671273),(1148,170431752167462),(1149,127008023134358),(1150,12080816263),(1151,1720563081526624343),(1152,123709354033357),(1153,238051180060713),(1154,9445872502354197782676),(1155,77380144848943670346776751),(1156,122060220317831),(1157,210014908956737),(1158,66524816064560),(1159,495447640419844144),(1160,549499632041312304),(1161,2629943),(1162,1112492474403037332),(1163,869296994543542434),(1164,8120705072),(1166,170431214927913),(1167,169330495365156),(1170,4501514520123564343376),(1171,210027525554238),(1172,11363649242107862130708),(1173,1153060608666992819),(1174,2150098843603384418182525842767876),(1175,262470492037476332793191841836),(1176,140754200223928),(1177,959370087072440467),(1178,968383332164452484),(1179,9445872513898734166197),(1180,1747442840008957956),(1182,69822107455609051959246900),(1183,227055460081702),(1184,7748727253737432085907214025408516),(1185,1720437186975481918),(1186,27716730945),(1187,3416373),(1188,9445872508950931939516),(1189,32039854985043497655459884),(1190,9335065932723455115348),(1191,1108003719927292039),(1192,1860048775423967294),(1193,9335169515514951745656),(1196,3383655),(1197,210013231210558),(1198,210013029646387),(1199,9335052421375286984858),(1200,9445872500154973159629),(1201,9335183041157240832120),(1203,227055460081726),(1204,170428664791078),(1205,35737483739174),(1206,35738289143828),(1208,139102651064525),(1209,1387154318989631508),(1210,614081130122143145027645145104),(1211,8781650092015765151889),(1212,175926222913567),(1213,3137847),(1216,1387137825308483604),(1217,169328817643556),(1218,9482765963555997745204),(1219,1441214007528095785),(1220,13209264933140576059430),(1221,170428463489062),(1223,549492487162134590),(1225,60479649800257),(1226,170428664815654),(1227,1153045213557817503),(1228,1531277205324841013),(1230,175929444278313),(1231,1585329197751713809),(1232,1787965337157812228),(1234,1531274456545517588),(1236,117658348167263),(1237,1819512527668027438),(1239,1013422629388877957),(1240,122060220391559),(1241,2433032),(1242,188022797295635),(1243,3800484180132679155720),(1244,1387155418031472676),(1246,227055459901478),(1247,26391030841352),(1248,2891784),(1249,4161060872),(1250,633901773785977887723682726069),(1251,1139547611433017528),(1252,20804059167),(1253,1531277205324840980),(1254,2293845),(1255,436900846270316552),(1256,8255381566),(1257,170427859460137),(1258,123709689569415),(1260,13909394518564457824260),(1261,50583239802900),(1262,5704785973),(1263,4362469384),(1264,756683909819277361),(1265,35738289045524),(1266,2293909),(1267,170428664692767),(1269,3375124),(1271,20804182054),(1272,1612350795918647337),(1273,2293897),(1274,12987016795678822875185),(1275,35738154827784),(1277,2531348),(1279,1108007568553975958),(1280,1153060607593439420),(1282,1400652473018236948),(1283,21542453286),(1284,35738289045542),(1286,8302025743298779676831),(1287,1387164214124494853),(1288,139102919499972),(1289,118211795779732),(1290,3137895),(1291,1720442133703827487),(1292,1603340847750209572),(1294,74357129206533206764601396),(1295,1860047126156468294),(1296,633883637795502616463772221585),(1297,116558367203460),(1298,138553096519884),(1299,66527366127657),(1300,1720442135448969310),(1301,262466865186185465618499887131),(1302,169337475473461),(1303,1121520016703365304),(1304,9076811512392852299974),(1305,1108009218089869510),(1306,30528992813381748808515604),(1307,5192853998051469872759626201047201),(1308,106115557138606),(1309,491573),(1310,51682885468213),(1311,118211392823431),(1312,1616852745674276902),(1313,77380144655278989490167977),(1314,1441203012411834389),(1315,1657386792527913008),(1316,1612356294147891270),(1317,1153045214430601376),(1318,1153060607928934560),(1319,8120868872),(1320,633898145016036472503902929055),(1321,9445746393866908729503),(1322,9445818456958974943392),(1323,77378373745326614956466321),(1324,77380587498735597457416340),(1325,66526762426430),(1326,66526762426450),(1328,1080990368634101844),(1329,8781690634858913120422),(1330,1080983771162443888),(1331,130303671771268),(1332,127008492937429),(1333,1013430327111630998),(1334,1612349146651205670),(1335,3375225),(1336,66527836299302),(1337,1080943079768596521),(1339,42540427909027167736233862451151937705),(1340,9445872508950931742893),(1342,1135039057156775977),(1343,8855391997672062066729),(1345,77380587593326032837787810),(1346,1139516821281816738),(1347,1548341),(1348,8855301925678172479529),(1349,1130533264211607716),(1350,77380587570812985120686244),(1351,125355601207437),(1352,66526762426406),(1353,13577312605488510509093),(1355,106389641581193717739126833),(1356,981897982156210240),(1357,1153045214564942031),(1358,1585329197751640141),(1360,98966181159044),(1361,123314603042287727034376258),(1362,210027525423135),(1363,8043748802220791185540),(1364,13577312605488041033805),(1365,1130538760830238870),(1366,1153045214564942029),(1367,477902286077402023408285507729),(1368,50583239688212),(1369,66526158225461),(1371,15436906723),(1372,18790817799),(1373,1612349146651205673),(1374,3023129),(1375,7932901679850289528979),(1376,1116972981668618360),(1377,5192923331761425220963724154118329),(1378,1008905279020638229),(1379,23623114843),(1382,991317),(1383,3547156),(1385,8120336392),(1386,153934379515921),(1387,1139534415078654100),(1388,495449289687171103),(1390,210562987049052),(1391,53332421550142),(1392,20804255763),(1393,544961945942654984),(1394,959382182505652371),(1395,1139540462862303419),(1396,1080994217999442092),(1399,188022998622278),(1401,138553566380241),(1402,633901773896658357115890008261),(1403,9298118379386046660742),(1404,139102516822221),(1405,2941049),(1406,8120885279),(1407,544992186270933033),(1408,1612345298226036777),(1409,210014103674911),(1410,990909030104211589),(1411,9150589481488032718968),(1412,436900847076171858),(1413,1612350795918647366),(1414,108208011408953200419414117),(1415,193520556802079),(1416,1035947774888738918),(1418,188024743510103),(1420,950360688592978068),(1422,1603411766250586180),(1423,1139547611432755384),(1424,553996086789505111),(1425,1108003720128938134),(1427,210027525054511),(1428,1220729),(1429,7859128219301800099880),(1431,20804149295),(1432,7464206541841843005539712053641282),(1434,127008694296791),(1435,981897982156013608),(1438,210014103625815),(1439,991240),(1441,120960709206212),(1442,1603340847884836932),(1443,262470492037476332790708486148),(1445,120960709206164),(1446,1603338098971279396),(1447,77380587498735597255950484),(1448,25636462686),(1449,1265537886321950728),(1450,12544204851622588293140),(1451,216195324518236168),(1452,125908847075538),(1453,10920927390935567114248),(1454,9445872506202488479932),(1455,10551960999658288291871),(1456,197370525368382),(1457,1603340847884836900),(1458,436900847076204631),(1459,1153054010859307168),(1460,1720563081526566943),(1462,8120885315),(1463,210014841978942),(1465,1842018981268070406),(1466,3088695),(1467,2547833),(1468,193520556818509),(1469,169328817643540),(1470,20804280370),(1471,32988906012692),(1473,532533),(1475,6510256196),(1477,120960574963845),(1479,2293813),(1482,188572754436161),(1484,119687567288493311217205314),(1485,1544796801508032550),(1486,990909029970133125),(1487,1657386791655301168),(1488,1153054010859307228),(1489,991285),(1491,9445746397715132317841),(1492,1720442135448633391),(1493,8120705077),(1494,8120705084),(1495,544994935318528068),(1496,12684566593),(1497,1396172513494868009),(1499,170431215026217),(1500,1013430876867518624),(1501,13134536697925339521029),(1505,125908377288852),(1508,9335065932723052249140),(1512,138553498198101),(1513,16913465429),(1517,1585329197751697425),(1518,9445818456959310471328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693040 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87e2fa8b290f31 0x88e2d2828903c5 0x24c07f83b310b9 0xae419881ea81ff) (w 0xb04421437d94ee 0x3fc40186fb0f52 0x23a4165438f8126 0x9c2165c38f0126)) (q (w 0x9c64618b6f0bba 0x4ec5858a6d085a 0x22844ac88c30aae 0xe3e26c85b10e4a) (w 0xb2c049885b10c6 0x17d423e837c8747 0xb2c10f83a286fb 0x20341c78804843f))) (q (q (w 0x13ca10fc2cb043e 0x1cc433d82c90f06 0x87c2dc87251186 0xb2e1a28434843f) (w 0x10d21c7c345143d 0x13cc4508a1f0bbe 0x87a1d1c5b90e4a 0x10c207fc0ff0a3a)) (q (w 0xfc1fa8433112e 0x7405e87210e56 0x228407780f30176 0x16c439887250c6e) (w 0x24c07f885d0f62 0x16ec1c4864681ff 0x56c24d84950aa2 0x9b4218843303ce)))) (q (q (q (w 0x16742d283f50bb2 0x217c27b8b290846 0x228439886550572 0xac2f985b10e4a) (w 0x24c3e880ff00a2 0xea61138532843f 0x1d6c04683dd0139 0x56c54783050752)) (q (w 0x2363e8826d04d2 0x141c1e183bf0271 0x9d4087817f057e 0x168c129825104ee) (w 0x23204ec599048a 0x214c1a6809d1652 0x1dec10f808f08f2 0x19ec31b865515fa))) (q (q (w 0x1442d882b90e62 0xac3e885f310c6 0x144c049880301fe 0x14407f402b81fe) (w 0x274406289d8811b 0x19ec1648ae101de 0x16cc01587310c6e 0x15441cd84268057)) (q (w 0x10742ed81e70b3a 0x11f42fa82b9169e 0x24e188802a811f 0x11f4395808f0445) (w 0x2760ef8034811f 0xac2d789e5011d 0x16e439886370126 0x142407f8513011a))))) (q (q (q (q (w 0x17cc407402b81fe 0x2e5458a408d8bd6 0x712047c48f0486 0xe6c2a840938c22) (w 0x43e201843c81ff 0x45209cc9730829 0x60449641158556 0x3a4158823883bf)) (q (w 0x422074c2b714a2 0x2c609880b1052e 0x2d642c941e78bae 0x87e23b85c907da) (w 0x79c111c361087d 0x132c26785c90ee6 0x101410f41e788ee 0x215a121c847043f))) (q (q (w 0x132c121800103ce 0x1c642be41e788ee 0xfb428c8592856f 0x79c2e48477060b) (w 0x175a0f3c4770996 0xfb4422822905de 0x401587ff0eae 0x2152177c4770b92)) (q (w 0x20043ac82098412 0x79c17783ed0446 0x4c415084cb027e 0x11dc2eb84cf0282) (w 0xfb410441318b92 0x4c43b988010eb2 0xbbc2e485d70542 0x133c09f814103ce)))) (q (q (q (w 0x512098c4770996 0x71c08441e787de 0x8263458890838f 0x1fdc3ce88ef113d) (w 0x175c1508145126e 0x17241f783050f0e 0x4c423b84cb099e 0xac4004223959a)) (q (w 0x146412142ef8ffe 0xfb42e484770b26 0xc1635c87e68487 0x133c1218145126e) (w 0x88c1f7821f0262 0x11dc2eb82a10996 0x540e341318b92 0x87e2528130838f))) (q (q (w 0x1fa2111c2bb0bb5 0x1b32121c7e70002 0x1e94188c02b0002 0xd3600a800b0022) (w 0xd863d280010f41 0x10f21d5c3bd1739 0xaec01943b38696 0x152c1d285db151a)) (q (w 0xce2fa83e50666 0xeca1d2c4a91535 0x7bc03a43b38952 0xca03ac2a1150a) (w 0x12a4475403388fe 0x29942868b1083df 0xdac00088ca876f 0x1f9c312883e8787)))))) (q (q (q (q (q (w 0xf5e41e87cd14fe 0x186a120c2d90481 0x4c00b8387063e 0x6e1f4801b1196) (w 0x2cda1f4c4a9174d 0x39405b81410c3a 0x104625580e487e3 0x104e2d688fb087a)) (q (w 0x165459b84c90c39 0x39416c8443176e 0x17d410f84ab0ed6 0x2d9c53244278572) (w 0x10fc07283f10282 0x87c5d18715084e 0x2ddc20986fd0bea 0x10f4208844287e3))) (q (q (w 0xdfc1f887350b56 0x10462fa821f154e 0x1d43ce86750c75 0x1e1c06487650fee) (w 0xae401888471106 0x2b3423e830480eb 0xa8423e846300ea 0x13bc03ac5d50572)) (q (w 0x1342d58365067e 0xecc23e8143020e 0xe9c1d281ef0952 0x104408889d50026) (w 0xc162fa821f154e 0x7bc222814101c9 0x1d2208c011070e 0xd9419f84ef0a32)))) (q (q (q (w 0x7bc2548143009a 0x275400983a7074a 0x167420183230222 0x87c2088aa7060a) (w 0x138433943058bea 0x20f406384118f3a 0x109e3f387cd0eee 0x1f743fb841110e1)) (q (w 0x32456684118f0e 0x5f41cf81b3084e 0xaec17e82b905fe 0x14c1b2839b0666) (w 0xf944b8847f0096 0xd4c2fa8a4d0282 0x110c2ce8ac282fb 0x10442d589310a3e))) (q (q (w 0x29340a0847f0066 0xa8420b40338bea 0xd943ce839b0ce6 0x149403487870fee) (w 0x5041f280c90066 0xce1a985f5149a 0xf5a15dc5951555 0x22b428c851f0a4a)) (q (w 0x50c4b88033108e 0xaec20e85f5149a 0x174a019c47f06a6 0x293c21342ff8576) (w 0x107452681410066 0x1644b8854b0576 0xbfc1ce836500d2 0xd4c1f285f508fe))))) (q (q (q (q (w 0x754040403382fa 0x251c32089b9113e 0x91c3ce86730cf2 0x54c16c8b4f0e2a) (w 0x1aa4366876b0032 0x121c06d803306f2 0xf9426581410286 0xe2423f8971149a)) (q (w 0xce01885f5060a 0x17d410f8017001a 0x75600380e482fb 0x50422282ff8066) (w 0x1d2182c5f503de 0xcfc1d984ef0b2a 0xc1400480150816 0xf641d385af06ca))) (q (q (w 0x50c0a083a508fa 0x5f41a585f503de 0x12442ae85e680eb 0x6341a2881c860b) (w 0x2b843fe86108667 0x1a0434288a30c62 0xf5e0a1809e868b 0x40e2e582b30205)) (q (w 0x24342da8b75165d 0x934021863e8823 0x9d413c87fd01e6 0x19ec57086370822) (w 0x10f2208c5b50e62 0x10f220bc5990b4a 0xbba213c3210646 0xf345544437959a)))) (q (q (q (w 0x4015883a889f 0x1fa4015824288bb 0x1b0c1cf836088bf 0xd1c34d865a86c3) (w 0x2d8c523886d039a 0x5640aa8a628977 0x128e36984a282ab 0x552268c2c916dd)) (q (w 0x151427a415586a2 0xe1a0acc15902a6 0x292a281c4af0962 0xae412e450588f6) (w 0x16c4419425d8f22 0x14a646087148a23 0x5560aa83bf14d1 0x21dc0fb85c30c99))) (q (q (w 0x6fc27185e11286 0x1c9c392889b1186 0x1acc19384d90b66 0x1c0423183730842) (w 0x1e6c24385030ed6 0x1bf42ab83a70806 0x44005801502aa 0x122c29e8b468a07)) (q (w 0x1ff426185790d66 0x1b7c389851d01de 0x6343c683d30c6e 0x64398872f0e5a) (w 0x25dc2dc8a71016e 0x155c281843f01ca 0xd2c0aa86fd0ad6 0x1e6c0e0856f074e))))))) (q (q (q (q (q (q (w 0xc4437289710f6a 0x55600880150016 0xa8451c87cb0e29 0x2ec2a886030bb2) (w 0x17245a583730eaa 0x25c40aa838708f2 0x12dc0e081bb0ade 0x2c41983110dca)) (q (w 0xd1a0aac011002a 0x1ad427e41c1879e 0x2b343d0450389fe 0x54005883302aa) (w 0x1e320aac7c30022 0x14643d645338a4a 0x96413f825c8a83 0x17c11289de84bb))) (q (q (w 0x540aa825d0d9e 0x55429980110016 0x27ec2e345458f86 0x146435980cb048e) (w 0x2c00a85450e2a 0x19aa065c1550022 0x151612386670e22 0x58c2a282470e6d)) (q (w 0x1bf429286ab0a82 0x5412e87150a1e 0x1f0c12ec0110016 0x14ca2a0c0cb02aa) (w 0x7120aac155044a 0x2b844d081890e12 0x9e40798043068a 0x1a2445186310dbe)))) (q (q (q (w 0x1e6c17586810d0a 0x32c16481550f6a 0x2c00a85410d9e 0xebc0d140438022) (w 0x61c3e1825d00be 0x1c540b1850f0dfa 0x4400586ab04fe 0x1f0a065c525002a)) (q (w 0x10c3d480cb06c2 0x4400580150d66 0x5560a08a528197 0x32a12ec2d908e1) (w 0xe5c26740cb8a32 0x2c06c8798868b 0x17b428c856f002a 0x14ce02187a90f86))) (q (q (w 0x11f45ae80ff03d5 0x3fc132853281ff 0x6ec2b785190f32 0x1ea43e185ed06c2) (w 0x277436745338086 0x1c5429987a10196 0x150600a800b0022 0x9b41508a0705c9)) (q (w 0xb240c3822501b6 0x14cc2a082810d56 0x143c37e87c306c2 0x55c00a80cb0d9e) (w 0x1ea40a980110016 0xcdc07f40cb8086 0x6ec13680db0c36 0x54c0058157002a))))) (q (q (q (q (w 0x10c3d4856f1762 0x32c41983110dca 0x3fe00580150022 0x1ea407f80330f29) (w 0x20cc18886e50086 0x4400a800b0196 0x55c594826c81ff 0x44065883302a6)) (q (w 0x1b3c5d8800b002a 0x10c3d480ff0bea 0x5400880cb1066 0x11d426740ff8016) (w 0x55e1a8841282a7 0xbb207fc0ff0f85 0xb6413a41bb8452 0x20cc18887c285cb))) (q (q (w 0x4400a800b0196 0x1ea401987c28623 0x2c18886e50086 0x1b3a021c011002a) (w 0x20cc07f87151756 0x4400a800b0196 0xfbc50640438086 0x5fc28386fc8197)) (q (w 0x9e42aa855701ff 0x10c190832516de 0xd9424387a68623 0x155407f4361887a) (w 0xc9448789bd1286 0x1a0446180430642 0x109a07fc2c905d6 0x89407f8413890e)))) (q (q (q (w 0x1aaa07fc5ab0086 0x144407fc0ff0a4a 0xbac11084108a23 0xb2428887310d16) (w 0x3fc41983150d52 0x144646d894281ff 0x183a299cacd0d99 0x1932060c0c1019a)) (q (w 0x1acc2bc8b0b0762 0xc541b2851d078e 0x155c0218321063e 0x18dc4ac871313e6) (w 0x1cc4392872d0d56 0x1b52066c5b9016e 0x122c3de83f187e2 0x2a641918321019a))) (q (q (w 0xde41c1837f01fe 0x20cc16b82d10086 0x3362d686fd0b56 0x147435983ad0c99) (w 0x7022a0c6ab062a 0x15042bc886d079a 0x1c4c01984fd0f7a 0x1b542c385c30dbe)) (q (w 0x28a4397872d031a 0x230c2d981bf045e 0x2a6421583150d52 0x20cc16b82d101fe) (w 0x16b437e85570b56 0xde41bf8383019a 0x16e439289590086 0x1aaa066c5ab1066)))))) (q (q (q (q (q (w 0x1acc419851305f6 0x1aaa0e0c50f0a12 0x1c5421580030a26 0x1ef20e0c5090382) (w 0xdfc19181c102ae 0x70602183790706 0x20ca17dc27f145d 0xc8c19082fb07e2)) (q (w 0xe0c1bf80ff1532 0xfc22a9c04306f2 0x3fc54c83230642 0x10c1bc838306fe) (w 0x12440e9894a87e3 0x15e42bf8449072a 0x1b7c3898bdb133e 0x155c2dc872f0e5a))) (q (q (w 0x24c439a41d387a6 0x1dac101801903a6 0xc54354827d05b2 0x70437e80ff1532) (w 0xde41bf85530f7a 0x24c22acc0430706 0xdfc07f8a9904fe 0x1596021838306f2)) (q (w 0x1aac2b280b71065 0x15660e086fd0ab2 0x2abc13e80b70d55 0x6415c85cb0acb) (w 0x15bc2d781d30bfe 0x3fc54c83150d52 0x1ef40e086fd057e 0xe0c1bc837f0aa6)))) (q (q (q (w 0xb643b585590086 0x6b428c882e8ae3 0x10f422181350612 0xac413382b104fe) (w 0x1cd413f85ef0b9a 0xc8419285a70ae2 0xafc07f8a990646 0xe0c1bc837f019a)) (q (w 0xb643b585590086 0x2a642f786d4826b 0xe0c1bc837f01fe 0x62158c5590086) (w 0x17fc0e982b90aca 0x4d412882b11066 0x15bc2ac82d90ed6 0x3fc54c83150d52))) (q (q (w 0x1ef40e086fd057e 0xe0c1bc837f0aa6 0x1a6c28140198086 0x109a0e9c6a5026b) (w 0x492158c043019a 0x1aac2a084bb0a3a 0x170c27e8049016e 0x28a40fb85870522)) (q (w 0x1ef41588487037e 0x230c36f871307e2 0x1cbc396889b12b2 0x1aa42d987270e4a) (w 0x10c1bc837f0706 0x70437e85570856 0x4942928734824b 0x10c1bc838306fe))))) (q (q (q (q (w 0x19ec37a852e824b 0x109c24381bf8cee 0x494355818713de 0x1c540e086fd019a) (w 0x2c7a00cc0430032 0x1b542e085070386 0x179c2f286fd0aaa 0xc8c19083251286)) (q (w 0x9fc29440cd8086 0x49458f86d4824b 0x2a6406687450cf6 0xdfc2d5801901fe) (w 0x104c021838306f2 0x1b52066c0430b56 0xdfc07f8a990572 0x49602183790706))) (q (q (w 0xdfc07f80331531 0x1b5402183790706 0x16b45bb83108383 0x642f185570dfa) (w 0x2d8a0e1c0cd1066 0x48c359815b0c9a 0x61c355827d0e0a 0x16b413986fd0316)) (q (w 0x3fc54c83150622 0x256c18286d5024a 0x19ec2e2858b0032 0x16d4393889b0e62) (w 0xde40e087bd0386 0x20cc021838306fe 0x19ec4934125819a 0x16e439288c30e62)))) (q (q (q (w 0x642d686fd0aae 0x262a0e0c0cd1066 0x1bf42aa850702fe 0x4944a185e70e2a) (w 0x1cc4392867b1186 0xc8419284870b72 0x6406688330382 0xc840e0843d0086)) (q (w 0xd8200cc0430646 0x18dc36f80f300b2 0x362092c7310e5e 0xc3407740d984b2) (w 0x1b0405d84630f7a 0x1b541e184250842 0x641b58323063e 0x10c1bc837f0706))) (q (q (w 0x70625480548033 0x2620e1c4a500a9 0x24143cc409980ce 0x16741ce8af484e7) (w 0xac62118429117e 0x27ba0d3c9b3034d 0xec01b4305830e 0x16b41ab8a30806f)) (q (w 0xc4623d8bdc861b 0xd218ac40715c9 0x129422b403583ca 0x101c06a8422864b) (w 0xd86590819e86af 0xfc6553834b0019 0x1b42209cb611575 0xee43f744298592)))))))) (q (q (q (q (q (q (q (w 0x146428787c50fda 0x1fd42d58b1f0506 0x21821dcc7f90a3e 0x230c28787ef093a) (w 0xb24175868112b2 0x12ee28f87f5044a 0x18ac38485c31451 0x74a27ec6990d36)) (q (w 0x196a0e9ca9d075a 0x14943e24135826a 0x9ec20944bb8976 0x2aec37c867b030e) (w 0x1be433d891c84f7 0x57c35e44139576 0x28a4245892f0a0f 0xb44209858b0ac2))) (q (q (w 0x1d04227827b05ae 0x256437a889b0e1a 0x127426c8abb0de2 0x143c3e287ed0fde) (w 0x1f8458f82830a32 0x16ac3f887e30976 0x1034121851f0fea 0xee423544138ff2)) (q (w 0x60c326446b8ff2 0x1c4c536868d0af6 0x126425089591186 0xbac48786810d0e) (w 0xa120c1c225059a 0x1fac4e3852508d6 0x103412185ab0826 0xfc422142438ff2)))) (q (q (q (w 0x100c4b889ff095e 0x11ae1028b8a8827 0x253c1b480e1019a 0xee43fa876f0826) (w 0x1e442d584030a3e 0x33612187e70ff2 0x61c5cd81bf1045 0x1fac2478455037f)) (q (w 0x1f1428787ef063a 0xa1406687e90ff2 0xc74039876e863b 0xc7614280cd0fd2) (w 0x1d0459e85071295 0xb5c16883a7089e 0x814373870d0dea 0x8bc26c89f10da2))) (q (q (w 0x61c24787ed0eaa 0x14643fa849d15f2 0x147c2ca85970fd2 0x1f8c2f78b1f019a) (w 0x1b0c3f587c50fe2 0xc7428787ef0ff2 0x9ea066c2430fce 0x127428c87ed0592)) (q (w 0x1fbc06687e10a3e 0x28aa066c7c50a1e 0x14940664243876a 0x38c0708426819b) (w 0x1bcc4c4419d833a 0x4fc529431d8cf6 0xee616c8bb6876b 0x2d8a138c4f904e1))))) (q (q (q (q (w 0x73629f8a47039a 0x104e36b88c31451 0xd041a88b0b0fdd 0x115612681de884f) (w 0x12ee0b2856d0201 0x164455c81850dd1 0x1136113844c8a0f 0x178c3a2831d0e7d)) (q (w 0x121c2478a1c863b 0x14be27e85028a53 0x1de1188a8500ed 0x2b422084590b4d) (w 0x2cc2d340ad8152 0x116656687e68463 0xa3a2a0c5ab021d 0x3343fb828f85b2))) (q (q (w 0x3341b887f68aa7 0x12c438d45598192 0x261410f4561895e 0x3343fb845f0fd6) (w 0x15b607087148acb 0x127203bc5f300ed 0xe643fb45718a12 0x14743e28571019a)) (q (w 0xe6628b85090fde 0xb242b8c8b70e65 0x15ce53788a31186 0x109a2bac0cd0fee) (w 0xe643f6845f15f6 0x24f2213c0cd0fee 0x15bc2ba849d0592 0x11622bac0cd0fee)))) (q (q (q (w 0x1fdc2bec45f0806 0x25c422c4593819a 0x116606687f708be 0x117c22c845b00e9) (w 0x15d43f080cd0fee 0xa3e249828e80eb 0x4920e9c46503a5 0x23743f34125866a)) (q (w 0x116e2498552866b 0x238a232c0750fd6 0x121c3f78a290b12 0x164c22f843f11f6) (w 0x230c39388f1084e 0x1d43f585b30e4a 0x74a2bac0cd0fee 0x1f8c3f7849d09b2))) (q (q (w 0x25642b7842b0fe2 0x16cc39786df0e4a 0xe643f680750fd6 0x165e06687f708be) (w 0x16b421e81250ac1 0x38c07080190b2e 0x1dbc2c9845f0aea 0x1fac2d9842708ca)) (q (w 0x49606687f700ea 0x14bc00c83a708d5 0x127407084d9089e 0x29a421f89b10fde) (w 0x4943f389710ac2 0x1cb44ac88c30e26 0x1dbc21385b30e4a 0x10ac3f887e308ca)))))) (q (q (q (q (q (w 0x15bc1cc87ed08be 0x1fdc03a87eb0b26 0x2f242654075819a 0x1fd43f5898507da) (w 0xe44af412580ea 0x100c4b8842107e2 0x117c1a987910fce 0x372213c0cd0fee)) (q (w 0x1f9a232c427081a 0x11945a5849d939a 0x119606687f708be 0x18dc23282050939) (w 0xd2c24385b30e62 0x81606687f708be 0x1f9c23184271695 0x1b7c213c60d097e))) (q (q (w 0xd2c09285b10e5e 0x119606687f708be 0x12ac4b883350fd5 0x117c10284650ac2) (w 0x1dba102c0cd0fee 0xcd624382050aa6 0x1cbc36f8493084d 0xd2c19a81250b62)) (q (w 0x1dbc06687f708be 0x15643f34125840a 0x1c6c1d287eb08fa 0x1d44c2856508b2) (w 0x3343fb845f0fd6 0x10fc4d8856c840b 0x812213c4af066b 0x116606687f711ba)))) (q (q (q (w 0x11643f3840308d5 0x116606687f708be 0x1c6c4b8860d0fcd 0x154c3b78459084e) (w 0x1cbc36f812508be 0x3343fb82050b62 0x2aec0c388f8884f 0x16b429187ef0f8a)) (q (w 0x1fb420484598a52 0x1cc433d80750fea 0xe642d8872512b2 0x117c0928205084e) (w 0x1272213c0cd0fee 0x18dc213871b12e2 0x1fdc22f85b10e62 0x116422f4427819a))) (q (q (w 0x1d43fa81250fda 0x1c944ac87310cf6 0x1fdc1cc82050b6e 0x2e7419a4399819a) (w 0x12fc23189cd0fce 0x1cc431b83db024a 0x109c2d8872f0dbe 0x1fdc22f80750fea)) (q (w 0x1d61cc8205019a 0x1d43b7845b0409 0x12c4147876e80eb 0x3343fb845f00ea) (w 0x1fdc2be8427040a 0x7a403d4075819a 0x1d603a87f8824b 0x16f427480a90641))))) (q (q (q (q (w 0x17f418841e98a82 0x108401c8460840b 0x2eb40e782ea8073 0x1cc434582c90822) (w 0x7a45a543118b72 0x26620f4c4031716 0x1b8c30f80d312e6 0x2c2a069c6d911e2)) (q (w 0xcb20b6c16d142a 0x145c3dd43218042 0x64370432d8086 0x10e02187ba866b) (w 0xe663e680010f9d 0x215a1edca731511 0x2cda213c8470002 0xfa222cc47508f6))) (q (q (w 0x153c11143e98286 0x11d423d87348447 0x5660ac804288b7 0x214a22fc47d1299) (w 0x11ec556446588fa 0x40e16e810288d7 0x32a0e1c4090385 0x17b413940cb827e)) (q (w 0x6962f981a484e7 0x67200dc3e10035 0x91c200419d8b5a 0x3a62fe80e885bb) (w 0xcd21f0c3df0789 0x1b1c0ce4401801a 0x67659a81550956 0x1514010801d1469)))) (q (q (q (w 0x61c1d789830346 0x760b184d9048e 0x8616486910e65 0xd16255834514a5) (w 0x1026000802b107d 0x12763ef802b0f99 0x1f7a0a9c4a702a5 0x1d042b844a78a4a)) (q (w 0xb2437c86f50cf6 0x16243a5873289d3 0x7f2294c2c90b22 0x2d6c0ef452f8452) (w 0x21ca0efc2250202 0x155c13d85458a32 0x147c287888d10fa 0x21f22a7c2c9094e))) (q (q (w 0x1bd416e45538a1e 0x9dc0d1867700be 0x33216ec163075e 0x1bbc4f845599112) (w 0x223453e887300c2 0x288407485190ece 0x235c12380cd04fe 0x272413b82bf0f12)) (q (w 0x234c40887c304f2 0x129c0c384b70a9e 0x22344f88872819b 0x1bd4253851f0a32) (w 0x3362a980cd0cee 0x29457082910cf9 0x19143048605049a 0x2d1401181d702d6))))))) (q (q (q (q (q (q (w 0x8e44d84d9169a 0x296202847516b1 0x33444783410745 0xe8c44740e990b2) (w 0x19342bc416b819a 0x20d42ab82d103af 0x93427d81d68523 0x20d4148827504f2)) (q (w 0x1cb438987310cf6 0x1364446855b088e 0x223c2db872512b2 0xf1c57983ed019a) (w 0x75e0b5834310e6 0x9e429c81ff0cb9 0x61c55d815f085a 0xc9c3ef84e70a02))) (q (q (w 0x182c02c83650a46 0x20d44438371167e 0x19ec199887309b2 0x2564393889b0e62) (w 0x33444785b70e4a 0x8a0b5c1d702d6 0xd941938527032e 0xdc459f8ba300b2)) (q (w 0x1cc433d872709ee 0xccc41a88870b6e 0x5ac446855b03ae 0x1c944ac887309b2) (w 0x8e066888f0b6e 0x1f7c0b5c0b71119 0x3a4011851d0a2e 0x8e42c80cd111e)))) (q (q (q (w 0x123c074c4fb11fd 0x228446181d78746 0x1c920ffc5b70e4a 0x7fe0ff85b70796) (w 0xa465e880cd17a5 0x7120dfc48f037d 0xcce4d086111732 0x2d21e5c5b9111d)) (q (w 0x101c30980b5820a 0x10b62368848820b 0x2eba188c0310621 0x185449c44a789b2) (w 0x2ae43cb80ee8a03 0x228c45083848a73 0x306060865c870b 0x299a2a7c4070295))) (q (q (w 0x23e449f41ed83da 0x154e398867b0e4a 0x8e22b0c38707e1 0x8f415c8077105e) (w 0x11dc23f836a80ef 0x159615c80748473 0x10ac01181ff10cd 0x7fe015887d0056)) (q (w 0x15b62db855314e1 0x2bda0ffc51303fd 0x232436a457581aa 0x12122bec5a504a6) (w 0xd041b2839715e6 0x16cc39288a10866 0xfd4201845310b2 0x13941c98538872f))))) (q (q (q (q (w 0xe5c212439389ce 0x15f4135802f0076 0xd9c36a403b8aea 0x15f40f1403b8076) (w 0x4a01dc03b0aea 0x1a3a0e0c1c30382 0xdc444680bb0a2e 0x21f42cc8007016e)) (q (w 0x70e01d87df0b5a 0x70c0e08b2900fd 0x1d220e1c4030076 0x219c00181e39652) (w 0x70e3ef842b0386 0xe4a135caff10cd 0x9142c682770336 0x226c450868f00b6))) (q (q (w 0x2ec05e867b0c6e 0x1cc4393872500be 0x21cc2d98b3f06e2 0x219c135887d0a12) (w 0x2741eb405b8fbe 0x2bf43c480850132 0x1d9c0a183ef06ca 0x18dc079805900c2)) (q (w 0x21f41aa85b30e62 0x216402d87df0046 0x103401d80070386 0x9601285008047) (w 0xee21587490005 0x171412682d10529 0xac566883c80b7 0x2662f88960810b)))) (q (q (q (w 0x2e5424788bd0539 0x70e5248a28813b 0x2712135c24f08a9 0x2c7c15c85ef09e2) (w 0x21641488848852b 0xae403b831286ab 0x9fc14a888c80ef 0xc4e27d8aee852b)) (q (w 0xa5603a851f0529 0x68c4e980610455 0x1894329828d03b2 0x61c24b801d075e) (w 0x58c43f82e3048e 0x143c43c41a38fb6 0x146443785250346 0x414841a3852a))) (q (q (w 0x8ae0c382dc83b3 0x2eca0d1c51f0345 0x219a146c2470ca6 0xa46425883b0002) (w 0x20fa14ac59113b5 0x20f412380510456 0xb7612c87cd1072 0x263a1c9c6210ccd)) (q (w 0xe5e2478b090b12 0xebe42280011119 0x2992115c2470455 0x87c23e8971074a) (w 0x75c49f44338bea 0x75e46188a1091e 0x158c0c581f50401 0x222a0fac2d703f2)))))) (q (q (q (q (q (w 0x3dc53241f99746 0x211207bc21f03de 0x7e2100c02b0002 0x2b3442241f98346) (w 0x806100888c88a7 0x12160d184559116 0x223415c85f501ed 0x7e403a848510aa)) (q (w 0x806100885481ef 0x1cc42a84331119 0x3dc22981410f0a 0x222a07bc1a31116) (w 0x2232100c1a30402 0x12c42578a6512e2 0x1d408983351362 0x38415c81048867))) (q (q (w 0x1d421980d51266 0x3dc0fc820108a6 0xcba082c1a31116 0x2ae40d084c507f6) (w 0x11b406489cb0c0e 0x1c9c47887310c6e 0x137c2da872f0dbe 0x41413e87db0006)) (q (w 0x7e403a81a31116 0x80421580f710c6 0x2b4c0ed8814865f 0x354231833506a6) (w 0xec19b83730176 0xc19788450226 0x10ac082827d0fb6 0x218c10081f900ea)))) (q (q (q (w 0xee0d1888b01ee 0x218c01d828f0f09 0xee0d1888b01ee 0x3de1a584a90789) (w 0x416269845109a9 0x8a0edc23f07ad 0x8e42c835503fe 0x213a0fcc02d06fd)) (q (w 0x117442541ff8812 0x216042884c8403 0x87a11fc2b705d9 0x33443342b78bda) (w 0xcbe000884a85db 0x1d21e2c8cf097d 0xb0c47b40038006 0x9b2124c2490546))) (q (q (w 0x9da136c25301aa 0x122419e41998332 0x179c4bd88cc8547 0xb0e164843d090e) (w 0x9e2197c32f1075 0x9ae018827504d6 0x4c00b80ff0785 0x3fe23f847d001a)) (q (w 0xcf624982d9131d 0x160427283cd0601 0x242c442864d0b0e 0x230c44d871312b6) (w 0x1a1c296855f0aba 0xbac48786810d06 0xc0616482250062 0x6421e1c8b913e9))))) (q (q (q (q (w 0x6461f283d913aa 0xe5a1ebc00d0d75 0xdc58c43978592 0x1002204cb0501ae) (w 0x14fc50c44018026 0x9ac46282750336 0x5c20044339412 0x1ffc00088008803)) (q (w 0xf5e00983d6890b 0x1226244846716c9 0x1a043168a4501dd 0x2ae45b980ee89cf) (w 0x120420044f18062 0x117c26a450188f2 0x6e0a183e90036 0x14e63a2867b0f39))) (q (q (w 0xc7a1a2c1410689 0x10845c584610156 0x15f61f284008ac7 0x164656a889517b5) (w 0x2332140c28100e9 0x4c21fbc2c907ee 0x59c11b45938bda 0x67a0b3c2210a7e)) (q (w 0x129459b419f8b86 0x11e401c8422846f 0x9fc03a45978b92 0x166e029819484ff) (w 0x54c10284ad166d 0xb16171876d058a 0x265c26781d10fbd 0x1f7a0e8c5fb0282)))) (q (q (q (w 0x7460e884ab0732 0x7440a98505166d 0x54e2fd8141132e 0x240423584030969) (w 0x7460a985fb166e 0xb5403a85391285 0x1f5424382d90fbe 0x17ec28f87db0a1e)) (q (w 0x1f7a235c1530eda 0x11ac26584ad88fa 0xeca235c3d90bf6 0x22ca25ac5ab0806) (w 0x2943ef837b86f6 0x147c235845903a2 0x22a42ac41d18bf6 0x1f7c1cc85ab05b2))) (q (q (w 0x1f340a9876d0bf6 0x1b8c0e9415383a2 0x155c316863712b2 0x1f24215877503a3) (w 0x54c3e887db0fae 0x1f7c2f782d500ea 0x1f543e984d90a3e 0x11e41bd41d38a1e)) (q (w 0x141629c8b0288d7 0x155c28283690ed9 0x100c4b8846b166e 0x143c3ea81d30f9a) (w 0x54c3e8851f0fb6 0x17bc2d582d500ea 0xdea0e9c5190fbe 0x7aa1bdca11066e))))))))) (q (q (q (q (q (q (q (q (w 0xdec59b8331150e 0xb5403a851f0a02 0x1f7c0e983990bde 0x28a4567874486f7) (w 0x123c28c87550b82 0x2ec3ed850f0faa 0xd82158c7df0562 0x113c4a54361891e)) (q (w 0xac423183608a73 0x1f4428f87db0aae 0x143c3ea85ef02a6 0x1f7c0e987cf0732) (w 0x1d20a9c37b06ee 0x63406041d39056 0x1cc16240c18316 0x17f43e78acd0f9a))) (q (q (w 0x1f720c6c1530fba 0xb160a982b1959a 0xb143e682cf0fbd 0xdec11b8ba086f7) (w 0x17f416287cd08b2 0x12b43e64237831a 0x17f411b83a5058a 0x28b403a418d831a)) (q (w 0x1f3c49b85d71696 0x1f7c24e85c10432 0x1f742b782e30bca 0x1cc430f87cd02a6) (w 0x118c16c87251186 0x12fc0c687d10926 0x1f742dc872f0dbe 0x6343e8849302a6)))) (q (q (q (w 0x1f74566849c8433 0x384355423782a6 0x44c4d8837b887e 0xe6456687cc8733) (w 0x8dc3e784b10696 0x8de0a987dd0eda 0x8dc1cccba300e9 0x1f4414781530fba)) (q (w 0x8de0a987dd031a 0x1f4424988dd0431 0x6360a987dd031a 0x172425789b10ac5) (w 0x100c4b88b4b166e 0x1f7c24e88b50f9e 0xb1410cc7cd0f1a 0x1f7411b818d0eda))) (q (q (w 0x9c4538418d82a6 0x155c51483a3031e 0x2cda0c7c8c312b2 0x11f42fa83a5043e) (w 0x1f7424e87cf12e2 0x8de3ef840d02a6 0x1db411b828f0fa1 0x54c3ee840d0432)) (q (w 0xa3c51f876c8433 0x54c3ee849d0f9e 0x9c611b87d1081a 0x8641388b2b0731) (w 0x1f7424e87cf1696 0x10fa10cc40d02a6 0x121c1bd42c581c2 0x2c3c25f86eb0eda))))) (q (q (q (q (w 0xf1c1e986df0e9a 0x1f6c2dc88150e5e 0x118c11b87d1031a 0x12743e788b50696) (w 0x86420681530fba 0x86445a82710fbe 0x2a4c272418d8fbe 0x1f5c18842198a7e)) (q (w 0xd1a11bc18d0f8e 0x6dc45a8699074e 0x8663eb82190fbe 0x19c410c85190fa5) (w 0x9e402484f90316 0x1b9c38687450cf6 0xb244a285291286 0x1504243842b0f8e))) (q (q (w 0x143c3ea8557031a 0x8661a082370fba 0x138c4878b5f152d 0x1364174876d0fa2) (w 0x1f4c321894f0382 0x1d1459583270662 0x1d45a5842106e6 0x8644a186810dce)) (q (w 0xb2445c89450586 0x15043ea84870aae 0x8dc3ee850f0b56 0x100c0c687c70682) (w 0x19ec46185708433 0x9c616487310e4a 0x1f5204cc3e70131 0x2cda161c50f011e)))) (q (q (q (w 0x94c03a437b8962 0x221c015884084a7 0xf9e0c3856c8733 0x1f340c385531575) (w 0x20f45c7807504c2 0x1cc431b87a10a2e 0x75c10085f512b2 0x1ddc21585b90e4a)) (q (w 0x63a0ebc00100e6 0x29845b788ff0bba 0x230c45081d7108a 0x441f85b90e4a) (w 0x134427d8552831f 0x1c94461818f090a 0x20fc21585b90746 0x17c0ef418f8002))) (q (q (w 0xc64422883d0f9a 0x1424289824d0092 0x9d413c8ae10a1a 0x204c1648945070a) (w 0x1cc432a867b1082 0x17e2dc87251186 0x5963db81650d79 0x12540ebc58f049a)) (q (w 0x9d45708b6f0936 0x226c398867b12ce 0x16e439288c30e4e 0x3420efc1850302) (w 0x26d44a040d18936 0xc3c108810101a2 0x19540ef82bf05a2 0x1c9446188a10e62)))))) (q (q (q (q (q (w 0x6042dc872d0e26 0x1c5c06841df830a 0x10d415f82d101a3 0x22840c081df09e6) (w 0x16e439687130e4a 0xafc16b80d083bf 0x9dc13c8823049a 0x19ec2fa814103be)) (q (w 0x1c4c39288a10e62 0x592068c5b90e5a 0x1242c681fb05ae 0x24fc4da88ff110a) (w 0xa8c21a8a5d12ce 0x20f4068832f091e 0x1cc3bb88130856 0x2284393889b0002))) (q (q (w 0x14242dc87251186 0x17c21b82b90f9a 0x63c028842b0002 0x144286884480a3) (w 0x146000818f0a26 0x1d202fc16f00e9 0x9a403a407384ce 0x506137807481a3)) (q (w 0x1d206ac0d500e9 0x35c03a416f84ca 0x63e13e807481af 0x1d20b8c17100e9) (w 0x5cc03a41df84a2 0x5d60ba807482e7 0xa120bbc17700e9 0xad403a425184b2)))) (q (q (q (w 0x996417807484c3 0x1d2133c9c500e9 0x2d3c03a426986ce 0x9f6595807484df) (w 0x1d2101c20300e9 0x107403a4285926e 0x44e08980748547 0x37215aca7900e9)) (q (w 0x48c03a40dd84b2 0xae631e80748247 0x1d2187c2591589 0x245403a431994b2) (w 0xb5616a8074865f 0x1d21b3c88100e9 0xb0403a43859486 0xcee12c833a8583))) (q (q (w 0x1d21d1ca8300e9 0x964550437d86fa 0xd5e1ab8074883b 0x1d217dc2fb00e9) (w 0x24cc03a4315862a 0x96612c88fc886f 0x1d203bc07700e9 0x9b403a40238046)) (q (w 0x11662ba807484db 0x215a03ac40900e9 0x143c41f440986e2 0x3242044485908e) (w 0x12761138ae28813 0x102641c85af0811 0x12b626c85570a05 0x24a4268c5191099))))) (q (q (q (q (w 0x9fc272c0c7048e 0x13fa27cc2830f9e 0x13e227dc4150b1a 0x91c13b8673128e) (w 0xa0c3e7818704fe 0x134227cc50f109e 0x20e429287cf0656 0x213c42c86c3018e)) (q (w 0x1392268c4f90a1e 0x213c12381870726 0x14943e743938a1e 0x85c4b543938726) (w 0x261c3ee42178316 0x14fe1ec857c89cb 0xa1a2a0c91313cd 0x35c01e842509b6))) (q (q (w 0xf618a883302ee 0x5de1e383d312e9 0xf3a143c5230fb9 0x4b4256844f01fa) (w 0x1d0432186f30e26 0x250c2ab87450e7e 0xa1c445851310f6 0x20c444180030fba)) (q (w 0xa1e1d382d910e2 0xabc020807d00c5 0x283c12f80eb025e 0x251c31a86411252) (w 0x244339867901f2 0xa1c12380c70f3a 0x220c3c386a705b2 0x21c425b84871062)))) (q (q (q (w 0x2c1a020c8570e92 0x215c201804100fe 0x18e25e88568083 0x21ec31688a3176d) (w 0x1ebc025812b01d6 0x1f602c87bf06fe 0x1f406a88ab0f39 0xd9416c8059005a)) (q (w 0x1cd41f887870776 0x2ec20f8063160e 0x18e22888570f7e 0x17f41f440418082) (w 0x1fe05e889c80fb 0x1002095c4031201 0x21f2097c3b70ade 0x100c0e08a330b2e))) (q (q (w 0xa1e59a84a50f62 0x2ea427184a10c99 0x162c2c7824d12ba 0x19ec44d88c304ea) (w 0x16cc39887270e4a 0xede16c886910f2 0x2c414480d904c9 0x2e8426685fd1162)) (q (w 0x10fc1db83ed0a46 0x2ac08883530efe 0x108c23083270ac6 0xa1c2ca8b8b0842) (w 0x12943d881e910f6 0xdcc2018447166a 0xcc43e40ab8062 0x15542d98271100e))))))) (q (q (q (q (q (q (w 0x2a437e804f01ee 0xd2c43d8b9d0846 0x12d422283d9061a 0x2ac09740b18806) (w 0x2ae20189010162 0x27fc058cb8b0839 0x5401c8016825f 0x107406c8445087e)) (q (w 0x4ac20185951716 0x121c201812f0073 0x17c422c412f8222 0xd5c132c3351742) (w 0x121c088812f0226 0x49401a8072825f 0x13c14485830136 0x1342cc843f0a46))) (q (q (w 0x17f41f681c106a6 0x17c40a28459006b 0x147c5d084cd0bfa 0x4bc243812b07da) (w 0x49620184210226 0x12b434e82a912d9 0x155c26c84e90ab6 0x203c019888e850f)) (q (w 0x1e1c25082d9050e 0x10ac44188711116 0x256434c84ac850f 0x14ac29e87250c56) (w 0x12641dbc4a70b66 0x21cc3c483cf8942 0x111e21580330076 0x21bc228c5570ae5)))) (q (q (q (w 0x176444644bd900a 0xedc40687e50542 0x14ec250849905b2 0x155c13843b7894e) (w 0x16cc1db87710f0a 0xc42158447097a 0xa1c2438335020e 0xc9c092804303d2)) (q (w 0x100c089842106ae 0x121c05d80ab06e6 0x2a40724125825e 0x49412c803913fe) (w 0x110a092c487025e 0x70407283250ac2 0x1294230412f8766 0xc7c22281c7070e))) (q (q (w 0x396097859501ca 0xd4c2228a6b0025 0x17f401a81448383 0x4ac1f68ba1099a) (w 0xd620184211716 0x180426581e7099d 0x236c20785e6838f 0xec2ab81e7911e)) (q (w 0xa5c39c85d9038e 0x79a084c109037a 0x81c04481450066 0x3dc2aa856b0372) (w 0x1184200853f1772 0x12c02780350212 0x36407281c10876 0x16542d58b8b0842))))) (q (q (q (q (w 0x13dc1b98403025e 0xd6092812b0156 0x5c252803908ad 0x3c1ab80a9088a) (w 0x2e2c13240ab8256 0x12ac08884030072 0x116201cc0ab006a 0x44409581130f46)) (q (w 0x12ac08784030766 0x3945c580d881cb 0x100c05580350072 0x1f7a01ac4030846) (w 0xe6439822b0a46 0x12d4055c47d111d 0xd423d8475002e 0x1d1c03089b681cb))) (q (q (w 0x9b40ad82410efa 0x1f40c384d305fa 0x9a4144818d0bfa 0x109419380390a46) (w 0xf64254840301c2 0x2a43a480e5096a 0x11ec23a8017088a 0x11f443e803508fa)) (q (w 0x11ec23a8017061a 0x250a01cc403006a 0x1e2444682d9079e 0x230c193803110e6) (w 0x21f444785b30e4a 0x3843a484250072 0x12d4222830d0152 0x11f4201842b002e)))) (q (q (q (w 0xe601a847b08ea 0x1f61b2804d03f1 0x38620183371786 0x203203ec41f00f9) (w 0xf3c28840e58076 0x21cc3c4888d05b2 0x384018842b111e 0x100c21283270086)) (q (w 0xce419a811110fa 0x12a4186807d084a 0x100429f83f1096a 0x11d423e84030086) (w 0x38601c803508f6 0xc3401a847d10f9 0xb6413d41098806 0x148c43987890fbe))) (q (q (w 0x38428b803508fa 0x231c1bf41098212 0x1f61a5840300fa 0x44403e847d0f85) (w 0xe41f684a90212 0x1f2084c0e1006a 0x15541f0804f0f86 0xe401a847d0212)) (q (w 0xd2c254844507da 0x11d423d8a2501c2 0xfc201ac03508fa 0x55201cc47708fe) (w 0x212203ec3ed0bfa 0x1212070c83900a2 0xbfa084c83900a2 0x43e18684450816)))))) (q (q (q (q (q (w 0x20f424e816304dd 0x164017802d0f9a 0x26bc42285130a12 0x2cd400d87570a1a) (w 0x202017c3510bea 0x251c3208b7b055e 0x31c3ce86730cf2 0x44616c88131082)) (q (w 0xe6c0c7807106c9 0x2cc088856501a2 0x3c20587b311f6 0x132c243802f0066) (w 0x117c465838907ca 0x1ddc00d8757021e 0x1e840ce8351166a 0x42441f85ad0bea))) (q (q (w 0xee43bb401b890a 0xc41d807d0036 0x19ec28b805101c2 0x16d429187310f9a) (w 0x1694129812e805f 0x4c4200407d8b32 0x4e2059c1ef149a 0x1352070c94711e2)) (q (w 0x8200fca55003e 0x86164829d0b16 0x19dc18e86f50369 0x42616489950aae) (w 0x215a087c227060d 0x1d4a088c1a31746 0x2254077412587ba 0x101c20283d68257)))) (q (q (q (w 0x2bbc07480f0825f 0x230c450848f127e 0x3c61f3887c81d3 0x23fa092c0670249) (w 0x237a098c8a11186 0x8544d5413987a6 0x19640b08b5704c6 0xb2c1e484670c22)) (q (w 0x123c4e784bf038a 0x22844a388831062 0x18dc37181890c5a 0x18bc44786ad10f6) (w 0x586063805901ea 0x28c0b0813901bd 0x31c02c802d01b2 0x153a09cc5171116))) (q (q (w 0x1b45ed833508c6 0x222c0c680df00d2 0x19fc0a541618a2e 0x150c2c0414b880e) (w 0x267c1138467091a 0x1d920cec3d317b6 0x26040a5819d1582 0x20c426f813902c2)) (q (w 0x6243198713128e 0x3d431786370dc6 0x145c44580c700b2 0x261c0dd80de8273) (w 0x1a2409c880f0556 0x16406380f50c6a 0x27da09cc5171116 0x8a43d7826d0542))))) (q (q (q (q (w 0x1f7406f806d02e6 0x52e02c85171116 0x47604b811d17b5 0x18c431386df15aa) (w 0x89434286870d12 0x18a45ed416187a6 0x46e1e9811f0236 0x18cc0908627012d)) (q (w 0x6ec08d80f50b22 0x25e11283d302c2 0x69a08dc1890665 0x203c112826d02b6) (w 0x68455c811a8243 0x1a1434486310dbe 0x28c09082a1130e 0x1d9403580671066))) (q (q (w 0x20c4407814b012e 0x145c44580591106 0xcdc18a40978272 0x89c08e40a38272) (w 0xcd4035876507a6 0x2ae431986270146 0x20c40c48333007e 0x145c44580591106)) (q (w 0x1644e080c5017a 0x93410e865e80d7 0x9dc4df837503e6 0x28e0c388e71386) (w 0x28c05ec50910f5 0x228c44188310912 0x18dc37181890c5a 0x222c02c806b01ea)))) (q (q (q (w 0x14740c6406b8a2e 0x223a035c09700d6 0x18c21f834b12a6 0x1d241b980a910ae) (w 0x132031c06b10ae 0xb403183350082 0x1ac42b874906e6 0x61c3b0404d8a2e)) (q (w 0x1ae1b6868680c7 0x21ec3b2822700c5 0x1ebc19a850900ce 0x16444580bb005a) (w 0x2b5c447402d8a2e 0x1344328337005a 0x101c360888e805b 0x1344328337005a))) (q (q (w 0x1360df80bc805b 0x14743ee85171116 0xb64249814c80c7 0x38c43d8787030e) (w 0x222c03188570a12 0x19e28e87dd0a2e 0x1d2408980d50669 0x13442b40978a2e)) (q (w 0x145c4458067012e 0x2422026c51d0fba 0x215c1b980970082 0xf2020c04d00c6) (w 0xd9423e845b069e 0xcdc28b80a50a7e 0xa8c447403d805a 0x219401e8b590b3a)))))))) (q (q (q (q (q (q (w 0xb24504403d8082 0x1f74020c225030e 0x222c284851d10f6 0xf601e880f0a2e) (w 0x1361bb825906b9 0x18e43285f5111d 0xaac112806b09c9 0x13d429d8063101e)) (q (w 0xef419a84cb006e 0x101c026812f069e 0x222c5ac83590b42 0x21ec1b28035007a) (w 0x14fc28e87dd0a12 0xb428b8865014a 0xde43280ab066e 0x3aa026c65f0389))) (q (q (w 0x184113857f157a 0x21ec3ee87650aae 0x142428e83c707ba 0x2ec4a9834b06ca) (w 0x222c19b874906e6 0xb6447802d0a2e 0x2284461848f0275 0x228424788fe80c7)) (q (w 0x2e3c01e40679186 0x18c01b406b8c5a 0x1ab443d85171116 0xb442b888f007a) (w 0x4fc266402d80d6 0x1ae257837a806f 0x1ac20085970879 0x147c57c8369129e)))) (q (q (q (w 0x1f742d584030f1a 0x45413e406b846e 0x8dc3ee81530f8e 0x5b45e187d2812f) (w 0x1f4410c8493012e 0x1f5428f80350fb6 0x100c0a987c70a1e 0x1ac3b682370fba)) (q (w 0xcdc09288b4812f 0x2b643e989e106e6 0x1f4410c855702da 0x1f5428f80350fb6) (w 0x1db40a987c70a1e 0x25c02a848700d6 0x100c11b87dd0b56 0x17dc5d040558fbe))) (q (q (w 0x132a035c2370fba 0x11f42c9806b0a7e 0x8dc3ee80cd0bda 0x15416187ce80d7) (w 0x8dc3ee81530f8e 0x1ae03580558fa2 0x8dc04bc5190fb9 0x27841b1809a8147)) (q (w 0x2cdc2ab890f0782 0xb2439c876903c2 0x5bc2ed81eb0736 0x9cc235853f04a2) (w 0x1f5436185ed08fa 0x121c0a987c70a1e 0x8dc3ee856f00d6 0x1f6a02ac0550146))))) (q (q (q (q (w 0x8dc3ee80550a3e 0x13f41a340558fbe 0x15415887cc80d7 0x161c34c85028147) (w 0x2a634685e3036e 0x25a055c5f11741 0x25e02a87cd159a 0x2f602a81d90f99)) (q (w 0x17042c38b1d0bb1 0x156c34e82a881c7 0xe9c2748021095a 0x155c26c84cb01fe) (w 0x1b74121812c81eb 0x8840b683890c86 0x1db459b818b0e8a 0x12a42148943121e))) (q (q (w 0x14fc07a84870956 0x155c3ef85ed056e 0x1f4c3e487d70592 0x1f6c28787d5012e) (w 0x54c3e380bd0f9e 0x3240e880ee81eb 0x136405e87c90fae 0x25c3e9850f0faa)) (q (w 0x1f4402a87cd0fb6 0x156051851f01ea 0x175204bc47701fd 0xb7c2a681751516) (w 0x2522051c56502b2 0x74c01940bd88fe 0x10e418c859f0f66 0x17d426384c90876)))) (q (q (q (w 0x131c21e40f58aca 0x17542ed85950b3a 0x55c004807081ff 0xd442ce82bb0096) (w 0x1e743ec8672822b 0x33c56988e110e2 0x15402c81150546 0xd44289801b06ca)) (q (w 0xb8c25b850f09ee 0x11fc1f2853b006a 0x29340a1839d0a96 0x254107401b8bea) (w 0xaec0e4859b0096 0xc0c17a85d70b96 0x17d4293839f05fa 0x3aa025c0430286))) (q (q (w 0x173c18582bf041a 0x102c21d823081d7 0x2e4159810c822b 0x45422185990bae) (w 0x102c06e80c701d6 0x3d415d82848173 0x6c40d780330172 0xd9402c804b00da)) (q (w 0x88c1a2821f006a 0xf9423f84cb073a 0xddc2b485f5149a 0x152c00d8ab70a8e) (w 0x2c3450a85e48097 0x2e6470887105b2 0x230c0e18aa50efd 0x1cc4392867b12b2)))))) (q (q (q (w 0x12dc2e080b90b66 0x394526854b068a 0x6c24382e30a8e 0x11fc265804b0682) (w 0x2e629285f507ca 0x230c3ce81c30efd 0x1cc4392867b12b2 0x185c58640dd8b66)) (q (w 0x238443882d904ea 0x2e4151824701ba 0x29341a284b70a4a 0xb8c2a380e50a96) (w 0xf9423f84cb090e 0x12c1a0801b0bea 0x1d744c080808173 0x251c270864110d6))) (q (q (w 0xb6413a86730cf2 0x1df2040c2470062 0x31c040877f092e 0xc0c17a820e8103) (w 0x65404083670572 0xd4c04a80b900aa 0x121c00d85690096 0x152c26581430086)) (w 0x11fc52682230a8e 0xddc1c483e5068a 0xdc53b0bea 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1026874047126208553),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(13,9335119978118208135361),(14,463926290983329833),(15,5192923331156999191128259740041336),(16,7382507580),(17,9298122889585092403252),(18,262470492258846274375257702421),(20,124521868339641412000743429),(21,139102516093015),(22,136354811519096),(23,76473450376138055299530804),(24,67),(25,9335065929423644672132),(26,15101255893),(27,8302034753246813479057),(28,9335065932723656384674),(29,16107708528),(30,1117018615964434484),(32,62129319714857),(33,1966243),(35,508963389520224297),(38,7139687986974379796684185186713644),(40,139102448984151),(42,1376296),(45,229252201406490),(47,95119098552372),(49,1860048775423991895),(51,227056533905495),(53,519970234150824897063535336663498814406662),(57,846777896962129972),(58,990909028358987828),(59,633901773564405265465680855092),(62,8302003219251382698036),(63,6308945939),(65,136352327442496),(66,1139536064412590180),(67,8892267488467496304775),(68,539804728798110070748749037703),(70,1157564208629350464),(71,56631359103041),(72,423372453188984858),(73,7139687986974379796684182502031364),(75,9335065932723051700289),(76,1139543211977195725),(78,436896996973330492),(81,633901773121696923445282201652),(82,125909182669013),(83,15384953880132746117139),(84,63477898173746689206588640032519995436),(85,1139543211977195740),(86,74357276821027540949966995),(88,8117526774611688202293),(89,77380587588825184741286048),(90,623989487504988896526536442003),(91,66528037625897),(94,9445872508951267483836),(95,1842008535035191302),(96,262474421304599456974683562005),(97,125909114601568),(101,1013430876867125393),(102,16913473761),(104,846777896961998900),(105,1589824000480477237),(106,117107988783156),(107,117107988668468),(108,81923415244853),(111,1116968032187777040),(112,15384998935372755279892),(113,107603732989098573951705156),(114,16107044928),(115,14362591383),(116,1860039978256760836),(120,1135033558055444521),(123,8781663607213365256334),(127,633901773380081956961507573921),(128,1333121018260430853),(129,9334921798841399500947),(130,1153045214363517088),(131,138003609215111),(132,508963387104206886),(135,4169459609949857718289),(136,963876430646263861),(137,118211795263540),(145,1112492474402897972),(146,113812608000135),(147,136351857418281),(149,2891796),(152,227056533880919),(154,59485184138905808780496886024922054700),(160,846777896022474804),(164,67132261031769992436841700808414363654),(167,1153060607592603709),(168,67077121941551),(170,9445746393866908999839),(174,175926222889001),(178,266401149532720835088236057217120055239665047167975430),(179,34156213151735781605679149),(181,1135039055613714473),(183,103916265185332),(184,92919806599220),(187,5030473384961714991453310915715153),(188,32038969482772916761436166),(189,1819512527936544812),(190,9335065929424517562561),(193,279807698139019523464284676127),(196,193521630584909),(199,106115288604724),(200,8302016733900568805522),(201,126455515512999),(204,1396143375564218405),(207,495449291633688667),(208,18790817797),(209,16711688304),(210,9335137989766461898914),(212,53332152950832),(213,9261337508720391168169),(218,1612356293946564646),(221,1441214007528095761),(223,508963389251969065),(225,14094924823110016024646),(228,102266259734690),(230,13578406981846893895725),(233,846777896961876020),(234,86871553228933),(235,32519671573818461152192951072300793648017618124806),(236,712789),(237,72846082603469412171366536),(238,633897843965317323446612262942),(239,12550823988),(241,125908511531129),(245,9445872497405590012092),(246,15905955972),(247,1153045214095073440),(248,1657386790648406055),(250,15681344921750932439087),(253,1720437186371412047),(254,21475369008),(255,1139537163924217958),(256,1139533865389334624),(257,77378373727300121617637428),(258,8892344070555909496992),(260,238048629981215),(265,175926222905385),(267,508963387104182319),(269,9076798001593969787026),(271,1153060607929049303),(277,56631627259945),(279,1860048775423967273),(284,9335065932723589333078),(287,34156213174242234870497328),(292,3726535069304258691113),(293,222659225337862),(296,105565532782645),(297,12013690932),(299,122112871452837652644347924),(301,1153045214430617759),(302,4169428083100581437471),(304,1139514621251829812),(307,633901773785977887723682725940),(309,11437458741348236861444),(313,9335174029560744943764),(319,136902151184436),(320,136901614182452),(322,9445872513898734166068),(325,1657386792661942317),(326,463926291117547561),(327,8120967199),(328,123159665344608),(330,50583239548948),(332,1004416529646256264),(333,1108003719927685270),(346,9445872508950931677236),(347,1139547610023682263),(349,138003139313814),(350,7637744768021773295752),(352,76473450290556470992035892),(354,999917328065093779),(355,35738154844191),(357,1540287703718486023),(359,1139543211977121997),(362,9445872513347166208052),(366,76472970769809786620510261),(367,869299742987010207),(368,12819210398),(370,20804157471),(371,4169419059958408142889),(374,16913473632),(375,9335016377178527531072),(377,228701170204689),(381,1121520016703365172),(384,4169419077553345798185),(386,170431214952489),(391,1008859098793811989),(392,8121040961),(393,12618072902607330533415),(397,32039670540121858879045636),(398,549499634591449126),(399,887298196832829572),(400,1459212463857246217),(401,950348591616016516),(405,3800484189479333339156),(406,1876131),(407,1112492474402766900),(410,131951194325124),(413,633901773121827541579848073269),(414,67076719607839),(415,1026937276964839556),(418,9445746393866707673247),(419,1468220762757849094),(420,1468229558850871302),(422,139102583545977),(426,16913187028),(428,125908847075476),(429,4362567700),(432,60479649841239),(436,1108003719927685279),(437,981902380337037398),(439,1788082989398769705),(440,991252),(441,125908847091925),(442,15053020595190753755202),(444,923326993851793540),(446,626470203840308021488094879796),(447,932334193106534532),(448,544996034964144169),(449,986377388634980484),(450,77380144655278989490069556),(455,1860047126156468231),(457,136903559659573),(459,53332488675393),(460,66527634841684),(461,1153060606586691772),(463,1139547610023649464),(464,436900847075991583),(465,77380587593326032367927348),(466,1153045214430683343),(468,1333127614860394513),(469,8228238765904430227589),(470,13209454080476299665487),(471,131955623329879),(474,9445746393866908721297),(481,4169464113549619478577),(482,495449291633688638),(485,25234997496),(493,1080969473349263401),(500,9445746393866841890961),(504,981902929958592674),(507,508963389050462261),(512,131956026753228),(516,117661972242518),(520,4464589483686459064364),(521,1589837746255224926),(523,122060220711091),(526,83023128199221),(531,1139547059529613432),(534,138552692973661),(535,1932095923027591238),(537,3969954641998704910119137469120925149614645252),(539,959370087072161844),(543,122060220711062),(546,123709488226454),(549,1531276106215890964),(550,1333127614860410897),(551,13577312605488041173069),(552,66528037625921),(553,131955623403632),(554,136355548889175),(558,1139533859148005463),(562,1139532216055480416),(565,9445872508401713111253),(568,4169428083101185515561),(577,1661881595122647120),(578,116556286443604),(580,6510305367),(587,486445391383273513),(593,2150173131189928875084353894891550),(595,544994935452770372),(598,108210888641608759284252750),(605,3984951637362918891525),(616,9187491976284211953717),(619,74961333834901890245099640),(622,125359158239381),(624,1032519373351505834276999733268),(627,226505636978750),(628,24092983361),(630,549490835746709530),(632,224868919058473),(633,207263780880446),(636,1121513967912951894),(637,886467830881747137868582928404),(640,1139542661952872654),(642,60479649521695),(643,5570371591),(660,7382655041),(663,175929444278289),(665,954843394345042041),(666,991251),(667,544997681681383465),(668,500914421684389410373760454653303683801132),(671,131956496613585),(672,176475978645535),(674,16913473636),(680,1080994217999302828),(681,207265391632422),(684,1153058410314866740),(685,1612350795918622767),(690,139101174472756),(699,25636487227),(715,626464763342024317485643481222),(724,238047019040785),(739,11363649242107861958661),(756,1612345298226110505),(771,186923486978116),(776,1842008532686258180),(781,1139534415213011140),(783,3547445),(785,1720435536634175550),(789,14499618272979467206722),(792,3449113),(794,3514649),(795,3547417),(796,959381083598143624),(801,3547423),(806,279807395833728110513388732462),(808,3449129),(810,3547433),(811,12876304794493026664514),(812,14942340130748496445506),(813,1783483730447679532),(814,1819512527466643500),(816,126035018123768025208995866),(818,1720568579890094159),(822,262474421489161483201370275844),(823,197366498344998),(824,60479716868155),(829,3547447),(837,3547457),(841,3252549),(843,1117009263874285661),(845,3252551),(846,3318087),(847,1603336999258267693),(848,1010270297401675909507230244912),(850,14610298737421724516418),(854,139103723774005),(856,170428664791071),(862,59152937974807478921969944492704645156),(864,1139534415078768836),(865,1139547610023633080),(866,3449175),(868,3514711),(870,954843394345042004),(871,864771401797632064),(872,4169428086951623770150),(874,138548264091780),(877,53332622876734),(879,3514721),(882,963850593599782998),(884,18858000422),(886,51682885287956),(889,3449191),(890,3481959),(894,1035908187637710950),(897,170982246170686),(899,1008886589873487968),(900,14610298741271156064322),(901,3539065),(903,34156213174253781957345348),(905,3481969),(910,9150598493085333971064),(912,9335065928322052685958),(913,56630687875113),(921,210014909087809),(922,1117012568181407864),(924,1080994217999245484),(925,22951977047),(938,77380587633869427754893516),(948,131957302001805),(949,711649014467035166),(954,18791178293),(965,2941237),(967,1153045214430617760),(969,1153054010859290784),(972,77380587588826834210037908),(974,20804182047),(981,1616859344019447902),(987,4169464099250867585028),(988,15089914069593136472110),(997,66524480446484),(1004,15385071001762416369684),(1010,66524816064572),(1017,1819512526996881452),(1022,2293765),(1029,13577312605485356417069),(1036,544997681681383441),(1044,20805214270),(1049,1116972980930379896),(1051,115465624150921100168511526),(1090,25636356155),(1096,175926223011871),(1097,12618036870511105556559),(1101,3416421),(1103,169330495422517),(1104,3383639),(1105,3383607),(1107,4161183764),(1108,5704761397),(1111,1720442135448969278),(1120,20804255797),(1121,3383679),(1122,18791178248),(1128,1157564209166024768),(1129,141303955062848),(1130,1153060609405583580),(1136,9150310206077084893214),(1142,76473708666543750399918110),(1143,2548021),(1144,3416405),(1146,2398355985748044693524),(1147,250083535267882063511752671273),(1149,127008023134358),(1153,238051180060713),(1155,77380144848943670346776751),(1160,549499632041312304),(1163,869296994543542434),(1164,8120705072),(1167,169330495365156),(1170,4501514520123564343376),(1172,11363649242107862130708),(1173,1153060608666992819),(1175,262470492037476332793191841836),(1176,140754200223928),(1178,968383332164452484),(1183,227055460081702),(1185,1720437186975481918),(1186,27716730945),(1187,3416373),(1189,32039854985043497655459884),(1192,1860048775423967294),(1196,3383655),(1201,9335183041157240832120),(1203,227055460081726),(1204,170428664791078),(1208,139102651064525),(1212,175926222913567),(1225,60479649800257),(1230,175929444278313),(1231,1585329197751713809),(1232,1787965337157812228),(1234,1531274456545517588),(1236,117658348167263),(1240,122060220391559),(1242,188022797295635),(1251,1139547611433017528),(1252,20804059167),(1254,2293845),(1261,50583239802900),(1265,35738289045524),(1269,3375124),(1272,1612350795918647337),(1280,1153060607593439420),(1282,1400652473018236948),(1284,35738289045542),(1288,139102919499972),(1289,118211795779732),(1291,1720442133703827487),(1297,116558367203460),(1298,138553096519884),(1299,66527366127657),(1300,1720442135448969310),(1301,262466865186185465618499887131),(1307,5192853998051469872759626201047201),(1309,491573),(1310,51682885468213),(1311,118211392823431),(1312,1616852745674276902),(1318,1153060607928934560),(1321,9445746393866908729503),(1323,77378373745326614956466321),(1325,66526762426430),(1326,66526762426450),(1332,127008492937429),(1334,1612349146651205670),(1346,1139516821281816738),(1352,66526762426406),(1357,1153045214564942031),(1361,123314603042287727034376258),(1362,210027525423135),(1367,477902286077402023408285507729),(1368,50583239688212),(1369,66526158225461),(1371,15436906723),(1372,18790817799),(1373,1612349146651205673),(1375,7932901679850289528979),(1379,23623114843),(1382,991317),(1390,210562987049052),(1391,53332421550142),(1392,20804255763),(1395,1139540462862303419),(1396,1080994217999442092),(1399,188022998622278),(1408,1612345298226036777),(1411,9150589481488032718968),(1413,1612350795918647366),(1414,108208011408953200419414117),(1415,193520556802079),(1423,1139547611432755384),(1425,1108003720128938134),(1427,210027525054511),(1428,1220729),(1432,7464206541841843005539712053641282),(1441,120960709206212),(1445,120960709206164),(1446,1603338098971279396),(1448,25636462686),(1449,1265537886321950728),(1450,12544204851622588293140),(1452,125908847075538),(1454,9445872506202488479932),(1455,10551960999658288291871),(1459,1153054010859307168),(1460,1720563081526566943),(1462,8120885315),(1463,210014841978942),(1468,193520556818509),(1469,169328817643540),(1470,20804280370),(1471,32988906012692),(1473,532533),(1475,6510256196),(1477,120960574963845),(1479,2293813),(1487,1657386791655301168),(1488,1153054010859307228),(1489,991285),(1492,1720442135448633391),(1499,170431215026217),(1501,13134536697925339521029),(1517,1585329197751697425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693040 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6bc2a882e10615 0xd9403885230362 0xfa4019833f001e 0x17d41d285d102aa) (w 0xd40be83d90696 0x2600481d48097 0x147403884ef06c9 0x24019804b001e)) (q (w 0xf6422283e902aa 0x17d400d817d0696 0xb6447782748013 0x91c42388e1113e) (w 0x31c1cf87cb001f 0x3fc150856505fa 0xb8c25b834b03de 0x6e00480350bea))) (q (q (w 0x228c3ce8ab30eed 0x31c0078b7b0cce 0xa842b282fd163e 0x11fc52685db11aa) (w 0x2400d817d068a 0x17d417184b7006a 0x2402884088013 0x428c82dc801f)) (q (w 0x2400784270a4a 0x24007842709a2 0x3c213852505aa 0x1d12007c0090bea) (w 0x50c2f287650b52 0x23b43c7849f05b2 0xb8c25b88570e6a 0xcc42e485c10012)))) (q (q (q (w 0x16542ac856503d6 0xa142ce84230176 0x154007847d0bea 0x121c55287788037) (w 0x2a6c12d867b1186 0x16cc1b587310e4a 0x1724004801b0056 0x15940f58331050a)) (q (w 0x6e00785f508fa 0xcdc00d852306f9 0x11f42fa856503d6 0x129c0ff401b801e) (w 0xf445154033810a 0xb640488151124a 0x220c476876510f6 0xb8418581ab0066))) (q (q (w 0x2d7429d85510396 0x6c12384b70062 0xef424383a70a4a 0x2412d878f0286) (w 0x245c2e082e301ca 0x1b0419380430b96 0xefc29187550b3a 0x11f42fa83771536)) (q (w 0x281413b4033801e 0xbc4542820f02fe 0x172c48b80330542 0x91c3cc87550176) (w 0xf043c783770036 0x2a6c1df85230086 0x14742fa800f08fa 0x10e052833a8067))))) (q (q (q (q (w 0x11ac29f8a3709a9 0x148c025c47d0bea 0x242fa80330086 0x21ea019c01b001e) (w 0x1ab443880718456 0x15bc0d181110056 0x15400d800f0012 0xea43a340818066)) (q (w 0x1384339864f0f3a 0x11c4434409582c6 0x21343be86ad05b2 0x2ec2438143012a) (w 0x1e6454d878f04b6 0xb8c04080e50096 0x3c23e80090bea 0x2601980550036))) (q (q (w 0x64454d83ab01b1 0x2941ac8043080e 0x6c004832d16b2 0x262fa800f08fa) (w 0x2c2a007c4a50e69 0x2ba42eb401b8f56 0x230c41b40338baa 0x7f2021c55712b2)) (q (w 0x215411280430d02 0x10e164850f109e 0x16fa025c52500a9 0x13e42f785d70b2a) (w 0x2041c985648103 0x26a416c83c48103 0x43c3ac40958ef2 0xe4c2ab80950406)))) (q (q (q (w 0x147c42a80550f4a 0x13e42f7850f109e 0x2404084631096 0x20040c380428103) (w 0x143c42780550102 0x24ba021c5250a3e 0x33c5bf4081889e 0x2962b280d0812b)) (q (w 0x34203bc5f300ed 0x146c02a40b98b3e 0x3ae291805481bb 0x100c4b8859707e1) (w 0x1c0c46040f586a6 0x436287884e81ff 0xa05ec5f10179 0xd4299410f944e))) (q (q (w 0x10ac02a810f0e0e 0x147c419850d0dfa 0x43e19a8517066a 0x44608785230669) (w 0xac08ac51f0f7d 0x44437283350f86 0x764366411b863e 0x44608886e50236)) (q (w 0x43c19a834d0229 0x147c1b88832821f 0x1b5208ac6cd0192 0x284c3d0410f821e) (w 0x20cc1b880bb0192 0x46e08883350a3e 0x46c1a685250f7d 0x284a087c6d5021e)))))) (q (q (q (q (q (w 0xa08dc11101b2 0x17cc1c280550a2e 0x15940048707066a 0xc02a411d8daa) (w 0x17cc16080a30243 0x28c147876a8147 0x44419a811b023a 0x1b940048707021e)) (q (w 0x1cd2051c6d50056 0xdfc00c80a30346 0x6608783790706 0x1084231839708c9) (w 0x6436783230222 0x66087837f0daa 0x148409080d90849 0x2ca450940a38a2a))) (q (q (w 0x43c19180a31066 0x44430d8707066a 0x6600c86e50daa 0x6600c81150669) (w 0x14fa051c1d90731 0x54087411187da 0x40e12a8102802b 0x3da087c3f303b5)) (q (w 0xac02840f787b2 0x2ce5b380b280a3 0x272056c0af0159 0xc5c012409d8592) (w 0x2be2ab8182804b 0x15208ac23500a9 0x8b402a405f80be 0x47611d80548237)))) (q (q (q (w 0x152090c23d00a9 0x147402a412d8a16 0x4e62898054825f 0x15209dc28300a9) (w 0x6b402a414b831e 0x1be0378054829b 0x152032c06500a9 0x5c402a406980d2)) (q (w 0x1b6036805482a3 0x1520a9c28100a9 0x65c0c940558366 0x55e0cb828882ab) (w 0x10420acc19704a1 0x25e44488161839e 0x52c011416d8592 0x5c65bc866c8047))) (q (q (w 0x5ce365874516d1 0x41426983c11449 0x1d9c0a1810f040a 0xfb42fe805900c2) (w 0x16cc398863701e6 0xbb4447842b06aa 0x223c011885910ce 0x4ec498405985da)) (q (w 0x41628f80e481e7 0x162446186e30cc9 0x18b431b82af1296 0x25445489db0652) (w 0x3241238ab10eea 0x43e0a5830a812b 0x70a0a1c4930741 0x3a0bac7430dee))))) (q (q (q (q (w 0x61c084400f8952 0x5f624782ca8213 0x2e00580110029 0x3400980170031) (w 0x4623f8477001b 0x9aa009c0090ffd 0xc40b6401582be 0x56c0bf8054802f)) (q (w 0x5b6112897882bf 0x320bfc36f0cb5 0x5c3bd418388f2 0x1cca0c5c68b10be) (w 0x135a0c6c5310a5a 0x25c45c58b0701ea 0x3455b80ac81eb 0xa6c4b88373015b))) (q (q (w 0x2e2c201841d01b2 0x320c7c4031696 0x143c0c74191895e 0x2b20c7c4630b56) (w 0x36414d83730662 0x2d0c5a58b8b083a 0x2b62d5850f0806 0x108a06cc159073d)) (q (w 0x11b43ff40b18162 0x10b417641939006 0x125c0a7801c832b 0x118c2368485107a) (w 0x4ec58f401d8bde 0x64c28c801d0b56 0x216a00ecb83031e 0x143c42e85190656)))) (q (q (q (w 0x74079883b061e 0x2e0c0c781930bde 0x65423180ac803b 0x100c07a401d803a) (w 0x46412f40f38016 0xb643398091128e 0x124c06382470f3a 0x219423180f30f0e)) (q (w 0x744328697003a 0x223a00ec01d111e 0x46640780f58012 0x12c09dc01d1706) (w 0x4ec00480cc829f 0x364176418f803a 0x4ec0a7818f096e 0x124c12e401d803a))) (q (q (w 0x100c05888fa81b3 0xfe44ed40b1908e 0x4aa04ac0c7012a 0x4b4438413b818e) (w 0x220c00e80b1012a 0x1e1a058c8651062 0x211c2ab850501e6 0x21c2079c87b1116)) (q (w 0x220c00e8095025e 0x2194079812d9062 0x202058c88f0162 0x1c4c2ad85770516) (w 0x199c33589591186 0x4d2040c4d90aae 0x14e446040f38ab6 0x1be44ac867b0e1a))))))) (q (q (q (q (q (q (w 0x97c15782a701e6 0x155c12380c70102 0x104c260408189b2 0xf1c040848b0b86) (w 0x21c4036833906ca 0x1e1c01683f109ae 0x7421585570a0a 0x222c43d88311106)) (q (w 0x1404240800b074e 0x4b4423408188f2 0x4e405888650102 0x7d412b4081911e) (w 0x18cc4a388a312b2 0x2c6123862f0c5a 0x203a040c0eb0101 0xe2c18d412d9706))) (q (q (w 0x105420d84c5004e 0x251c47886e3123e 0x9e067862f0c6e 0x1e1c43d8b0714d1) (w 0x228c4ac879d13e2 0x21c412389290cce 0x31c4478971005a 0x105209ac88b0102)) (q (w 0x18bc01388f10a0e 0x13142488aa309e2 0x33c09d8ac7097e 0x3843178774804f) (w 0x9c42340e1819e 0x9e00e88831062 0x251c47889a51251 0x2194013888a8277)))) (q (q (q (w 0x1c2013c081026a 0xb443880810a1a 0x49c52b4071804e 0x4ec17941278016) (w 0x145c09388710eca 0x7406780e10542 0x204447808d101e 0x9e0138071108e)) (q (w 0xb6c31b82af02fd 0x1b6c37180d305a6 0x9c3c38493161e 0x21944188883003a) (w 0x9e03888470102 0x46401382e30259 0x1c600581c8804f 0x982040c00b05bd))) (q (q (w 0x2c390408d8016 0x38600583f081a7 0x692093c00b155d 0x2c1d1412d8016) (w 0x1de0058076826b 0x24d201cc00b0071 0x2e0c013400b8016 0x4ee3c58928804f)) (q (w 0x1be427d414f93e2 0x5fe48181870d7e 0x9a0c7c00902b1 0x140405641938096) (w 0x2b620185ab06d2 0x1f620cacb8301c9 0x21a414985c30c9a 0x3fc2ae855f0ce6))))) (q (q (q (q (w 0x1e7416c85190122 0x143c3bf84930a0a 0x2aea048c031048e 0x53c3be40ff8276) (w 0x24428c80d9048e 0x24607280ad018e 0x21d441f809510d1 0x20f204ac0310a1e)) (q (w 0x91c2ab80ff02fe 0x20fa04ac0e5012a 0x254067883d0456 0x24628785190122) (w 0x155c2a2824701fd 0x244063850f10fa 0x64c013801d01ca 0x2174115885a803b))) (q (q (w 0x234c28c85bf031e 0x16ac287801d05da 0x13aa00ec193004e 0x226c389864d0d42) (w 0x1a1c248848b0f72 0xc0412488f70d06 0x21a4175816305ce 0x91c112810910ea)) (q (w 0x21ba048c2c90062 0x24404ac879051a 0x271c06640918592 0x254287810910ba) (w 0x56428c82c90122 0x64c17185ab0a1e 0x41200ec01d004e 0x2e0c013801d0ade)))) (q (q (q (w 0x31c0588b8e803b 0x20c423784670cb2 0x223c00488651106 0x16243648892804f) (w 0x123c1a1801b02ea 0x2443280270123 0x21c400e8857111e 0x744478427005a)) (q (w 0x215c44786ad10f6 0x1c3a013c80f003a 0x222a04ac391071a 0x195c2394027804e) (w 0x2561ca8094815b 0x764224848f0159 0x155c26c809507ee 0x5d42c4842e812b))) (q (q (w 0x6e1a1849b0036 0x21ec0168871012a 0x20c444786ad084e 0x9c00e88571106) (w 0x5a413140279116 0x5f44da80bf1342 0x1d1439f861f0d8a 0x1b9c34f4095891e)) (q (w 0x250c26c894b00c6 0x2444418831091e 0x223c407800910ca 0x24432848f15ba) (w 0x21c451d888f101e 0x215c4478427005a 0x120c22740ad803a 0x155c0cf40b1879a)))))) (q (q (q (q (q (w 0x24432848f1116 0xb443880b1015a 0x203c0048865091e 0x21ec2ab8427004e) (w 0x7442b888f0d5a 0x2fc47a40ad9116 0x2444340858b071e 0x33e2ab82290376)) (q (w 0x1e1c23e83ef006d 0x121c247849f10ca 0x7c405f814881b3 0x1b1438983d50596) (w 0x1cfc3a080950c3e 0x3644a186d10e8a 0x1abc0bd80cf0eca 0x1a94315865906ea))) (q (q (w 0x21c40b388831062 0x215c2ab8427005a 0x21c400d82ab003a 0x7442b8427005a) (w 0x8a41e8823e8037 0x14f406c8765012b 0xda05fc02d10e2 0x8240b940378e3a)) (q (w 0x1d941f780370f0e 0x2c4432847d012a 0x21c429e8389017e 0x109c00d82ab005a) (w 0x215c356887b0aae 0x222c4478027003a 0x12541fb401b815a 0x1ab443d80ad0036)))) (q (q (q (w 0x7442b888b111e 0x9e1558a3c8037 0x18b44a385c701d1 0x91c06380ef0c5e) (w 0x145c438801d10ae 0x8ac438402d8036 0x21ec00d8517005a 0xb407a8864805b)) (q (w 0x1ab4447402d901e 0xb600e8857005a 0xde213847d0155 0x215c2478865111e) (w 0x9c243801b003a 0x6e00e8857005a 0x109a013c11500e1 0x10c42c402d88fa))) (q (q (w 0x2b600d801d012b 0x230c3718b510099 0x229c316863703ee 0x2e3c15382af0dda) (w 0x123c01880c71476 0x12a026c195015a 0x217431688a3060a 0x6c0268b8f0a1e)) (q (w 0x12c0c786c2809b 0x7402180010026 0x13400d84b705da 0x49400640019706) (w 0x1a400c401d9422 0xc4c49f404d80da 0x1b624788a100ce 0x6000851f0035))))) (q (q (q (q (w 0x202a00dc3eb0019 0x12442f040ad839e 0x7fc43e40b18aba 0x65d18000817f) (w 0x221c39980091011 0x2002063c5310a5a 0x4c42440cf8012 0x33e06788588027)) (q (w 0x219a013c11b004d 0xbbc40840e988ba 0x3fe240818281eb 0x20ea082c0cf1095) (w 0xd442241098026 0x31e063885e824b 0x414566802b0025 0x12c40c8413b8402))) (q (q (w 0x53e09c88068293 0x12c451f82c50031 0x11e407f833901c2 0x25c42018b4b084a) (w 0xb240b0809c82b3 0x142443e409d8352 0x58e097851702d6 0x215405b8509017d)) (q (w 0xac0f1812f0a2e 0x1464000803d02c6 0x9d40c087f2807b 0x49442a40bf84f2) (w 0x19644a580be824b 0x2b9c03840bf8062 0x124425c8b3082c7 0xc420b3c557045e)))) (q (q (q (w 0x5a6566803d1082 0x2124000803d005d 0x5a4566803d0ffe 0x59c284883e82d7) (w 0x1c9426f846708de 0x4bc2dc872d0e26 0xc401e816b108a 0x1c2429a89a082cf)) (q (w 0x6240d08ab9097e 0x1cbc31b86df02ce 0x211409785b90e62 0x5ac01e80311082) (w 0xa543744167959a 0x142443d818701de 0x32401e884708da 0x59c097803d108e))) (q (q (w 0x403941678a32 0x34600080d080e7 0x5020b5c00104fd 0x406a41418002) (w 0x5be000816e81ab 0x94a06bc00101ad 0x40ef41738002 0x5f6000856482eb)) (q (w 0x99a046c0010119 0x4001417f8002 0x60e00081d28007 0x44a0c7c0010509) (w 0x415a41138002 0x48e00081228323 0x4d20c9c001065d 0x417d41358002)))))))) (q (q (q (q (q (q (q (w 0x65e0008436832b 0x1da0cec0010ab1 0x403a40778002 0xbe000802e80eb) (w 0x54a03ec00100f9 0x40a541538002 0x29600080a48297 0x54205cc0010171)) (q (w 0x402f41518002 0x166000805880bf 0x43a011c0010045 0x2d5420a40018002) (w 0x59c566883a821f 0x147c432419f807a 0x1e2400487708343 0xf428b8452834b))) (q (q (w 0x69c28c888a834f 0x37443241a78a2e 0x30a06ec167033e 0x43c251419f830e) (w 0x13fc22583b10b1a 0x25642ab822f0702 0x23c44e480c90186 0x1cc439387250cf6)) (q (w 0x20ec0d380310b6a 0x67c215885f007a 0x2192061c16701ba 0x30e0b380c30a32) (w 0xf406181670521 0x30e0a9839e807b 0x3762288acd107d 0x43e403800910f9)))) (q (q (q (w 0x2a433b87130159 0x128435882c7042e 0xb2445789430b16 0x25a054c55709d2) (w 0x844065813f057a 0x14bc0fe80df0eca 0x2df204bc009101e 0x228c46188af0b16)) (q (w 0x2dc08740ad8d02 0xf409781a702d2 0x10428c887a816f 0x32e05b812f034e) (w 0x6d2087c2ed111d 0x4be18e858b0cde 0x43c0048519101d 0xf40b380b70196))) (q (q (w 0x16e07d805a807b 0x6045d4858b12d1 0x2de46188a30592 0x198202dc2a500b5) (w 0x126423483f901fa 0x85432e40cb8b86 0x142401e40fb843a 0x201c0ca887a807b)) (q (w 0x146028835481fb 0x5b2086c10d10ad 0xf8c00d41678a82 0xa3c447401b8136) (w 0x1e04188409b8f12 0x47c0774169851e 0x1a0431688910286 0x5a43c38493128a))))) (q (q (q (q (w 0x203c1478770823f 0x215c14787788287 0x47e08f814282d3 0x2194401818b0e15) (w 0x26c400c411f823e 0x63418841438226 0x62e2da87251186 0x25c406a81490285)) (q (w 0x6340b0414982b2 0x1a2c46181fd05d2 0x56616487310e4a 0x47c0c58149111d) (w 0x5660ac85b482c3 0x5860188161108e 0xc40b0815910ad 0x20440a487fe82c3))) (q (q (w 0x47e08f81611002 0x620b0c14910cd 0xc420c6c0d501ae 0xca45c3419f90a2) (w 0x69e15682a5125e 0x6ae34286311399 0x6ac1758b27034d 0x27ac45188c306b6)) (q (w 0x2b7c06486db0922 0x220c43888650592 0xf4018811f0316 0x1542041c11f0106) (w 0x5f40c785d90be6 0xa6407f411f807a 0x48c02f811f083e 0x2c8c21f82bb0326)))) (q (q (q (w 0x5f40cb800b009a 0x83a0d3c1130296 0x12cc03883bf0236 0x47c2e485cb020e) (w 0x45402f8054823f 0x51c18440558296 0x107c038801d0236 0x105c0838193053e)) (q (w 0x15400584030436 0x44c00c81a700a6 0x65c23c810b009a 0x760a4814b02fa) (w 0x5d40a6820f00e1 0xd9426e80a50282 0x3fc00e83bb077e 0x13c0058149023e))) (q (q (w 0x640d3805300aa 0x5f40cb804d0226 0x200ec03d0296 0x60be81210be6) (w 0x292029c1510281 0x1cc405d867b1052 0x7415f85b906e2 0x15604d814b12e2)) (q (w 0x130c00683c70c71 0x50c24384b1095e 0x2e089804d0016 0x5cc06a80b5157d) (w 0x16d439786df0016 0x1aa005c4030292 0x3626c8b0b075a 0x13600c80d700a5)))))) (q (q (q (q (q (w 0x2e041800b00a9 0xfc0068139107d 0x21144098841107a 0x2ca40a04053807a) (w 0x2ca4068405582a2 0x14c02a801902e6 0x1b7c01788450312 0x1c9439789591186)) (q (w 0x2c424817d0b6a 0x292005c0830296 0xb941b882450176 0x640a4877a8033) (w 0x16d4398867b0296 0xbe0cb804c8033 0x2c41d801910cd 0xf4001800b8106))) (q (q (w 0x121c534885c8033 0x20ec16c8aa5176e 0x1c9446187310cf6 0x5843bd404d8b66) (w 0x2c00c883b009a 0x24ac039400b959a 0x4040805f0a92 0x660be814b0be6)) (q (w 0x40c052818301b5 0x2162026c17d02ea 0x4e442740538016 0x215401f8189001a) (w 0x14c0be8019005e 0xc0a58851102e 0x230c4ac884b02d2 0x16d439786df0e4a)))) (q (q (q (w 0xf4041800b109a 0x223c005c00b0812 0x21ec4a886d6801b 0x118c0bb81390982) (w 0xcc2ec82f905ee 0xf444582bf02fa 0x11e41f180888067 0x6a029c0ff0902)) (q (w 0x176c10585c903da 0x194029812d031e 0x5f401782e1000e 0x42f981210296) (w 0x1b6c42340078032 0x1e1c0a38493000e 0x400c8077057e 0xa2000c14b10ca))) (q (q (w 0x1844193876500ba 0x230c1b2808906ea 0x119c23780f9022e 0xe9c05d83bb02b6) (w 0xcf427685e5004e 0x258c05c810700e6 0x167c2e085c90b96 0xb8402785510066)) (q (w 0x1a41a9801d034e 0x4441883112e2 0xbc01f88650926 0x1e1c16c817d0296) (w 0xb6436d4007807a 0x1e1c2498007108e 0x4ac25f400790ca 0x4e443d401988da))))) (q (q (q (q (w 0x1a6c00ec4ad0037 0x256436c81890e12 0x220c41886b711e2 0xa601e849110e2) (w 0x21c436b89590039 0x48c220401d807a 0x284040813703ca 0x37c09e812702ee)) (q (w 0x13145ed83c70eca 0xfd4384869b003a 0xa430384150652 0x11b443888831062) (w 0x642488487004e 0xf40be814b10ae 0x524423804d0192 0x2194000888b000e))) (q (q (w 0x20c0a5800d10ae 0x2c43280030016 0x1e0258001807a 0x2e01e80038006) (w 0x2c000851f10c5 0x5ac2f78930801b 0x3402380068033 0x143c005885d10b6)) (q (w 0xbb2003c03d0002 0x2c00388030032 0xc42540018002 0x3d2000c03d0002) (w 0xc421580a3013a 0xb24273400383b2 0xc4078945072e 0xac4084003891e)))) (q (q (q (w 0xc0004007901e 0x147c04788788007 0x2e00180010a1e 0xc005851f1019) (w 0x36011888e8017 0x5c200ec0f1111d 0x1fc24486ed018a 0x61c03687230dae)) (q (w 0x74015888310f6 0xec075850d091e 0x14200ec0010016 0x76442380278856) (w 0x2c0d1801d0002 0x6a41e189928017 0xb240058001091e 0x21c40428872803b))) (q (q (w 0x12c0014029807a 0x740df88068067 0x143c00580010066 0x2340b140038006) (w 0x29b40af8b4c803b 0x38c514873f0de6 0x18c3738557091e 0x9419080ec8067)) (q (w 0x1d94349811d0066 0x118c237899f0d4a 0xd8431686d700d2 0x123c2ab809100c6) (w 0x20c40be802f081a 0xac0a584891106 0xa4006802b0036 0xc00580010856))))))) (q (q (q (q (q (q (w 0x2c40b240038096 0x2284461806715de 0x16341fe83ff1136 0x6140fb82d10b12) (w 0x296c52e87270e4a 0xa444783cb1522 0x3624780310856 0x193434e80fb0975)) (q (w 0x6141a487b70b1a 0x10c444281fb05ae 0x259c033893f15de 0x6fc24788a11186) (w 0x1ff404940258062 0x9431686d71572 0xc4247807f0912 0x340158883004b))) (q (q (w 0x10ac01480030016 0x21d4012400d8002 0x143c00181bf10d2 0xf4000800b001a) (w 0x12140df804a8007 0x40ec8027108e 0x682001c0030016 0x218c001800101d2)) (q (w 0x11c025400b8006 0x2c287885d10b6 0xc00080e910ca 0x5fc0ce400d807a) (w 0x200c469817d02d6 0x2194005856f001a 0xc00080e910ce 0x207c0ac4001807a)))) (q (q (q (w 0xf40008009100a 0xc28f88708007 0xf4439803d10de 0x17441ef89068007) (w 0x8cc04685f10022 0x2b34009400b811a 0x3600080350316 0x9625b80350211)) (q (w 0x34400800d033d 0x9c1718104804f 0x360068001096e 0x10fa013c18d01a5) (w 0x38406881831446 0xd405e800f00fa 0x43c28f85f1043e 0x2904536402b896e))) (q (q (w 0x21ec2c281870aaa 0x121c007850d0a8e 0x23400582330156 0x55c00f81450056) (w 0x242f8851f07da 0x4a400084b7021e 0x3da005c2c901d6 0x60c099808d0ace)) (q (w 0xe426b8445082e 0x12ac5d080990022 0xfb40ab878714a6 0x43c00485f10a3e) (w 0xc075800b096e 0x203a005c001001a 0x43c004800b0a3e 0x2e00084b7001a))))) (q (q (q (q (w 0x43c005804310ad 0x2e0068001096e 0x2c006804b1115 0xfec07c80a6801f) (w 0xd1c34c8005049e 0x17a458088c5008a 0x226c37a86351776 0x19cc33b86790192)) (q (w 0x13644168bb7024a 0xb34007850f10f2 0x65440680030f0a 0x3444588550002) (w 0x2d4c46240038016 0x4fc1ed876300c2 0x17b40598187024a 0x12ac0ca850f10f2))) (q (q (w 0xc00780cd10aa 0x2c000800d1116 0x1f940bc83708007 0x18dc55c8b6d0146) (w 0x5ea002c5b30e62 0x28c002815d0496 0x84c31b8ab916da 0xc2d987310d16)) (q (w 0x164003400581d6 0x10ac25b80130276 0x140018001159a 0x51403d8086800b) (w 0xdc3c980750e3a 0x6441f682cf004e 0x17c40168427026a 0x41718157111e)))) (q (q (q (w 0xc00280eb0856 0x147c00280010232 0x1422a8002800b 0x19ec3a28a16800f) (w 0x1704164827903ba 0x175c21081870736 0x11ac0a9816f1402 0x17b4361827308fa)) (q (w 0x1c28788790006 0x33401e80050002 0x1407280070002 0xe0018005075e) (w 0xf443480058082 0xd409c80dc800f 0xc29b80030002 0x2d7c20c400b8592))) (q (q (w 0x3cc06083270942 0x19c432188f106ca 0x14a43a2873d161a 0x2a41f7822109d2) (w 0x1d9406f89791122 0x220c04b852f0f0e 0xd442384b7021e 0x4bc43884d90002)) (q (w 0xf400182c90aae 0x6c1648003015a 0xa007c00b0062 0x4042194011933a) (w 0x228c44d86510c62 0x4434086830d0a 0x21c40008035108e 0xc11282c91106)))))) (q (q (q (q (q (w 0x2e005800f007a 0x66c2c78b9f0d79 0x1c4c4628b7d128a 0x32c451889b0c62) (w 0x1a1c05b816700b6 0x20fc34086830d0a 0xc11280af02da 0x1212007c0070062)) (q (w 0x18c44624011800a 0x7f43af868500c2 0x143bf8a53027e 0x4400182250002) (w 0xadc01a8111001e 0x143c06685ed0186 0x1600580010b5e 0x1cc43458851002d))) (q (q (w 0x1404a88570b66 0x172403c84008017 0x1da404585d9003a 0xaf4050809f0472) (w 0x1f9417582a10422 0x1cc434583ef0ade 0x20643ac813f0b66 0x400280030592)) (q (w 0x1bc0058779007a 0x216442b88190eb2 0xb240028003012a 0x11c48c810c8017) (w 0x2134001800b044a 0x2012002c03d000a 0x2e01e88730012 0x33c01280c101dd)))) (q (q (q (w 0x140058003039a 0x1cc431b85770002 0x1cb438987271136 0x29b425b88c3018e) (w 0x2c2d9872512b2 0xc2ab8001000a 0x140a7400f8062 0x2409c887c8027)) (q (w 0x464000800f0026 0x3e0258001000a 0x11340d283b50ea1 0x1be433d86551392) (w 0x3f44f881870222 0x234400c850f056e 0x12dc006810f0232 0x2c001800f019e))) (q (q (w 0x188a002c001000a 0x2e00280030aba 0x2c024855f03ad 0x13cc5b7827904ea) (w 0x20440118b6d15c2 0x1c9c44d87310cf6 0x1c94450873b1186 0x16bc01480030b66)) (q (w 0x12dc215818b0276 0x592006c0050002 0x26d421884350b1a 0x15742a985df030a) (w 0x1cec393889b0006 0xb4400287251142 0x13ac2c78198801f 0x126c05f838b09c6))))) (q (q (q (q (w 0x15ec0988579043a 0x14450873b0006 0x8c5b6800e8027 0x62c2d9813b1022) (w 0x16bc002842b0052 0x425b800d05ae 0x4c24d864c801f 0xb5c168800f0262)) (q (w 0x2284389873b001a 0x1c94396867b1136 0x16cc01187310e4e 0x12dc0c5813b1022) (w 0xa40518b6d0002 0xc2d780050856 0x21c42878006801b 0x332003c03d001a))) (q (q (w 0x21c400381530d86 0x1e01e800d0002 0x8a44a280d90ec9 0x5e407789e30c5a) (w 0x155c26c84e90ab6 0xb2444180070062 0x14013803f0006 0x155c0108001001a)) (q (w 0x54c09c887b001f 0xa009c003001a 0x1b0c09c887b001e 0x43c00680010026) (w 0x3e00084b7001a 0x96c0aa80e700ad 0xd7c1b181b90782 0xcc439c84cb0802)))) (q (q (q (w 0x11ac5ae81eb0222 0x9cc2f6816f031a 0xc2b781570a1e 0x423e80050856) (w 0x5435e4013807a 0x1254080858f049a 0x226c3288b7d0016 0x60445188c3128a)) (q (w 0x282434086830d0a 0x1b0c44182c903fa 0xc400680050026 0x894003800105c6) (w 0x12dc0878003001e 0x43a001c00d0002 0x10ac00084b7084e 0x12c001800d000a))) (q (q (w 0x1c0ec8010800f 0xe00680050006 0x46408481530d85 0x425b81d9021e) (w 0x1e001800d000a 0x42400480130d85 0x12dc0ec810f0232 0xc00680050002)) (w 0xe 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h62 h63 h64 h100 h108 h116 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4069,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1154,(R u57 Z2083 57),(R Z3312 u127 127)⟩,⟨⟨Z309,Z4155,Z309,Z309⟩,Z1435,Z2372,Z3614⟩,⟨(R Z644 u5 5),Z1647,(R (R Z2618 u52 52) u59 59),Z3817⟩,⟨(R u27 Z941 27),(R u101 Z1896 101),(R (R Z2885 u52 52) u64 64),Z3975⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1197,(R (R Z2164 u108 108) u122 122),Z3341⟩,⟨Z405,Z1500,(R u63 Z2402 63),Z3661⟩,⟨(R u14 Z691 14),(R u101 (R u65 Z1698 65) 101),(R u116 Z2691 116),Z3841⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1939 101),(R u121 Z2942 121),Z3996⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4118,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1230,(R Z2219 u108 108),Z3465⟩,⟨(R u12 Z463 12),(R u27 Z1554 27),(R (R Z2459 u16 16) u64 64),Z3716⟩,⟨Z813,Z1765,(R Z2777 u62 62),Z3884⟩,⟨(R u85 Z1065 85),(R u101 Z1999 101),Z3105,(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4136,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1312 u28 28) u58 58),Z2325,Z3540⟩,⟨Z551,(R (R Z1605 u91 91) u127 127),Z2551,Z3763⟩,⟨Z897,(R u116 (R u100 Z1850 100) 116),(R u63 Z2823 63),Z3913⟩,⟨(R u85 Z1106 85),Z2046,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4073,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1166 85),(R u121 Z2102 121),Z3319⟩,⟨⟨Z333,(R Z4159 u62 62),Z333,Z333⟩,(R (R Z1445 u76 76) u91 91),Z2383,Z3618⟩,⟨(R (R Z665 u69 69) u78 78),Z1653,(R u116 (R u100 Z2676 100) 116),Z3824⟩,⟨Z946,Z1905,(R u57 Z2924 57),(R Z3979 u62 62)⟩⟩,⟨⟨⟨Z61,Z4093,Z61,Z61⟩,Z1202,(R (R Z2169 u108 108) u122 122),Z3399⟩,⟨(R u65 Z434 65),Z1511,Z2413,Z3668⟩,⟨Z724,Z1729,Z2700,Z3860⟩,⟨(R u116 Z1022 116),(R u37 Z1959 37),(R u121 Z3027 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4122 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3501⟩,⟨(R u14 (R u12 Z472 12) 14),(R u63 (R u27 Z1560 27) 63),Z2471,Z3722⟩,⟨Z830,(R Z1788 u36 36),Z2794,Z3898⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2019,(R u121 Z3137 121),Z4020⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4141,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1337 u122 122),(R u14 Z2336 14),Z3564⟩,⟨(R (R Z563 u76 76) u91 91),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2566 u58 58),Z3776⟩,⟨Z903,(R u37 Z1875 37),(R Z2853 u127 127),Z3961⟩,⟨(R u85 Z1110 85),Z2052,(R u63 (R Z3237 u59 59) 63),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4077 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,Z2135,Z3327⟩,⟨Z343,(R u21 Z1462 21),(R u63 Z2390 63),Z3633⟩,⟨(R Z670 u69 69),Z1657,(R u116 Z2682 116),Z3828⟩,⟨(R Z983 u91 91),(R u37 Z1910 37),(R u57 Z2928 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4097,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1217,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3434⟩,⟨(R u65 Z443 65),Z1527,Z2426,Z3691⟩,⟨Z751,(R u100 Z1749 100),(R u37 (R u21 Z2720 21) 37),Z3864⟩,⟨(R u116 Z1035 116),(R u37 Z1969 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4127,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3510⟩,⟨(R u14 Z476 14),(R u63 (R u27 Z1566 27) 63),Z2485,Z3746⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1799 100),Z2802,Z3903⟩,⟨(R u21 Z1079 21),Z2027,Z3204,Z4025⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4145,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u27 Z1352 27),(R u14 Z2347 14),Z3572⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1635,(R u116 Z2580 116),Z3786⟩,⟨Z923,(R u37 Z1882 37),Z2862,Z3966⟩,⟨(R u21 Z1130 21),(R u100 Z2056 100),Z3304,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1193,(R Z2142 u58 58),Z3333⟩,⟨Z401,(R u85 Z1487 85),(R u63 Z2398 63),Z3644⟩,⟨(R u14 Z681 14),(R u37 (R u1 Z1672 1) 37),(R u116 (R u100 Z2687 100) 116),Z3832⟩,⟨Z990,(R u101 Z1934 101),(R u121 Z2938 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1223,Z2214,Z3445⟩,⟨Z455,Z1539,Z2437,Z3708⟩,⟨Z774,(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4009⟩⟩,⟨⟨⟨Z141,(R Z4131 u62 62),Z141,Z141⟩,Z1288,(R u101 Z2316 101),Z3519⟩,⟨(R (R Z506 u76 76) u78 78),(R u63 (R u27 Z1572 27) 63),(R u57 Z2490 57),Z3759⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,Z2812,Z3908⟩,⟨(R u21 Z1085 21),(R u100 Z2042 100),(R Z3209 u122 122),Z4029⟩⟩,⟨⟨⟨Z289,Z4150,Z289,Z289⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2361,Z3578⟩,⟨(R u14 Z619 14),Z1642,Z2610,Z3792⟩,⟨Z930,(R u101 Z1890 101),(R (R Z2880 u52 52) u64 64),Z3971⟩,⟨(R u21 Z1141 21),(R u57 Z2070 57),Z3308,(R Z4048 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4070,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R Z3315 u127 127)⟩,⟨⟨(R Z323 u5 5),Z4156,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1438,(R Z2377 u78 78),Z3615⟩,⟨Z656,Z1649,(R (R Z2619 u52 52) u59 59),Z3820⟩,⟨Z943,(R u101 Z1898 101),(R u116 Z2903 116),Z3976⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4089,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1199,(R (R Z2166 u108 108) u122 122),Z3351⟩,⟨Z406,Z1501,Z2404,Z3663⟩,⟨(R (R u14 Z694 14) u16 16),(R u101 (R u65 Z1703 65) 101),(R u116 (R u100 Z2692 100) 116),Z3854⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1941 101),(R u121 Z2943 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1231,(R Z2220 u108 108),Z3467⟩,⟨(R u14 Z465 14),(R u63 Z1557 63),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3718⟩,⟨Z823,Z1782,(R Z2778 u62 62),Z3885⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u63 (R u57 Z3117 57) 63),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4137,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1314 u28 28) u58 58),Z2329,Z3545⟩,⟨Z556,Z1606,(R (R Z2562 u52 52) u58 58),Z3764⟩,⟨Z898,(R u116 (R u100 Z1860 100) 116),(R u63 Z2824 63),Z3914⟩,⟨(R u85 Z1107 85),Z2047,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1169 85),(R u121 Z2106 121),Z3321⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,(R u21 Z1449 21),(R u63 Z2385 63),Z3619⟩,⟨(R (R Z666 u69 69) u78 78),Z1654,(R u116 Z2677 116),Z3825⟩,⟨(R u27 Z954 27),(R u37 Z1906 37),(R u57 Z2925 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1206,Z2170,Z3403⟩,⟨(R u65 Z437 65),(R u14 Z1512 14),Z2415,Z3670⟩,⟨Z740,Z1732,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨(R u116 Z1024 116),(R u37 Z1960 37),(R u121 Z3028 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),(R u37 Z2287 37),Z3505⟩,⟨(R u12 Z473 12),(R u63 Z1562 63),(R Z2482 u108 108),Z3724⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),Z2796,Z3899⟩,⟨Z1076,Z2021,(R u121 Z3138 121),Z4021⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4142,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1338 u122 122),Z2340,Z3568⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3780⟩,⟨Z904,(R u37 Z1876 37),(R Z2854 u127 127),Z3962⟩,⟨(R u85 Z1111 85),Z2053,Z3301,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4081,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1187,(R (R Z2138 u44 44) u58 58),Z3328⟩,⟨Z346,(R u21 Z1467 21),(R u63 Z2392 63),Z3635⟩,⟨(R u14 Z677 14),Z1658,(R u116 (R u100 Z2683 100) 116),Z3829⟩,⟨(R Z984 u91 91),(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3436⟩,⟨(R u65 Z446 65),Z1530,(R Z2432 u127 127),Z3694⟩,⟨Z755,(R u100 Z1750 100),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨Z1036,(R u37 Z1970 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z3512⟩,⟨(R u14 Z478 14),(R u63 Z1569 63),(R Z2486 u108 108),Z3752⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1800 100),Z2803,Z3904⟩,⟨(R u21 Z1080 21),Z2031,(R Z3205 u122 122),Z4026⟩⟩,⟨⟨⟨(R u14 Z258 14),(R Z4146 u62 62),(R u14 Z258 14),(R u14 Z258 14)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2350 u62 62),Z3574⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1637,(R u116 Z2583 116),Z3787⟩,⟨Z924,(R u37 Z1885 37),Z2863,Z3967⟩,⟨(R u21 Z1131 21),Z2057,Z3305,Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,Z1194,(R (R Z2143 u44 44) u58 58),Z3335⟩,⟨Z402,(R u85 Z1490 85),(R u63 Z2399 63),Z3645⟩,⟨(R u14 Z688 14),(R u37 (R u1 Z1677 1) 37),(R u116 Z2688 116),Z3833⟩,⟨Z992,(R u101 Z1936 101),(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1225,Z2215,Z3454⟩,⟨Z459,Z1541,(R (R Z2456 u44 44) u64 64),Z3712⟩,⟨Z775,Z1755,Z2753,Z3881⟩,⟨(R u85 Z1061 85),(R u101 Z1986 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4010⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4133,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1293,(R u101 Z2317 101),Z3521⟩,⟨(R (R Z507 u76 76) u78 78),(R u63 Z1573 63),Z2511,Z3760⟩,⟨Z883,Z1811,Z2813,Z3909⟩,⟨(R u21 Z1086 21),(R u100 Z2043 100),(R Z3210 u122 122),Z4030⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4151,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2366,Z3579⟩,⟨(R u14 Z621 14),Z1643,Z2613,Z3810⟩,⟨Z932,(R u101 Z1891 101),(R (R Z2881 u52 52) u64 64),Z3972⟩,⟨(R u21 Z1142 21),(R u57 Z2074 57),Z3309,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4071,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),(R u121 Z2096 121),Z3317⟩,⟨⟨Z331,Z4157,Z331,Z331⟩,(R (R Z1441 u76 76) u91 91),(R Z2379 u78 78),Z3616⟩,⟨Z657,Z1650,(R Z2620 u59 59),Z3821⟩,⟨(R u27 Z944 27),(R u101 Z1901 101),Z2909,Z3977⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1200,(R (R Z2167 u108 108) u122 122),Z3388⟩,⟨(R u1 Z415 1),(R u14 Z1503 14),Z2409,Z3665⟩,⟨(R (R u14 Z695 14) u16 16),(R u101 (R u65 Z1704 65) 101),(R u116 (R u100 Z2693 100) 116),Z3858⟩,⟨(R (R Z1014 u28 28) u52 52),Z1957,(R u121 Z2944 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,(R Z2221 u108 108),Z3488⟩,⟨(R u14 (R u12 Z470 12) 14),(R u27 Z1558 27),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3719⟩,⟨(R (R Z824 u76 76) u78 78),Z1785,Z2790,Z3886⟩,⟨(R u85 Z1068 85),Z2009,(R u63 (R u57 Z3118 57) 63),Z4017⟩⟩,⟨⟨⟨Z173,Z4138,Z173,Z173⟩,Z1326,Z2330,Z3546⟩,⟨(R (R Z559 u76 76) u91 91),(R (R Z1627 u16 16) u28 28),(R (R Z2563 u52 52) u58 58),Z3774⟩,⟨Z899,(R (R u100 Z1866 100) u108 108),Z2829,Z3915⟩,⟨(R u85 Z1108 85),(R u100 Z2048 100),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4075,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1170 85),Z2117,Z3322⟩,⟨⟨Z335,(R Z4163 u62 62),Z335,Z335⟩,(R u21 Z1452 21),Z2387,Z3620⟩,⟨(R (R Z668 u69 69) u78 78),Z1655,(R u116 (R u100 Z2679 100) 116),Z3826⟩,⟨(R u27 Z956 27),(R u37 Z1907 37),(R u57 Z2926 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1213,Z2181,Z3432⟩,⟨(R u65 Z440 65),(R u14 Z1514 14),Z2417,Z3689⟩,⟨(R (R Z747 u11 11) u16 16),(R Z1734 u36 36),(R u37 (R u21 Z2716 21) 37),Z3862⟩,⟨(R u116 Z1028 116),(R u37 Z1961 37),(R u121 Z3039 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4125,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2291 37),Z3508⟩,⟨(R u12 Z474 12),(R u63 Z1563 63),(R Z2483 u108 108),Z3735⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),Z2797,Z3900⟩,⟨(R u21 Z1077 21),Z2025,(R Z3155 u127 127),Z4023⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4143,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1339 u122 122),(R u14 Z2342 14),Z3569⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2574,Z3783⟩,⟨Z906,(R u37 Z1878 37),(R Z2856 u127 127),Z3963⟩,⟨(R u85 Z1112 85),(R u100 Z2054 100),Z3302,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1189,(R (R Z2140 u44 44) u58 58),Z3329⟩,⟨(R Z348 u69 69),Z1470,(R u63 Z2394 63),Z3639⟩,⟨(R u14 Z678 14),Z1659,(R u116 Z2684 116),Z3830⟩,⟨(R Z986 u91 91),(R u37 Z1913 37),(R u121 Z2935 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4099 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1219,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3437⟩,⟨(R u65 Z449 65),Z1533,(R Z2434 u127 127),Z3696⟩,⟨Z757,(R u100 Z1751 100),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R u21 Z1057 21),(R u37 Z1971 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1280 121),(R u101 Z2310 101),Z3515⟩,⟨Z495,(R u27 Z1570 27),(R Z2487 u108 108),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),Z2806,Z3905⟩,⟨(R u21 Z1081 21),(R Z2033 u36 36),(R Z3206 u122 122),Z4027⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4148,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2356,Z3575⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1638,(R Z2592 u122 122),Z3789⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),Z2869,Z3968⟩,⟨(R u21 Z1133 21),Z2064,Z3306,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1195,Z2152,Z3337⟩,⟨Z403,(R u85 Z1493 85),Z2400,Z3649⟩,⟨(R u14 Z689 14),(R u37 (R u1 Z1678 1) 37),(R u116 (R u100 Z2689 100) 116),Z3835⟩,⟨Z995,(R u101 Z1937 101),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,Z1226,(R Z2217 u108 108),Z3458⟩,⟨(R u14 (R u12 Z460 12) 14),Z1544,(R (R Z2457 u16 16) u44 44),Z3713⟩,⟨Z811,Z1758,Z2765,Z3882⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R u116 Z3096 116),Z4011⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4134,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),Z3524⟩,⟨(R (R Z508 u76 76) u78 78),Z1582,Z2537,Z3761⟩,⟨Z894,Z1817,(R u63 Z2814 63),Z3910⟩,⟨(R u85 Z1103 85),(R u100 Z2044 100),(R u63 Z3227 63),Z4031⟩⟩,⟨⟨⟨Z305,(R Z4152 u62 62),Z305,Z305⟩,Z1431,Z2367,Z3591⟩,⟨(R u14 Z622 14),Z1644,(R (R Z2615 u52 52) u59 59),Z3811⟩,⟨Z934,(R u101 Z1892 101),(R Z2883 u64 64),Z3973⟩,⟨(R u21 Z1143 21),(R u57 Z2076 57),Z3310,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),(R u121 Z2100 121),Z3318⟩,⟨⟨Z332,(R Z4158 u62 62),Z332,Z332⟩,(R (R Z1444 u76 76) u91 91),Z2382,Z3617⟩,⟨Z660,Z1651,Z2646,Z3823⟩,⟨(R u27 Z945 27),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z3978⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,(R Z2168 u122 122),Z3395⟩,⟨(R Z429 u11 11),(R u14 Z1506 14),Z2412,Z3666⟩,⟨(R (R u14 Z697 14) u16 16),Z1712,(R u116 Z2695 116),Z3859⟩,⟨(R (R Z1015 u28 28) u52 52),Z1958,(R (R u121 Z2945 121) u122 122),Z3999⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2276,Z3496⟩,⟨(R u14 (R u12 Z471 12) 14),(R u27 Z1559 27),Z2465,Z3721⟩,⟨(R (R Z825 u76 76) u78 78),(R Z1787 u36 36),Z2793,Z3897⟩,⟨(R u85 Z1069 85),Z2011,(R u57 Z3124 57),Z4019⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4139 u62 62),(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1336 u122 122),(R u14 Z2333 14),Z3563⟩,⟨(R (R Z561 u76 76) u91 91),(R (R Z1628 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3775⟩,⟨Z901,(R u37 Z1874 37),Z2842,(R Z3916 u62 62)⟩,⟨(R u85 Z1109 85),Z2051,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,Z2122,Z3325⟩,⟨⟨Z336,(R Z4165 u62 62),Z336,Z336⟩,(R u21 Z1458 21),(R u63 Z2388 63),Z3632⟩,⟨(R (R Z669 u69 69) u78 78),Z1656,(R u116 (R u100 Z2681 100) 116),Z3827⟩,⟨Z959,(R u37 Z1908 37),(R u57 Z2927 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1216,(R (R Z2191 u44 44) u59 59),Z3433⟩,⟨(R u65 Z441 65),(R u14 Z1517 14),Z2421,Z3690⟩,⟨(R (R Z749 u11 11) u16 16),(R Z1735 u36 36),(R u37 (R u21 Z2719 21) 37),Z3863⟩,⟨(R u116 Z1034 116),(R u37 Z1962 37),Z3052,Z4003⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2299,Z3509⟩,⟨(R u12 Z475 12),(R u27 Z1565 27),(R Z2484 u108 108),Z3737⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1798 100),Z2799,Z3901⟩,⟨(R u21 Z1078 21),Z2026,Z3193,Z4024⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4144,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1340 u122 122),(R u14 Z2344 14),Z3570⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z1634,(R u116 Z2579 116),Z3784⟩,⟨Z920,(R u37 Z1879 37),Z2859,Z3964⟩,⟨Z1129,(R u100 Z2055 100),Z3303,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨(R Z379 u16 16),(R u85 Z1481 85),Z2395,Z3641⟩,⟨(R u14 Z680 14),(R u37 (R u1 Z1666 1) 37),(R u116 (R u100 Z2685 100) 116),Z3831⟩,⟨Z989,(R u101 Z1933 101),(R u121 Z2937 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4100 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1222,(R (R Z2196 u11 11) u59 59),Z3439⟩,⟨(R u65 Z450 65),Z1537,Z2435,Z3707⟩,⟨Z767,(R u100 Z1752 100),(R u101 (R u85 Z2745 85) 101),Z3875⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4008⟩⟩,⟨⟨⟨Z139,Z4130,Z139,Z139⟩,(R Z1282 u91 91),(R u101 Z2311 101),Z3517⟩,⟨Z505,(R u63 (R u27 Z1571 27) 63),Z2488,Z3758⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u63 Z2811 63),Z3907⟩,⟨(R u21 Z1083 21),(R Z2034 u36 36),(R Z3207 u122 122),Z4028⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4149,(R u14 Z262 14),(R u14 Z262 14)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2358,Z3577⟩,⟨Z618,Z1641,Z2594,Z3791⟩,⟨Z929,(R u101 Z1889 101),Z2875,Z3970⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),Z3307,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1196,Z2161,Z3339⟩,⟨Z404,Z1496,(R u63 Z2401 63),Z3651⟩,⟨(R u14 Z690 14),(R u101 (R u65 Z1692 65) 101),(R u116 (R u100 Z2690 100) 116),Z3840⟩,⟨Z1001,(R u101 Z1938 101),(R u121 Z2941 121),Z3995⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,Z1228,(R Z2218 u108 108),Z3460⟩,⟨(R u12 Z462 12),Z1553,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3715⟩,⟨Z812,Z1763,Z2766,Z3883⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),(R (R Z3101 u108 108) u122 122),Z4012⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4135,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),Z3525⟩,⟨(R (R Z511 u76 76) u78 78),Z1587,Z2541,Z3762⟩,⟨Z896,(R u116 (R u100 Z1847 100) 116),(R u63 Z2815 63),Z3911⟩,⟨(R u85 Z1105 85),Z2045,(R u63 Z3231 63),(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z308,Z4154,Z308,Z308⟩,Z1433,Z2369,Z3613⟩,⟨(R u14 Z625 14),Z1646,(R (R Z2616 u52 52) u59 59),Z3816⟩,⟨Z936,(R u101 Z1894 101),(R (R Z2884 u52 52) u64 64),Z3974⟩,⟨(R u21 Z1144 21),(R u57 Z2080 57),(R Z3311 u127 127),Z4068⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
