import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2752893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 7896134315035445444742) (lf 53332622934096)) (node (node (lf 9740061023700435124228) (lf 548894) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12684992677) (lf 5436465167) (lf 15638257833)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 46734747664404) (lf 679987)) (node (lf 120407060603027) (lf 17114325179) (lf 9224371956933029675162) (lf 3326211))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (lf 22542538801160) (lf 128107668971721) (lf 9445746397715736690848)) (node (node (lf 1155085) (lf 548899) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 14966972559) (lf 893035)) (node (node (lf 117110136283283) (lf 16644595832) (lf 117110136283283) (lf 117110136283283)) (lf 12416622761) (lf 51682885648406) (lf 2056315)) (node (lf 8117414155484147122316) (lf 1630403) (lf 6241820701) (lf 3211543))) (node (node (node (lf 10000375941) (lf 98965710602256) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 1695949) (lf 128108474425509)) (node (node (lf 43432789811215) (lf 876579) (lf 43432789811215) (lf 43432789811215)) (lf 11215841098488869093392) (lf 15101206735) (lf 1957999)) (node (node (lf 14429642899) (lf 14227955796) (lf 14429642899) (lf 14429642899)) (lf 12819325083) (lf 14564384981) (lf 8188166204)) (node (lf 417827) (lf 125907840344261) (lf 69825498701915) (lf 3326247))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 5167947789) (lf 495452590436827174)) (node (node (lf 7674638256168252850316) (lf 11275165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532083) (lf 6107603027) (lf 16040927441)) (node (node (lf 12416360585) (lf 139653010145376) (lf 12416360585) (lf 12416360585)) (lf 499741) (lf 9150593986187843240136) (lf 1153061709118423230)) (node (lf 88255274414894044026257412) (lf 56630687899719) (lf 105784551419033653416149022) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3211615) (lf 155655) (lf 155655)) (lf 11745435815) (lf 1646665) (lf 6510313552)) (node (node (lf 110510650499207) (lf 14362001438) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 7449862223) (lf 16712016101)) (node (node (lf 29139004465157) (lf 14362894422) (lf 29139004465157) (lf 29139004465157)) (lf 846776247694688404) (lf 121510330785941) (lf 2056371)) (node (lf 33537051025429) (lf 4161241136) (lf 53332555816989) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (lf 92919941079177) (lf 8560262138234951729288) (lf 106993846205060452603936802)) (node (node (lf 9887797121271134789636) (lf 13422362659) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11745419407) (lf 53331750412361) (lf 1941739)) (node (node (lf 12147925125) (lf 117661166649416) (lf 12147925125) (lf 12147925125)) (lf 16711622825) (lf 122610110881943) (lf 8523833435)) (node (lf 52231030431767) (lf 46734412161093) (lf 123709890977949) (lf 3326231))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (lf 483373) (lf 1695939) (lf 1062977070778040484)) (node (node (lf 113261375783055) (lf 16644333688) (lf 113261375783055) (lf 113261375783055)) (lf 11879686313) (lf 14027432137) (lf 13503584176538449985582)) (node (node (lf 14429642899) (lf 123159664394326) (lf 14429642899) (lf 14429642899)) (lf 9224227824150620029082) (lf 136903762043081) (lf 2089087)) (node (lf 1466531) (lf 125907571875973) (lf 53332690001951) (lf 3260715))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 14832771277) (lf 131407143297191)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 33538661834789) (lf 14430150867) (lf 15638077617)) (node (node (lf 14564139169) (lf 136354743648356) (lf 14564139169) (lf 14564139169)) (lf 103916399665309) (lf 6241869851) (lf 141304358969569)) (node (lf 99517145063557) (lf 56630687883271) (lf 140202833862875) (lf 3342661)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503515783) (lf 40136872591368) (lf 141302345490593)) (node (node (lf 9731907717) (lf 876574) (lf 9731907717) (lf 9731907717)) (lf 3288719399) (lf 14027448519) (lf 136904835899561)) (node (node (lf 10182836931262867980292) (lf 15302418532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12416508055) (lf 990910679573217428) (lf 137454121795762)) (node (lf 270231922305826828) (lf 507952) (lf 53332555767885) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (lf 128104984289447) (lf 630851) (lf 59930162520133)) (node (node (lf 112711552868493) (lf 14362001443) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 44535388905489) (lf 1941613)) (node (node (lf 117108525670533) (lf 13422649416) (lf 117108525670533) (lf 117108525670533)) (lf 16711622825) (lf 999917878962176198) (lf 17114816699)) (node (lf 10805813393) (lf 46734143692805) (lf 123709890863261) (lf 3227941))) (node (node (node (lf 1543577607) (lf 15771762704) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 1925339) (lf 1892455)) (node (node (lf 44533509398537) (lf 11274838056) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 14027432081) (lf 17114718415)) (node (node (lf 10805764233) (lf 15772336214) (lf 10805764233) (lf 10805764233)) (lf 499771) (lf 136904298930389) (lf 69827176546366)) (node (lf 55528357437477) (lf 125908377182341) (lf 69825364451415) (lf 3326257))) (node (node (node (lf 13356032135) (lf 10469859356) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 13758931085) (lf 1071984270166769830)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 32988906012708) (lf 14430134419) (lf 1153052362329948336)) (node (node (lf 972878685320429716) (lf 136354877866086) (lf 972878685320429716) (lf 972878685320429716)) (lf 1564735) (lf 14967087323) (lf 3162371)) (node (lf 125906229502117) (lf 118211393167559) (lf 140202699612375) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 110514274869385) (lf 9445746397716005191888)) (node (node (lf 11342585993) (lf 11274616867) (lf 11342585993) (lf 11342585993)) (lf 3154436111) (lf 14966972615) (lf 15638012073)) (node (node (lf 12147925139) (lf 1925187) (lf 12147925139) (lf 12147925139)) (lf 104465954128022) (lf 1761367) (lf 140754200363192)) (node (lf 121508719763613) (lf 581699) (lf 53332555702301) (lf 3227925))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (lf 101716705222793) (lf 745551) (lf 59380406698052)) (node (node (lf 918828891648401540) (lf 15301640227) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703017) (lf 12396644407632502292496) (lf 15906676941)) (node (node (lf 47830836371475) (lf 117661971955796) (lf 47830836371475) (lf 47830836371475)) (lf 4228341811) (lf 999917328870719638) (lf 8255283261)) (node (lf 123156108116112) (lf 97926090784102505085681668) (lf 995415378645057692) (lf 3211559))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 6241787981) (lf 60480052543558)) (node (node (lf 114908697043081) (lf 117659019165736) (lf 114908697043081) (lf 114908697043081)) (lf 11289668610479358230546) (lf 15101206673) (lf 140203773452463)) (node (node (lf 14563860617) (lf 126458870415456) (lf 14563860617) (lf 14563860617)) (lf 4094074909) (lf 16711885013) (lf 141304358756543)) (node (lf 55528894341157) (lf 8412670172895966150788) (lf 52232641437727) (lf 3162431))) (node (node (node (lf 40134925950983) (lf 286750) (lf 40134925950983) (lf 40134925950983)) (lf 11879686309) (lf 1695823) (lf 128108608659657)) (node (node (lf 12013723795) (lf 15772057652) (lf 12013723795) (lf 12013723795)) (lf 32988905898004) (lf 51132995624981) (lf 1007699)) (node (node (lf 32437673631771) (lf 17046683755) (lf 32437673631771) (lf 32437673631771)) (lf 8523341871) (lf 14967070931) (lf 3252619)) (node (lf 8412526037914533249156) (lf 127007083520135) (lf 1144037465621479630) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 8486430125394151096454) (lf 6510329948)) (node (node (lf 9740205138888510980100) (lf 1597470) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11611185293) (lf 6375989319) (lf 136904835915977)) (node (node (lf 29139004465171) (lf 14227767363) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163571364) (lf 414377900465750036) (lf 67076786634802)) (node (lf 119859250954395) (lf 17114325167) (lf 1810525) (lf 3350935))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 26391030841352) (lf 8560262142083443769540) (lf 9445746396616225063072)) (node (node (lf 15944059559941) (lf 1597475) (lf 15944059559941) (lf 15944059559941)) (lf 12819243183) (lf 16040714383) (lf 909419)) (node (node (lf 10537312389) (lf 17046683715) (lf 10537312389) (lf 10537312389)) (lf 1515701) (lf 47834259308566) (lf 1040507)) (node (lf 8117414157133615890572) (lf 1728707) (lf 6241755165) (lf 3227927))) (node (node (node (lf 11074117765) (lf 9664225296) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 1679555) (lf 128108474179749)) (node (node (lf 9961593105863934074886) (lf 1925155) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318524493969) (lf 123709085573265) (lf 69826438291535)) (node (node (lf 1237127) (lf 15772319828) (lf 1237127) (lf 1237127)) (lf 16845889723) (lf 123709622509769) (lf 8188035132)) (node (lf 811043) (lf 112713432342661) (lf 53332690034719) (lf 3162411))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 7315628109) (lf 131407277777095)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466515) (lf 5704933395) (lf 17248936145)) (node (node (lf 14563844233) (lf 126459138850916) (lf 14563844233) (lf 14563844233)) (lf 33538661785629) (lf 1794139) (lf 1153061708313116862)) (node (lf 99517413531813) (lf 47833655336967) (lf 105785658228184424664121374) (lf 3195205)))) (node (node (node (node (lf 286727) (lf 3244383) (lf 286727) (lf 286727)) (lf 11342766215) (lf 40136939708425) (lf 123710025212065)) (node (node (lf 11342520455) (lf 15033171998) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 6375989263) (lf 15638241481)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 846777897163456660) (lf 117112149942421) (lf 1859795)) (node (lf 51129237069845) (lf 4161241136) (lf 6241869909) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3260783) (lf 2483101701) (lf 2483101701)) (lf 128104447402149) (lf 8560262142083443769480) (lf 15504023779)) (node (node (lf 86321394720901) (lf 13423108168) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 44535523123217) (lf 1958123)) (node (node (lf 14295408773) (lf 123158724870216) (lf 14295408773) (lf 14295408773)) (lf 2039993) (lf 119311441649815) (lf 8523833403)) (node (lf 279240221072211982) (lf 55530505183301) (lf 121510733455517) (lf 3293467))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (lf 876589) (lf 1794255) (lf 1044961022799544484)) (node (node (lf 113261375774854) (lf 17046683683) (lf 113261375774854) (lf 113261375774854)) (lf 11879686289) (lf 114912724066449) (lf 17114718439)) (node (node (lf 14429642887) (lf 125358687682646) (lf 14429642887) (lf 14429642887)) (lf 1548349) (lf 14564384969) (lf 69827243663423)) (node (lf 1859747) (lf 125908377247941) (lf 69825498701903) (lf 3309867))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 15906513101) (lf 1071984270166999238)) (node (node (lf 3422724115) (lf 109963242962996) (lf 3422724115) (lf 3422724115)) (lf 33538661834773) (lf 14698586323) (lf 1153052362330144976)) (node (node (lf 14564139145) (lf 139653278580836) (lf 14564139145) (lf 14564139145)) (lf 103915996946589) (lf 6376087635) (lf 17249067233)) (node (lf 125906229469349) (lf 98530627489893313900199942) (lf 123710025162959) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 43985364631560) (lf 123709890961617)) (node (node (lf 110510650499205) (lf 1925150) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 14966989007) (lf 128108474212521)) (node (node (lf 10182981046450943836164) (lf 15435874371) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12819259559) (lf 972894631594852500) (lf 2039929)) (node (lf 414364153013288972) (lf 491568) (lf 6510321749) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 128104447402121) (lf 745549) (lf 59930162520101)) (node (node (lf 112710479093893) (lf 14362632278) (lf 112710479093893) (lf 112710479093893)) (lf 3288719401) (lf 53331750395921) (lf 7315693645)) (node (node (lf 117110136348821) (lf 15772221512) (lf 117110136348821) (lf 117110136348821)) (lf 4228358203) (lf 999917878962176150) (lf 16846119099)) (node (lf 15100813469) (lf 55530236715013) (lf 121510330736797) (lf 3260709))) (node (node (node (lf 2617319431) (lf 136349106503696) (lf 2617319431) (lf 2617319431)) (lf 876603) (lf 1053962173398220994) (lf 61029808365639)) (node (node (lf 360297316978098184) (lf 13087604776) (lf 360297316978098184) (lf 360297316978098184)) (lf 3959857203) (lf 15101206729) (lf 17114718383)) (node (node (lf 12416458903) (lf 136353804124246) (lf 12416458903) (lf 12416458903)) (lf 4094124085) (lf 15101272277) (lf 69827176415294)) (node (lf 29139809902597) (lf 7822338331541218279556) (lf 52232909938719) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 15771861020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 14832738445) (lf 1071983720075411622)) (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (lf 32988906012692) (lf 14698569875) (lf 1153052362061512880)) (node (node (lf 972878684649324680) (lf 139653412798566) (lf 972878684649324680) (lf 972878684649324680)) (lf 4228341791) (lf 14832853203) (lf 3187075)) (node (lf 125906229436549) (lf 127007486189767) (lf 140202699579599) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 119310502125705) (lf 8302034753247350751392)) (node (node (lf 13490069641) (lf 11275624488) (lf 13490069641) (lf 13490069641)) (lf 7449468967) (lf 16040714439) (lf 136904835670185)) (node (node (lf 14295408787) (lf 1597547) (lf 14295408787) (lf 14295408787)) (lf 101167016493206) (lf 52232641470535) (lf 140754200232120)) (node (lf 121506572181645) (lf 680003) (lf 6510321693) (lf 3277077))) (node (node (node (lf 10000343173) (lf 9663922192) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 876623) (lf 59380406698020)) (node (node (lf 918828892453707908) (lf 15302156388) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055115281) (lf 123709085573321) (lf 15906676909)) (node (node (lf 47830836371463) (lf 123159530176596) (lf 47830836371463) (lf 47830836371463)) (lf 12819341499) (lf 123709622509781) (lf 8255152189)) (node (lf 1335331) (lf 97926681079912863791333380) (lf 1008927826794610844) (lf 3227943))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 7315529805) (lf 60480052543526)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482931) (lf 8265082710607389065360) (lf 9372022478413690945710)) (node (node (lf 10805747849) (lf 15033262176) (lf 10805747849) (lf 10805747849)) (lf 499765) (lf 15101272265) (lf 140204578693311)) (node (lf 55528894275589) (lf 1630279) (lf 69825364418591) (lf 3277119))) (node (node (node (lf 40133315338245) (lf 1335326) (lf 40133315338245) (lf 40133315338245)) (lf 12685025453) (lf 5436465223) (lf 128108608659625)) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (lf 103915996995749) (lf 51132995510293) (lf 1007667)) (node (node (lf 50029859676187) (lf 17047576702) (lf 50029859676187) (lf 50029859676187)) (lf 8523341855) (lf 16846151899) (lf 3260675)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 1144037465621446862) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (lf 10846892702916925472774) (lf 8486466154191170060422) (lf 53332622934096)) (node (node (lf 9731907719) (lf 13422362654) (lf 9731907719) (lf 9731907719)) (lf 15906218149) (lf 7449731143) (lf 136904835915945)) (node (node (lf 46731190509587) (lf 14228676692) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163571348) (lf 50583239688212) (lf 2056419)) (node (lf 119859250946194) (lf 139650796044462) (lf 53332555817045) (lf 3178761))) (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030824968) (lf 7969930299079227113608) (lf 1859683)) (node (node (lf 42333143965709) (lf 1335363) (lf 42333143965709) (lf 42333143965709)) (lf 11879702671) (lf 8781650092566125265038) (lf 876643)) (node (node (lf 12147990677) (lf 17047249022) (lf 12147990677) (lf 12147990677)) (lf 16711622837) (lf 51682885550102) (lf 1007707)) (node (lf 34636696870935) (lf 1859779) (lf 105180088500219139439820828) (lf 3277079))) (node (node (node (lf 13221601413) (lf 109960827043856) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 1794253) (lf 130307497435301)) (node (node (lf 113809185431687) (lf 1335403) (lf 113809185431687) (lf 113809185431687)) (lf 11879702697) (lf 14027448465) (lf 69826438291503)) (node (node (lf 14429642887) (lf 136353669906516) (lf 14429642887) (lf 14429642887)) (lf 12550824091) (lf 136904298930391) (lf 67077457805372)) (node (lf 1351843) (lf 125908377215173) (lf 53332690001999) (lf 3195179))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 3984911095072614285324) (lf 131407277777063)) (node (node (lf 7674638256168252833928) (lf 139649252048936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 6107619411) (lf 17248936113)) (node (node (lf 14564139157) (lf 15301697636) (lf 14564139157) (lf 14564139157)) (lf 4094074925) (lf 6376104027) (lf 1148555359906676926)) (node (lf 95119098552453) (lf 56629748359175) (lf 105785658223678075989245982) (lf 3227973)))) (node (node (node (node (lf 548871) (lf 3277151) (lf 548871) (lf 548871)) (lf 15503532199) (lf 44535120437257) (lf 123710025179297)) (node (node (lf 13490004103) (lf 15301640222) (lf 13490004103) (lf 13490004103)) (lf 8707709976289488437388) (lf 7449731087) (lf 15638241449)) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (lf 12819308711) (lf 119311307415701) (lf 1859763)) (node (lf 51129237020685) (lf 507964) (lf 51133398294557) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (lf 101716705222823) (lf 8560262142083443753096) (lf 8634112179769926238370)) (node (node (lf 95118293082253) (lf 14227767331) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 53331750412305) (lf 1925347)) (node (node (lf 14295670933) (lf 125357748158536) (lf 14295670933) (lf 14295670933)) (lf 12416622761) (lf 118211661586583) (lf 8255135803)) (node (lf 423372451913875470) (lf 42336097181701) (lf 123709890928845) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 125353990062096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385059) (lf 1925327) (lf 1062975421309026468)) (node (node (lf 1187857) (lf 17046986878) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 15101206733) (lf 16040911055)) (node (node (lf 10805764245) (lf 126458199326806) (lf 10805764245) (lf 10805764245)) (lf 4094124085) (lf 16711885015) (lf 69826438225983)) (node (lf 1351717) (lf 117111747289221) (lf 53332689936415) (lf 3326251))) (node (node (node (lf 11208417415) (lf 125354795368476) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 14832738501) (lf 1071984270166999206)) (node (node (lf 5570207763) (lf 116560312827956) (lf 5570207763) (lf 5570207763)) (lf 29140480991253) (lf 14295916691) (lf 1153052362330144944)) (node (node (lf 828750302433935496) (lf 15435915366) (lf 828750302433935496) (lf 828750302433935496)) (lf 103916332548268) (lf 8255168603) (lf 17249018081)) (node (lf 125905424130181) (lf 98531217785703672605851654) (lf 140202833862871) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 43985364615176) (lf 141302345474209)) (node (node (lf 11342520453) (lf 16643981342) (lf 11342520453) (lf 11342520453)) (lf 7449485359) (lf 16040730831) (lf 16712016073)) (node (node (lf 10182981059645083369476) (lf 15436636262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12819161239) (lf 990909030104334484) (lf 141303956054201)) (node (lf 103914386186381) (lf 1597507) (lf 53332555767837) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 876621) (lf 55531981545509)) (node (node (lf 112711552835717) (lf 15033172003) (lf 112711552835717) (lf 112711552835717)) (lf 26941189333009) (lf 53331750363153) (lf 7315693613)) (node (node (lf 117110136283269) (lf 136352864600136) (lf 117110136283269) (lf 117110136283269)) (lf 4094124083) (lf 972895731106496662) (lf 1144052309766652090)) (node (lf 123705863938193) (lf 55531042086981) (lf 1008927827197329564) (lf 3309861))) (node (node (node (lf 4764803079) (lf 139647641436176) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 1679437) (lf 56631493189671)) (node (node (lf 360314359609671692) (lf 109962437656616) (lf 360314359609671692) (lf 360314359609671692)) (lf 3557187603) (lf 123709085524113) (lf 16040714415)) (node (node (lf 14563942551) (lf 139652339056726) (lf 14563942551) (lf 14563942551)) (lf 4094124061) (lf 136903762026697) (lf 69826371108926)) (node (lf 55528894308389) (lf 8412634141899923931268) (lf 69825364451359) (lf 3277107))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 15906480269) (lf 15638257893)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 29140413874196) (lf 8043744303020015894674) (lf 1153051262549885104)) (node (node (lf 972878685320429704) (lf 16643981419) (lf 972878685320429704) (lf 972878685320429704)) (lf 8523341883) (lf 16846135515) (lf 3195139)) (node (lf 6641602578041397330052) (lf 127008023060679) (lf 1008928926708973774) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 128106595147913) (lf 9445746397716005191840)) (node (node (lf 13490266249) (lf 12080021539) (lf 13490266249) (lf 13490266249)) (lf 4228243471) (lf 13893165199) (lf 9150634525732254580904)) (node (node (lf 99516339626131) (lf 1925315) (lf 99516339626131) (lf 99516339626131)) (lf 104465954029718) (lf 52232641372183) (lf 136904768684216)) (node (lf 6936696433977169445004) (lf 811075) (lf 6241820749) (lf 3293461))) (node (node (node (lf 11074084997) (lf 9663963152) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 745539) (lf 55531914428452)) (node (node (lf 17043571204103) (lf 15435874339) (lf 17043571204103) (lf 17043571204103)) (lf 3288702993) (lf 14027448521) (lf 15906480301)) (node (node (lf 1252017190627065862) (lf 125358553464916) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12685107355) (lf 119311441764553) (lf 7315628093)) (node (lf 303139) (lf 97926681115943859833552900) (lf 1826911) (lf 3260711))) (node (node (node (lf 2582715319200744800263) (lf 92369446043676) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1433763) (lf 6241755205) (lf 56631426072614)) (node (node (lf 7674566190327676371080) (lf 125355600674856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 1728595) (lf 17248936173)) (node (node (lf 12416458901) (lf 15772418144) (lf 12416458901) (lf 12416458901)) (lf 4094009373) (lf 16711950553) (lf 1153061709118554334)) (node (lf 88253503491431971867082756) (lf 47834058006599) (lf 69825364353055) (lf 3326271))) (node (node (node (lf 40134925950981) (lf 11274616862) (lf 40134925950981) (lf 40134925950981)) (lf 11879686285) (lf 6376005711) (lf 16712016103)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 99517816152213) (lf 50583239802948) (lf 811091)) (node (node (lf 10404369013426366930962) (lf 139654620758136) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823216705567) (lf 14967070875) (lf 3293443)) (node (lf 1368103) (lf 118211393151111) (lf 1843297) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3178845) (lf 548869) (lf 548869)) (lf 10847144907794593103878) (lf 8486466157489704943750) (lf 6510329936)) (node (node (lf 92918464454791) (lf 14227767326) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 5302181903) (lf 128108608430249)) (node (node (lf 46732801122323) (lf 14362001475) (lf 46732801122323) (lf 46732801122323)) (lf 828761849185206420) (lf 119311307530389) (lf 2056403)) (node (lf 1286173) (lf 4228358193) (lf 6510321755) (lf 3211529))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 8560226109437932765320) (lf 6913040483)) (node (node (lf 9887797121270329483268) (lf 1597603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 1712209) (lf 1007723)) (node (node (lf 14295474325) (lf 116561655005256) (lf 14295474325) (lf 14295474325)) (lf 1515689) (lf 122610110881991) (lf 1007675)) (node (lf 52231030431771) (lf 1613893) (lf 123709890978005) (lf 3293463))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 1925325) (lf 1062977070778040516)) (node (node (lf 113811198713999) (lf 1925283) (lf 113811198713999) (lf 113811198713999)) (lf 11879702673) (lf 123709085556937) (lf 13503516619794991923246)) (node (node (lf 1761431) (lf 139652204838996) (lf 1761431) (lf 1761431)) (lf 16845856923) (lf 15101272279) (lf 7248511036)) (node (lf 1368227) (lf 117111478853765) (lf 69825498701911) (lf 3244331))) (node (node (node (lf 10134610055) (lf 116558702215196) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 14027432133) (lf 128108608413863)) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 5839151123) (lf 17248886961)) (node (node (lf 14563942537) (lf 15772450916) (lf 14563942537) (lf 14563942537)) (lf 4094074909) (lf 8255152219) (lf 17249067257)) (node (lf 125905692598437) (lf 56630687948871) (lf 123710025195735) (lf 3293509)))) (node (node (node (node (lf 548883) (lf 3293535) (lf 548883) (lf 548883)) (lf 15503581351) (lf 43985364631620) (lf 123710025113761)) (node (node (lf 110512261111943) (lf 15435874334) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 4058707078566841466894) (lf 136904835899593)) (node (node (lf 46732801122309) (lf 15301640259) (lf 46732801122309) (lf 46732801122309)) (lf 12819308695) (lf 990910679573217476) (lf 1728691)) (node (lf 51131384569877) (lf 4161241136) (lf 6241869853) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (lf 97318121824393) (lf 647245) (lf 1876069)) (node (node (lf 112710479126669) (lf 14228414548) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 53331750395977) (lf 2056427)) (node (node (lf 99516339626117) (lf 126457259802696) (lf 99516339626117) (lf 99516339626117)) (lf 16711622837) (lf 122609976533143) (lf 17114816731)) (node (lf 423372451913842702) (lf 55531042054213) (lf 123709890928797) (lf 3195173))) (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 483375) (lf 1794243) (lf 1062977070777794724)) (node (node (lf 44533509398541) (lf 98967321215016) (lf 44533509398541) (lf 44533509398541)) (lf 797232803100295312) (lf 123709085556881) (lf 16040911023)) (node (node (lf 14563860629) (lf 14362173526) (lf 14563860629) (lf 14563860629)) (lf 4094124061) (lf 123709622493385) (lf 69827176546398)) (node (lf 29140078370853) (lf 125907840311429) (lf 69825498701855) (lf 3178801))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 15906480325) (lf 1044962122311188646)) (node (node (lf 3422740499) (lf 117659824472116) (lf 3422740499) (lf 3422740499)) (lf 33538661720085) (lf 14698602707) (lf 1071986469257216176)) (node (node (lf 972865490509791368) (lf 15772467302) (lf 972865490509791368) (lf 972865490509791368)) (lf 103916332482716) (lf 4501428942933745877018) (lf 141304291852512)) (node (lf 99517413499013) (lf 98531217821735768159698950) (lf 140202833862863) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 119310502125765) (lf 141302345441441)) (node (node (lf 13490004101) (lf 17046683678) (lf 13490004101) (lf 13490004101)) (lf 4228243495) (lf 14027448463) (lf 16712016041)) (node (node (lf 10537312403) (lf 876611) (lf 10537312403) (lf 10537312403)) (lf 104465954128038) (lf 990910679573102740) (lf 140754200363224)) (node (lf 88521223348365) (lf 565315) (lf 6510321741) (lf 3178773))) (node (node (node (lf 2508919334607006007301) (lf 3219847) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716168319113) (lf 647235) (lf 59930162274341)) (node (node (lf 112711552966797) (lf 15033720928) (lf 112711552966797) (lf 112711552966797)) (lf 3288719377) (lf 12396576851988690042896) (lf 13429720636300764741676)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 4094124059) (lf 999917878962077846) (lf 8255283293)) (node (lf 15100813457) (lf 55531042021381) (lf 1008927827197264028) (lf 3326245))) (node (node (node (lf 2617434119) (lf 10469228572) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 5436448837) (lf 61029808136231)) (node (node (lf 360314359609671688) (lf 116559507521576) (lf 360314359609671688) (lf 360314359609671688)) (lf 3959840787) (lf 14027399313) (lf 140203773452495)) (node (node (lf 12416376969) (lf 125359358771296) (lf 12416376969) (lf 12416376969)) (lf 4094074925) (lf 14564368585) (lf 141304358985951)) (node (lf 55528088969221) (lf 8412670170696942895236) (lf 69825364418639) (lf 3309875))) (node (node (node (lf 40133315338247) (lf 139648446742556) (lf 40133315338247) (lf 40133315338247)) (lf 3984766962290204639244) (lf 8707854109071898083468) (lf 136904835916005)) (node (node (lf 10403111059) (lf 12080472116) (lf 10403111059) (lf 10403111059)) (lf 270245118056103956) (lf 1744981) (lf 1007715)) (node (node (lf 972878685320413320) (lf 16644923512) (lf 972878685320413320) (lf 972878685320413320)) (lf 4228243487) (lf 14832853147) (lf 3227907)) (node (lf 8412490009117514285188) (lf 118210990497927) (lf 1144037465621479638) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (lf 26391030841380) (lf 119310502109321) (lf 9445746397716005126304)) (node (node (lf 7379454313395251101828) (lf 12080930868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 16040845519) (lf 1925227)) (node (node (lf 117108525670547) (lf 16643981379) (lf 117108525670547) (lf 117108525670547)) (lf 104465551376534) (lf 51682885648454) (lf 1153058409375531192)) (node (lf 8117288054694580748428) (lf 1614019) (lf 51132995575837) (lf 3326229))) (node (node (node (lf 13221568645) (lf 92368640737296) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 59380406452260)) (node (node (lf 25840603766799) (lf 15436374118) (lf 25840603766799) (lf 25840603766799)) (lf 3288670225) (lf 114912858284177) (lf 1067481769849749676)) (node (node (lf 1237139) (lf 126458065109076) (lf 1237139) (lf 1237139)) (lf 16845873339) (lf 136903762043093) (lf 8188166236)) (node (lf 319523) (lf 117111747322053) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 9597689991) (lf 98966515908636) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 7315497029) (lf 60480052314150)) (node (node (lf 7674638247921714299016) (lf 126455112319016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 5839167571) (lf 16040960209)) (node (node (lf 14563942549) (lf 136354475212896) (lf 14563942549) (lf 14563942549)) (lf 499757) (lf 16711885001) (lf 1153061709118554302)) (node (lf 88255274378863047984037892) (lf 56630151028807) (lf 105785658228184424664186958) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 12080021534) (lf 40134926016521) (lf 40134926016521)) (lf 15906250925) (lf 7449747535) (lf 15638257865)) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 50583239802900) (lf 811059)) (node (lf 102814874558611) (lf 11732696719070832476190) (lf 14698569883) (lf 3318163)) (node (lf 25841275035655) (lf 127008023044231) (lf 53332690051153) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x147a4bfc3e10a3d 0xc2a4c0c3e70b8a 0x7be09781ef06d6 0xc2a4c1c2db0631) (w 0x1d4a4c2c12f03d2 0x137c29049878e46 0x1cfc37c84fc9313 0x263637c87529317)) (q (w 0x14924c7c4710171 0x17cc29849918b92 0x26561f085249327 0x6824cbc5970c05) (w 0x19b24ccc47108da 0x1c1c3ae499b8e1a 0x68c19e8184933b 0x1c04290499f833e))) (q (q (w 0x268e38385109343 0x924d2c4df09fd 0x1d0a4d3c1190252 0xfc429b49a98e46) (w 0xf1c28949ab8bd6 0x20b43de49ad826a 0x26be31386588f7b 0x26c62ac855f124d)) (q (w 0x26c449a85571289 0x157c2ae892a9367 0x257c2ad8934936b 0x155c47649b5936a) (w 0x4b428849b791d6 0x26ee26f851e9373 0x236a4dec8370fed 0x24ea4dfc8d70aa6)))) (q (q (q (w 0x249a4e0c92b0aae 0x27064e0855b0aa6 0x191a4e1c6fd0c79 0xfd429a49c58d26) (w 0x272637c874e938f 0x156c4b049cb8a3e 0x156c44549cd926e 0x259c13349cf910a)) (q (w 0x27460e281e303d6 0x4f24e9c3f70a6d 0x4b443349d58f42 0xefc28b49d790be) (w 0x276e269862293b3 0x2776432855b10d5 0x277e46b812d119d 0x251a3bfc77f0f4d))) (q (q (w 0x1ff23d3c8fd025a 0x95421f87cb1022 0x278e105831a93c3 0x272a4f2c2df0609) (w 0x92246c487091a 0x78c18549cb87ee 0x9543c187cc93cf 0x27a627485108f9b)) (q (w 0xc624f5c20b0639 0x1bfc31e49ed85c6 0x27c61b8839093df 0x23b24f9c8330f45) (w 0x275e4eb8125024e 0x233a4fac2db0609 0x10aa4fbc323064e 0x202a4fcc42908ce))))) (q (q (q (q (w 0x1ea23d1c7a31066 0x202e09e87a98f06 0x924fdc27904cd 0x254a490c8c91242) (w 0x24a24fec54b0abe 0x27f64fe89350a9a 0xefc2d9811f0a2d 0x2806171802493ff)) (q (w 0x99a501c20d0ce1 0xe844e54a058702 0x281e0d9888a9397 0x28260e281c70481) (w 0x274a505c4df0a01 0x6cc0b749d38bce 0x283e3948752941b 0x1402508c70f0635))) (q (q (w 0x1f2c12a4a138e02 0x285623786ea8f97 0x8341fc8a010635 0x15c423684529403) (w 0x285e31086230932 0x160627981810b01 0x9250cc98d0a41 0x504441c87b1106)) (q (w 0xc6a50dc889028a 0x9250ec1c70392 0x287e4928143027e 0xbe2510c35905e5) (w 0x1d9c4aa4a2383aa 0x289e2ba8710944b 0x5ba514c5b313b1 0x1c8c5124a2b8136)))) (q (q (q (w 0xac41c94a258e86 0x28be3908742945b 0x5da518c35b1351 0xafc4234a338246) (w 0x28de3b38946946b 0x192a51cc8350f85 0x28e43c74a3b878a 0x1c42053c0a704aa)) (q (w 0x1324216478f8e66 0x1d0a51ec3bf1473 0xc9438e4a3f8df6 0x290e38082f29483) (w 0x180a522c5c70a3d 0x26f44144a478b8e 0x292e3638a49887e 0x143a526c1cd043d))) (q (q (w 0xd841c94a4f8b06 0x294e3b3871694a3 0x1dda52ac37b0721 0x443e38a579066) (w 0x296e2c1851494b3 0x10fc0088a570ff1 0x2976358874094af 0x18ea52fc8330ff1)) (q (w 0xb6c1834a618dee 0x299626f8a4494c7 0x32a533c34b0609 0x75431e4a698552) (w 0x1e063c1878094d7 0x14123c1c2df01fd 0x1bf431c4a6d8202 0x1ac439f4a6f89fa)))))) (q (q (q (q (q (w 0x29ce170871094e3 0x279253ac4ef0e66 0xb8413349e5823a 0x29e6391873e94ef) (w 0x29ee2ca810d09fd 0xbca53ec1cd05e9 0x164c3014a7f86b6 0x1baa541c5bd1503)) (q (w 0x1afc542c6f304fe 0x1cc41334a878dd6 0x2a2e1ad83929513 0x1822546c3af09f9) (w 0x1ddc0084a8f894e 0xebc28247778ef2 0xbd438084fe8ef3 0x180c2e7887e9523))) (q (q (w 0x1e3e277878e9527 0x2a5647583af11e5 0xe4254bc45f0e7d 0x29dc18c4a998562) (w 0xf5a54dc1c7041e 0xb6c1814a9d8096 0x2a8625a8840953f 0x2a6c17083430e21)) (q (w 0x2a6e10781c704ce 0x952551c3710ea1 0x7c454f4a5994b2 0x2a9e1928a62954b) (w 0xbca554c4b50c11 0x1f1c12a4aab8df6 0x2ab61b887648f8f 0x10fa557c6f70c71)))) (q (q (q (w 0xda413347f98ff2 0x1be43a1436986d6 0x1412559c4fd1563 0x11c1824ab58b2a) (w 0x2ae61408304956f 0x68a146c0ad0519 0xc9454f4abb8156 0x2afe1928982957b)) (q (w 0x13f2560c3a70a01 0x1dc40084ac38b22 0x165430147718ee6 0x2b1609b85248ee7) (w 0x2a22563c5c910fd 0xd841c64a898d5e 0x1be41b087429593 0xdec4444acb89fe))) (q (q (w 0x2b3e26f8522959b 0x2b4608085830a21 0x192a569c5550e39 0xd6c3a04ad587a2) (w 0x29761ad8a5c95af 0xbca56cc0ad01c1 0xb441794adb947e 0x2b7e168831895bb)) (q (w 0x1c42570c2cb01c1 0x1c72571c4ed05c6 0x2b9619586670a9a 0x1c72573c09101b9) (w 0xafc52a4ae98ab2 0x2bb62af871c95d7 0xbc2577c10d05e5 0xdec3a94af186b6))))) (q (q (q (q (w 0x2bd62c98a3095e7 0x199c1958ae9110d 0x2be61988ae895ef 0x14ca57bcaf515ed) (w 0xcac5744afb89d2 0xd1c1a2871095fb 0x2bfe3918af2868b 0x2bde57b8b018b9e)) (q (w 0x225c581c5c90a3d 0x15344aa84df160b 0xcac574871d128e 0x2bde33383db15ee) (w 0x26f621f89bd1011 0x2ac57345e58bca 0x2c1e19e836c95cf 0x2c2639883810ec9))) (q (q (w 0x148a585c09d02ed 0x1d9c57b4b0d826e 0x2c3e15f839295ef 0x1c72588c6f90a3d) (w 0x2c562a68b138656 0x23b41ed8ac71375 0x23bc333832b15d2 0xdba4ddcaf715ca)) (q (w 0x291c51b4af78502 0x83c1b488670b36 0xe84200844d038e 0x2ba4572893900e2) (w 0x26ec520855f0656 0x164c5124b178cce 0x2c6607d84f4944b 0x137c582ca651609)))) (q (q (q (w 0xd2c58b8767144a 0xcac4dd89a713ea 0xe841ed81c715ca 0xcac38c49a780e2) (w 0x269c512c6671377 0x2b961928718934f 0x28944d3876d12c1 0x192c2378648962f)) (q (w 0x2c761d385169637 0x2c5a58fc4910c35 0x144a512ca250ece 0x176c5794b1789d2) (w 0x2c8e2d087429643 0x2c9617a86ff0c75 0x434593c5a11349 0x2cae29f871c9653))) (q (q (w 0x1ab448e8b190e21 0x196258cc6af08a2 0x1c6a596c5230dfa 0x168427f4b2f8a8a) (w 0x5e40bd89e09663 0x5ee3b6871882f3 0x2cce12b82590709 0x99a59ac0ad0345)) (q (w 0xcec1b746d98db2 0xb6c55b8abc966f 0x13bc2f38530956f 0x5242788534957b) (w 0x2cee0a489209673 0x2cf637886650de9 0x2c8a3f1c8370fc5 0x7dc1814b238e46))))))) (q (q (q (q (q (q (w 0xc6a59fc25905ba 0x27825a0c06f00e2 0x19725a1c6c30d8a 0x18ac3364b458dfa) (w 0x2d26341871c968f 0x5d25a5c2a70425 0x2d045a54b4d80c6 0x51c29a831b0632)) (q (w 0x5dc01e83069697 0x1a544994b4f8252 0x2d4e260862096a3 0x2d2c5aac1471439) (w 0x13042f586209697 0x2d6634a892696af 0x19ca5adc0971465 0x261a5aec6c107b6))) (q (q (w 0x199c18d4b5f86e2 0xc6a5b0c1470a6a 0x5c25b1c1fd026e 0x2bda5b2c1750076) (w 0x2bde18383050676 0xc5a5b3c1250615 0x14ec57d4b69841e 0x2db61d3863c96d7)) (q (w 0x27ea5b7c3e10a45 0x4b428949fb8546 0x2dce2ed898896e3 0x2dc25bac70d060d) (w 0x1e040084b7789d2 0x2de62f685368f03 0x25425bdc27f0c99 0x4dc0a3889316e6)))) (q (q (q (w 0x2df6108831a96e7 0x197a5bfc4df16dd 0xcec1c24b8187c2 0x1b4c36582129707) (w 0x28125c2c75f062e 0x97c1b74a058706 0x2e262d08746970f 0xc5a5c5c1f3060d)) (q (w 0xa9c18d4b8d8556 0x196a153c2db1306 0xa9c5c14b8f8c4e 0x2ae41834b919306) (w 0x2e4e2f685329573 0x2c8a5cac33f0e21 0x28144c14b9786c2 0x2e6e26c80e49733))) (q (q (w 0xf845cec6270cb9 0x2e863918b20973f 0x2e8e16d8b910609 0x7da5d2ca890ebd) (w 0x2e9e1838513078a 0x2ea6269867f0855 0x2eae031806901b5 0x191a5d6c06d062d)) (q (w 0x2cc25d7c6b90782 0x1c243af4b31821a 0x2ece315866a9763 0x1d425dac03f0a25) (w 0xfe45d44bb78e46 0x2eee1b08b0e9773 0x1d8c3b086d31511 0x2efe1b08864977b))))) (q (q (q (q (w 0xeec21f8a5f0fc9 0x10c14181f694bf 0x263e022898e9783 0x2f02534c06914d1) (w 0x1abc39a4bc1838a 0x1b6e35586da8e6b 0x100a203c3a1080d 0xe9431644038742)) (q (w 0x10061d084008c5b 0xf6227ac3a309e9 0xe7c1e943d9873e 0xf561cf83d487a7) (w 0x26aa1ebc39f07ad 0x71c10949ab8a86 0x10161d084048427 0x7da35fc6a90d7d))) (q (q (w 0x7140fa41f7838a 0x7e60e281f883eb 0x2a720fdc1c503f5 0x15045bb4a9d873e) (w 0x27ee0e289fa96ef 0x81235bc6a10d6d 0x6fc1034205837e 0xb660e082d8840f)) (q (w 0xeea1dec3970779 0xe641f543bb872e 0xfbe1cc83ee87d7 0x7721f6c39907d9) (w 0x1a8c36441dd837a 0xee61cb83b88d93 0x18a2363c6a30d8d 0x6f40ef46298d4a)))) (q (q (q (w 0x7860de81e083bf 0x2ada50fc8cd143d 0x6c45734ab7864a 0x285e1cf8a1695cf) (w 0x280259fc263167d 0x175c2464a018742 0x2f0e2cd8602891b 0x425a1c6a31685)) (q (w 0x1dd4008477d8efa 0x463bd80108eeb 0x9523bdc7c304a9 0x1f2412a47c38f8a) (w 0x1f163e982d884ab 0xb623e4c7d505b1 0x1fd421f42d98fae 0x1f563fb843e8fa7))) (q (q (w 0x10fa3ebc7fb087d 0x1ffc21f47f58ffa 0x1fde40b8628887f 0x18a23fdc81b0c51) (w 0x205431447fd9032 0x1f6641a87d88c53 0x1dea3ffc835104d 0x20d43e9477b906a)) (q (w 0x18a641a86288fa7 0x207a3d7c8370f5d 0x20dc3ba4815906e 0x1f0e41b87c28eeb) (w 0x1e223eac8370fa9 0x20cc3cc47899066 0x1ec641987b08f33 0x1f923ddc8330f75)))))) (q (q (q (q (q (w 0x20cc3f647e59066 0x1f1641987c48fdb 0x1eca3fbc8330fed 0x20b441547b3905a) (w 0x1fbe41687ee902f 0x952008c82d0021 0x20b43eb4255905a 0x1e2e408878a8faf)) (q (w 0x1e4a3c8c8110f21 0x20443ce47939022 0x1eae40887aa8f3b 0x1fc23f3c8110fcd) (w 0x204440247f19022 0x203e408880e900b 0x1fd23bec8110ef9 0x1f7c3ee47f59022))) (q (q (w 0x1e563ef87948fbb 0x1f023dbc7df0f6d 0x1f7c3c647c18fbe 0x1e7e3ef879e8f1b) (w 0x923e8c7df0fa1 0x112401247df923a 0xe8e1d180248893 0x921cfc39f0049)) (q (w 0x246c01248119146 0xe561ca80249033 0x921d0c3a10049 0x110c01243a5874a) (w 0x113e22780248887 0x9240dc8d30049 0x2404012481f9222 0x20ae4828024904f)))) (q (q (q (w 0x92416c9250049 0x245401248339212 0x20de4868024906b 0x92451c8e90049) (w 0x8c229402590c6 0x218e45384528047 0x114a00cc01908a5 0x231c431401f803e)) (q (w 0x1f7e46387de88a7 0x2042316c1cb0c59 0x231440c48118376 0xe5645283949033) (w 0x1fea1d2c1cb0749 0x70c3fe47fb8386 0x18a60e186288ffb 0x206a3fbc1c30fed))) (q (q (w 0x22ec40f481b9136 0x209e4558826903f 0x20b2415c8af1055 0x22cc419482d919a) (w 0x20d645f88349067 0x228a41bc8b7106d 0x216c0124863913e 0x228e37f82f4804b)) (q (w 0x1932453c1d51649 0x160c38587470d62 0xbc2469c5170a26 0x24060ea88e993de) (w 0x2962482c08d1771 0x74c484c2d505a6 0x10b2486c2f905e6 0x134c488c68b078a))))) (q (q (q (q (w 0x2ae401e81f6922b 0x8c490491b860e 0x24764bb8019003e 0x1a2c26983c90859) (w 0x50c09f839e924b 0x50c09f8920964b 0x2f16106866e9773 0x2f1e35c84cd0dd5)) (q (w 0x2f262f485ef003d 0x1cc455c836f0609 0xb7c18347318e12 0x281418c4bcb83d6) (w 0x2f3e1bd838c979b 0x14025e8c3590725 0x50c18c4bd3821a 0x134c34c842a97ab))) (q (q (w 0x2f661ac8bce97af 0x2f6e47583e111e9 0x149427383e30eed 0x12c42324bdd8a42) (w 0x1acc2d183ab014a 0x17642e987f4814b 0x25ac1d7893688cb 0x2c941d0842897bf)) (q (w 0xc1a5f0c13f0286 0x2f9616d8be383d2 0x2f9e1ad836110bd 0x2fa6508820b0745) (w 0x2fae2f784c10c31 0x27ea5f6c4ed073d 0x90c12083170702 0x83436586811336)))) (q (q (q (w 0x1b2c340899a97df 0x50c09f881a97e3 0x50c09f886297e7 0x2fde106866c97eb) (w 0x160c3014bf98d96 0x2ff61d3851497f7 0x2eae0a58bab0635 0xb74181c0470605)) (q (w 0x2f040d142dd967e 0x1bdc39f4b3f8616 0x138452b4bff8c76 0x73431e4a5789c6) (w 0x13f408086fd0616 0x284c1794c018a0a 0x8041018a589427 0x30160fe821e9807))) (q (q (w 0x283a603c07501c9 0x4744154a0f8b82 0x302e2e186029813 0x30360df81bd043d) (w 0x13f2607c1010a01 0x17043014c118b0a 0x16146054c138b0a 0x305e3188702982b)) (q (w 0x2ea60cc5cf1129 0x12c1ea4c1b88e2 0x307e1f88992983b 0x20b2610c1350a21) (w 0x308e4bd8019003e 0x32a1bec37d0ea5 0x40452d4c258946 0x309e2c9860894b7)))))))) (q (q (q (q (q (q (q (w 0x30a635086a70e81 0x1442615c6a70e7d 0x1c9c3a14c2d8a7a 0x2cea1aac355185f) (w 0xa543a84b3b8296 0xe5c27e4c318526 0xa543aa4c338736 0xb6c1844c358526)) (q (w 0x30e63bd87ce986f 0x12dc400c7d31001 0x30f61fa85309877 0xcc1dc87810fd1) (w 0x6a41c64c3f872e 0x310e352863a9883 0x311619c87c50f8d 0x30aa3e8c7d1087d))) (q (q (w 0x189c3814c2b8d42 0x31261368746988f 0x312e35983b514dd 0x1972626c351185d) (w 0xa445c74c4f80b2 0x189c31d4c51852a 0x3156244865898a7 0x15c6274c578906)) (q (w 0x316636586f2989f 0x18fa62dc6270c71 0x30b262ec45d08c6 0x1a8c3a74c2d89d2) (w 0x1cac3a94c5f8d4e 0x118c31c4c6186ea 0x319626b86ee98c7 0x19fc633c3f50cd5)))) (q (q (q (w 0x189c6274c698d96 0x31b6274851498d7 0xdc4637c34b0719 0x181c23f874e98e3) (w 0x1a846214c738b96 0x1ad413687409887 0x31de1ba838c98eb 0x31e639b86330e05)) (q (w 0xe7a557caaf0e81 0x1cf431f4c7b8096 0xd441b9838c98fb 0x3206018822098ff) (w 0x1d92624c26f1891 0x1b2c3384c838d96 0x13a40998514990b 0x31ee0e28c7a990f))) (q (q (w 0x29be22b845b14dd 0xe42644c7210ec9 0x6a41c84c8b86ee 0x1a843528638991b) (w 0x32463958750991f 0x324e289846d0b6d 0xe82551c6c11545 0x116c4c54c958046)) (q (w 0x208c35b498b88ae 0x20c43634c978fea 0x326e35886f49933 0x1d0a52cc35f14b1) (w 0x1b2c3364c9d8e4a 0x31de1a88c76993f 0x328615982b90f95 0x19b2651c3790721))))) (q (q (q (q (w 0x20ca652c6cf041e 0x25440118019003e 0x32a62548606994f 0x19aa655c7db06fd) (w 0xfd436585390e16 0x30643014cad8cfe 0x32be38287649833 0x3214656866b062a)) (q (w 0x2e9a656c3f50d96 0x52c29a4ba79572 0xd3c1c64cb187ee 0x32d663089e09967) (w 0x1d5265bc4e109f9 0x189c31e4cb986f6 0x32f641786c69977 0x30f2656c67f1959))) (q (q (w 0x247261ec53d09d2 0x2a0265fc4bd0992 0x11b41ea4cc18b9e 0x484661c5110a26) (w 0x31bc1824cc5802a 0x2e4416e838498df 0xb7655f82a71746 0xc9454f8ab703ed)) (q (w 0x14ac36786709723 0x88a663c67d0e3a 0x173c3014cc983fe 0x33365fd850e9997) (w 0xf52667c01f18f5 0x1444289846d0032 0x172c2e087f499a3 0x172c2e087f899a7)))) (q (q (q (w 0x335e2e7888499ab 0x1822608c4e11821 0x308a66cc591095e 0x1442611c97b0046) (w 0x1d9266dc4e90a7e 0x12cc3044cdd8936 0x1abc3ae897a8967 0x1c241834cdf8d56)) (q (w 0x338e390875e99c3 0x3396600834b1565 0x339e09981350049 0x32561f883f71929) (w 0x26b2674c1210741 0xfd429b4ceb89d2 0x27e41ec842899db 0x339e0908ce693f3))) (q (q (w 0x108a316c6ad0c59 0x144a677c42b007e 0xc0c1824cf18242 0x33ce34a871c8607) (w 0x14da67ac5750e69 0xe8a67bc3f70296 0xf642124cf989e2 0x33f6391874e99f7)) (q (w 0x68a67fc6d1150d 0xda41824d01815e 0x33044444d038266 0x332e66588889983) (w 0x322a3e8c7d10581 0xd7c1c94d05856e 0x34262e1887c9a0f 0x3152685cc510721)))))) (q (q (q (q (q (w 0x1acc31c4c5587be 0x30cc48143ab8756 0x343e1ef840e9a1b 0xfaa62bcc570c0d) (w 0x1f9c41143eb80b6 0xb02688c6b70776 0x11ec32c4c399872 0x315e62b8d1388fe)) (q (w 0xc1a68ac8290d91 0x103c47f4d17839a 0x339268cc399072e 0xe40704ce5875e) (w 0xaf41c94d1b81c6 0x17343034d1d86be 0x34862f885309a3f 0x19aa691c27303b9))) (q (q (w 0x2fe2692c6cb0cfe 0x28943364bf98d02 0x100a512c7490cd6 0x198e3318d278936) (w 0x1c6a0c2c0f70309 0x11142da4d298a9a 0x207435b45b58b76 0x2e9a695c77b0b77)) (q (w 0x1e9409e4ba7935a 0x12d43034d2d8022 0x38c01c80ba9a5f 0x2ec072403981c2) (w 0x34ce3b4871a9a63 0x104239819b0175 0x10606e80e304fa 0x5da0cdc499080d)))) (q (q (q (w 0x104269ac0970252 0x1942014d37875e 0x14cc29a85eb1a73 0x34f635c86f49a77) (w 0x2dc2699c55d1a65 0x18c0b94d3f874e 0x51c2994d418636 0x351604881769a87)) (q (w 0x351e0a38a110a69 0x180a6a4c08d0745 0x12642014d4b8b92 0x12c32181f69a9b) (w 0x5c403081769a9f 0x2dd65ba864a9aa3 0xeea6a9c4a7084d 0x7da6aac7710fc2))) (q (q (w 0x35661838d579572 0x7f46adcb4512fd 0x26541b88137063a 0x19226aec3e1130e) (w 0x1c626afc6bb03e2 0x48c40d4d618cfa 0x269c3364d63822e 0x172430349a78cd6)) (q (w 0x359e31586489acb 0x10fa532c3e114c9 0x1c626b4c4a90f3e 0x5b26b5c7670d12) (w 0x191a6b6c1230122 0x2e326b7c6770c56 0x13a429a4b8d855e 0xb6c5d68abe9ae3))))) (q (q (q (q (w 0x35d603682129ae7 0x123a6bbc6770e31 0xe9c287448d891a 0x35e6274850e891f) (w 0x2a226bdc5490e39 0x28143b18761171a 0x2d262a48b48971b 0x189c6bec3af0c79)) (q (w 0x360626986f49aff 0x35c2552c36b1549 0x16fc3014d838296 0x31241c94d858b0e) (w 0x134c3104c4986be 0x15942b584fe9b0f 0x362631587108ad7 0x1c0a6c5c21b0721))) (q (q (w 0x1242884d8d8e46 0xafc1c84d8f8a1e 0x364e04a8a329b23 0x31ea6cac5931865) (w 0x365e185830505be 0x36661cb83990821 0x18626cdc5011205 0x154c4dc4d9d8eda)) (q (w 0x134c2a186189b3f 0x4c41e385169b43 0x368e26c861e8263 0x31241c980cf014d) (w 0x166c1b086090326 0x10c400389171142 0xe6c1cc8b0c814f 0x64e1f9866a819f)))) (q (q (q (w 0x29126d2c6cb0eb9 0xe326d3c39b0732 0x17ac58f4da986b6 0x2ce059899e963f) (w 0x148a6d5c0750821 0x36aa6d6c39b0732 0x1d8a6d7c3970732 0x36ce3688db18bde)) (q (w 0x36d601180190729 0x36de04b8daf11fd 0x36e61ce839714d5 0x234a6ddc28503e9) (w 0x2740b94dbd878a 0x37061e285129b7f 0x14d26e1cb9d1225 0x14ca6e2c5330932))) (q (q (w 0xd645774dc78a7e 0x372604c816c95df 0x372e288846d0a25 0x264a649cc930a21) (w 0x1b0432c4dcd87f6 0x374633e87169b9f 0x145a6e9c5db1101 0x1bc2994dd58b5a)) (q (w 0x30c0d64dd78a62 0x376e1fe85369bb3 0x3776274853f1bad 0x1c5e2a2876d0e2d) (w 0x14d26efc3d30c95 0x36e44684de180da 0xe5c1cd8c0e9bc7 0xf143234de59206))))))) (q (q (q (q (q (q (w 0x73408088d29bcf 0xbca469c2f105e6 0x1f3c1604de98202 0xe6c607816e9bd7) (w 0x1c1c6eb4ded872e 0x37c62d785109bdf 0x37ce26383c10849 0x145a6fac1011415)) (q (w 0xc1a6fbc12d078a 0x13c407f4df9981e 0x37ee0a0811905be 0x274e4d589d3003d) (w 0x14426fec5ed0c31 0x7c6da4dff89da 0xa8c3784db59232 0x376e0a28dda9c03))) (q (q (w 0x25c4924e038bd6 0xfdc6f989d29c0b 0x37024e9c08d028a 0x17ac6da4df389da) (w 0x1a644684e078bce 0xe741cd8d8c9c13 0x383604b84249c17 0x375a707c2bf0711)) (q (w 0x46c1ca4e1189de 0x3856342871c9c27 0x220270bc35b0e8d 0x13c44e34e198b92) (w 0x384e0958e129c37 0x39270ec09d1235 0x1bca70fc4d1015e 0x228461c4e21897a)))) (q (q (q (w 0x7343274c39922e 0x389610a869c9c47 0x1092713c3710719 0x51429b808d0926) (w 0x38ae04684489c53 0x5ba716c3711b51 0x2541ca4e2f811a 0x100c2984e318116)) (q (w 0x37de2ab8df69c67 0x27a271ac59309f9 0x38de09689e98a82 0x10a26bcc3c51af1) (w 0x32546da8b391c56 0x140a715c919114a 0x46c43089030b2a 0xb8c07f8101022e))) (q (q (w 0x15f470383951216 0x38ac27785331962 0x140e0a383970736 0x140a715c371063d) (w 0x7f411145039472 0xafc1c88371063e 0x2344421839505c6 0x1d404e809b011a)) (q (w 0x14ca281c1470a06 0x36d47038e3989de 0x135c4214e3b898e 0x248c4408a55057e) (w 0x38f627785330be2 0x234471e84c91b69 0x10b42148491064e 0x38e271ec147012e))))) (q (q (q (q (w 0x2ad44814e3f8b7a 0x404091812b10c2 0x38ec4858e3d02e6 0x25c21684290922) (w 0x140e0a383970a06 0x242a55ac12d1b35 0x14cc2de8e070c0e 0x366e253814709de)) (q (w 0x36d424884930a6d 0x21826cdc1471b36 0x1fc5e9884315ce 0x7cc46888e71b32) (w 0x192c481839503da 0x13a427883fd093a 0xe6c29985370e16 0x140c47f8147072e))) (q (q (w 0x38ee6ca890287fb 0x1264485853509d2 0xff60a383fd1c0e 0x218471ec1b11085) (w 0xe642078773096a 0x390e6f68e41872e 0x242c721850f1205 0x14cc2de8e070ae2)) (q (w 0x366c1fe8db509de 0xff60a3850311fe 0x16f42d68bc31215 0x49c299850f10c2) (w 0x366e0a384e90a26 0x14cc35c870b0c8d 0x366c4818e430b7a 0x140c47f814707fa)))) (q (q (q (w 0x4044fb81729c0f 0x2184280807f17a6 0x37b40db81b31086 0xe6c703890b1b32) (w 0xff46cd8903072e 0xff628188ff028e 0x18c325803d0729 0xc6418e870d05c6)) (q (w 0x3916171831a9c0f 0x13c418d820d1a75 0x391e0a38e3105c6 0x140c47f8daf07f9) (w 0x192c6dd864687fb 0x6a41c445038e16 0x148c28f888105de 0xe6c1cc82250a02))) (q (q (w 0xafc6f98903072e 0x25c0468843072a 0x5846cc88ff0136 0x239c19388d100ea) (w 0x36be1fe89070646 0x242a6ddc4d30859 0x392e0d98e499c32 0x43409b816f10c2)) (q (w 0x1404291851f0202 0x39361cb839b0732 0x244c32e821717a1 0xbe40e6864b0c56) (w 0x21841ac839d0732 0x240c28981270202 0xc9c4688daf1c9a 0xff4483832311ce)))))) (q (q (q (q (q (w 0x145c2c18e169c9f 0x140c323812b0d62 0x39344818e4f0e16 0xc8c19388e71b5e) (w 0x147a6d7c3fd120e 0xe6c1cc8e4d9c32 0xff4728c9071c9f 0x39566cc88fe9ca7)) (q (w 0xe32729ce531215 0x4b44738e5786b2 0x147c0d485011206 0x40444088610a46) (w 0x33c0ba81730366 0x36bc1cb839b0732 0xff672983fd120e 0xff46d78e2d1c0d))) (q (q (w 0xe6c0808ab49c0f 0xafc4214ab5872e 0x7ac0db839311a2 0xc1418381710696) (w 0x381c47382db156a 0x39526d7ce531b5e 0x18409f8395012e 0xff61fe80751b5e)) (q (w 0x37ca6d7c20d0481 0x2340ba4df38236 0x3502729c1431c0f 0x303c0b94d418286) (w 0xe5c1cd8d9900ea 0x15c424c8db49cab 0x366c28785350a66 0x240a6cdc14709d2)))) (q (q (q (w 0x39560a38d9b1caa 0x7f40b9841d1a8d 0xe64280865d0202 0x51c1ce83970736) (w 0xe5272cc6791226 0x37cc2898cb10256 0x23fc72c890309d2 0xff272ac3fd1caa)) (q (w 0x392428f4e598d16 0x1fc0ba8843036e 0xe6c1cc8d9900ea 0x23fc1fe868d11a2) (w 0x2c3472a89071cb2 0xe6c1cc8e55120e 0x51c29189069cab 0xe6c1cc8e5b826e))) (q (q (w 0x397e1bd88809cbb 0x10744e98b390729 0x1d46db8d9911fe 0x2f4c43081b31bda) (w 0x239c1cb839b1232 0x1d4721441d8646 0x23fc68c8d990bfe 0x242c34584f71a1a)) (q (w 0x366c481441d883a 0x107672a83fd083a 0xe2a686c1b71c91 0x84418f8d9b86e2) (w 0x86410e865d1226 0x36de17982f905a2 0x49c1ca886106b2 0x5bc080811b0256))))) (q (q (q (q (w 0x1fc421851f1a1a 0x396447f8d9900ea 0x23441ce839b0732 0x241c19188e7064e) (w 0x23fa686ce55083a 0x5bc03a8d990d16 0x140428f81011c96 0x34344818bd310c2)) (q (w 0xe6c1cc841d120e 0xc8c47383fd072e 0x241a1fece5d1caa 0x1e8c09e40cf819e) (w 0x3c00684370bc6 0x1aec323441d887a 0x1dac3658763140a 0x16f43158919114a))) (q (q (w 0x19d41cd83990a3e 0xff44858547120e 0x38ea3d1ce19087b 0x147a686c3fd0a82) (w 0xe6468689070f46 0x5b221ec43d0736 0x374c28f47a38202 0x242a686c39b0732)) (q (w 0x241c2a385411c76 0x10f449183fd1a1a 0x14040db87a2887b 0xb4418f47a39086) (w 0xe6c1b8874b0e06 0x1e2c3df4d0d873a 0x86c06882050102 0xe44003c00d000e)))) (q (q (q (w 0x34640fe829b1a1a 0xe646cc865d0cb2 0x1072040c409073a 0x241c291851f191a) (w 0xe6c1cc85fd0a8e 0xa6c0038d951216 0x366432e86591a32 0x10241ce83990102)) (q (w 0x107614d86c88103 0x1e9440b865d0cb2 0x148c28f85c9027a 0x341cd84370732) (w 0x241c522839d001e 0x240c2a985411216 0x2061cd83990102 0x156c2a58e511215))) (q (q (w 0x39741fe808111fe 0x370a1fec43d1226 0x1c6a21bc1fd041a 0x1d9c38c443d8ab2) (w 0xc9c6f188e6902f 0x16f46664c8d8646 0x51c2a084e90a66 0x378a686ce4f120e)) (q (w 0x343471d4dc3813a 0x15743b6871a9a1b 0x378e15f82249ba7 0x370e1fe8dc3121d) (w 0x34626f6ce5d02e9 0x21845e88d9901a2 0x242c0db81b31086 0x36ea70cc8ff1a1a))))))))) (q (q (q (q (q (q (q (q (w 0x390e686890b1b86 0x38646cc80751bd9 0x390e72188ff1c93 0x5b2725c70f0631) (w 0x386472e8075181e 0x156c48188ff1b32 0x242c1cb839b0aa6 0x10247244e199a1a)) (q (w 0xafc7044e499c32 0x6cc421886117a2 0x242c6e18ded036e 0x343670c8e431a1a) (w 0x34366868e4911fd 0x23446e1c35b1201 0x243c1cb8d0d064e 0x2f4c4304d0d87fa))) (q (q (w 0x83418d4ded8366 0x386609683069c13 0xe5c55a8d170c79 0xb6c1fe890f073a) (w 0xff668688e70646 0x5ca686cb991745 0x27a68bc03f0092 0x5c420c81b71c8e)) (q (w 0x345c1ca8b3902e6 0x351a721c3fd028e 0x17e2723c06300ca 0x366c18e4e49888a) (w 0xe6c1cc8b029b37 0x394634b8ae89c9f 0x7f414d80071b35 0x366432c865d1a32)))) (q (q (q (w 0x1a6434088ff1226 0x10da003c39d0732 0xac41c544378732 0xc7411e8d9b86e2) (w 0xe5c31e81cd086e 0x36e44688007073a 0x2ae46864007991a 0x1c47382db025a)) (q (w 0x1e6468919114a 0xd8447389d713e9 0x27d61a584f706b6 0xc62003cc8d000e) (w 0x4b41b888e715ba 0x1d40b9838d0202 0xff41e288ff1b32 0x242c72689069cab))) (q (q (w 0xe6c1cc85530a82 0x1c48789f51caa 0x4046db8e1293eb 0x239c1ad839d0732) (w 0xc9c4688d990646 0x1c48783c511fe 0x29a6dbc9f507fa 0xa4c1b98bc3034e)) (q (w 0xe4c48588611102 0xd6c0db81b1071a 0x1d46db816e814f 0x366403f8843014e) (w 0xf1447f832711a2 0x239c1fe8007121e 0xe4a053c9f50646 0x17fc3bf8c4d1942))))) (q (q (q (q (w 0x36b428f8e4f027a 0x154c2a0890b120e 0x23441ad8d19014e 0x27d4191832711ce) (w 0xe64003890f078a 0x3448b88a10736 0x1e72e83fd001e 0x362af868f1625)) (q (w 0xc7417082af04cd 0x229410681e70636 0x39040b6400f9232 0x13f468c81010bfe) (w 0xe6c6cc80750a02 0x23fc0038903072e 0x69e0038e3a814f 0x10644838df502e5))) (q (q (w 0xff41cb841707ea 0x1e8a347c0071206 0xe6c6cc807500fe 0x1e8e0038903072e) (w 0x21844fac18f0719 0x4040b881b309fa 0xc6448383711416 0x8441ca82e31672)) (q (w 0x23fc347855b0cde 0x240c1cb839b0f46 0x2294592862b000e 0x69c485468f87fa) (w 0x38c4120468f8d1e 0x19b418d800f05c6 0x2c9434788d1041a 0x3e31583fd114a)))) (q (q (q (w 0x23441e487a311fd 0x3c01f804b1b5e 0x29c485468f87fa 0xff400783c90d1e) (w 0x107c47f400f9cba 0xff40b8816d0102 0x210c0c78e0e8103 0x63e0d981b710c2)) (q (w 0xe4443082bf1c79 0xdc40c7890b0b2a 0x4040fe8081063a 0x397428084fd0cba) (w 0xe741cb839b0732 0x241a0c7c0071206 0x5cc440854b1c9e 0x63c46880a7013a))) (q (q (w 0xe6428081011cb6 0x1c48183970736 0x46418340a79226 0x3c053441f83d6) (w 0x1a3e04e8174814f 0x1c6f247a38ab6 0x282c6f680809417 0xe54171841f11ce)) (q (w 0xe5c1cd88a5164a 0x2344003890307fa 0x242c0078913031e 0x7f432e4081814e) (w 0xe6401f804b0482 0x63c46883fd073a 0x2a62053c00f1226 0xc741218a0b86e2)))))) (q (q (q (q (q (w 0x2c94040820b0116 0x244c0c788d1014e 0x3e1fe88a5001e 0x19d448940818d1a) (w 0x3c04088d1031e 0x20653188e6801f 0x2182053ce1d02e5 0x6cc46888431776)) (q (w 0x5cc0b8809d0136 0x69c485855b156a 0x37b40b8418f9cba 0x1c48183970736) (w 0x39740d3890b0ab6 0xe6c607818f11ce 0x63e0038903072e 0x4c68b8e43019d))) (q (q (w 0x3c0c783d70092 0x298a067c3fd000e 0x63c1eb8049153a 0x69e1fe8007001e) (w 0x4dc43081b302d9 0x69c4738dad17a6 0xe6c0678547120e 0x12401f8903072e)) (q (w 0x1c007818f07ae 0xb3442140cf87fa 0x10dc68c823b096a 0x2a746dc88d111fe) (w 0x63c1eb803f121e 0x242c1fe8007001e 0x2a740248081019e 0xff4007818f07ae)))) (q (q (q (w 0x17b43ae400f800e 0x33e646800e8103 0x186c27784671b69 0x2de42f68b93163e) (w 0x239a0c7c3fd0a8e 0x69e00783231516 0xe2c15982b91a55 0x1c8c16987411cbe)) (q (w 0x10c448b88a11c16 0xd6c067832711a2 0x33e007832311ce 0x147c26c85bd0c3d) (w 0x63c15f89071086 0x33c49181a70ed6 0x160c43081b31cba 0x242c28084fd021a))) (q (q (w 0x23441cb839b0732 0x3c19188e7064e 0x240c6ca80071206 0xa0c0fa4007800e) (w 0x13cc0c080fe801f 0x12e440287be819f 0x63e19083048303 0x69e19081eb14c5)) (q (w 0x33fa049c0930849 0xff63b584410982 0x7c00c80231055 0x4a441544319286) (w 0xffc67c44378232 0x67a421c5370a66 0x2c52430c5b1015e 0x159421f490f8d12))))) (q (q (q (q (w 0x12c0fa491388c6 0x2a7632382811533 0x196432e829b0409 0x2c7e3158bc4956b) (w 0x2f4e083810f0f01 0x1e0a607c5931565 0x8ea646c4ed0242 0xbca67cc0470076)) (q (w 0x13bc69049099212 0x34661b2874299ff 0x1582690c1291571 0x36660b681710136) (w 0xbe416a80351a59 0x14da696c4fb05e6 0x2c7a6d6c1470a8e 0x9cc6954b1f8cf6))) (q (q (w 0x1d0c3a0846318f2 0xbc413987469a57 0x97c1b64daf86ca 0x35f445c425f84ae) (w 0x6f40e08af09b6b 0xdec50c489d913a 0x1db45974a198bb6 0x20440948b8a965f)) (q (w 0x36de16d8143027e 0x19726dcc27b0475 0x65c06f4de587c2 0x25fc45e4ded81c6) (w 0x22a42e484df0cfa 0x34a42af88ad1162 0xc94572871b087a 0x6fc6f24df590f2)))) (q (q (q (w 0x1d9c6fa4de58386 0x37d469988b49beb 0xc946e94df5864a 0x22b42ac8b709ba7) (w 0x18f426e83a7075e 0x70c0de81c10e06 0x1a2434a88b91152 0x382e6fa88cb0e46)) (q (w 0x22b44588a651151 0x1c74574854d0abe 0x232c19288bd1c16 0x29966e988b51bea) (w 0x22b445884df0e05 0x70438e8ae90a9a 0x232c39183250386 0x2996532867d1bea))) (q (q (w 0x22e44568d3f0c79 0x4b45d34d3f89be 0x137c45488ad0d32 0xb6c0dd85c71aba) (w 0x1c8c38184dd0646 0x14d25d3c1c10386 0x2e9c4588df5828e 0x13740df865d07b6)) (q (w 0x7040e187230e06 0x19d469f88b0974f 0x13745d388bd16c2 0x70c0de81c10e06) (w 0x2e9e191872305b6 0x22c269fcb611695 0x19fc4568b4b09be 0x18f41d38b710d32))))))) (q (q (q (q (q (q (w 0xb6c0de868b1172 0x1c8c38184dd0646 0x22b2705c1c10386 0x18f41d383af16e2) (w 0x2dc2709c1c3037a 0x100a70ece190c86 0x14d418d820b0bd6 0x22c45b08b4b0a66)) (q (w 0x36dc70e88ad09be 0x382c4548e131172 0x2e9c45a870309ba 0x1c8c16d81c30382) (w 0x2d041094b618646 0x16f429c86750d1a 0xa9c18d8371130e 0xb6c26f88b11306))) (q (q (w 0x70c391870309ba 0x2e9e1918db70382 0x1454705c5831351 0xc143218e138696) (w 0x2e9c456812d1c32 0x1c0c26e832305b6 0x2e9e0e081c30e46 0x384e0968e130609)) (q (w 0xebc458854b1151 0xe9c70988ad09be 0x13745d388b90c7a 0x7041918b610e06) (w 0x1c8c16d81c3037a 0x2d8609a8be28383 0xc5a4f1c14b13c5 0xc1c55c822b140a)))) (q (q (q (w 0xc8416d88c30376 0x704465812d0457 0x2e645028bac974f 0x230c0dd812d1572) (w 0x28bc3884bad85b6 0x7dc28a86410b06 0xc1c55c834b1a9e 0x204409084ed060a)) (q (w 0x70446582db175a 0x19064568323174e 0x1e1a517c53d19d5 0x1acc04183b90fc6) (w 0x2ffc15f82210c7a 0x6fc28b85830726 0x70c0de800b000a 0x704465822b1132))) (q (q (w 0xc0c1a583c70812 0xb6c1918b8b1172 0x155c32088ad026a 0x2f0c45a47e3915a) (w 0x2c245c285bd0ed6 0x340c1338a8910b2 0x1a7418b8665041e 0x6ec55c8b8b140a)) (q (w 0x4c53282db1186 0x22b432081350456 0xc8c3f181c11196 0x1b243ff87848457) (w 0x197415f84850106 0x22f460682210cb6 0x2c00281bf0cfe 0x102412681c3037a))))) (q (q (q (q (w 0x17b46d640058382 0x1434c88988017 0x4a41058810800b 0x36dc0d3841f0636) (w 0x70c0de8db505b6 0x8ac00288a90646 0x70c0de8d7c849b 0x16841b08ab28c83)) (q (w 0x197442c840b0fc7 0x19d45cc88bd154a 0x88432088b91b6e 0x14454824d1132) (w 0x6f446181bb037e 0x8ac0e088cb0386 0x4a45f240058646 0x4fc40841c18642))) (q (q (w 0x298a115c1c10286 0x78c686424d8642 0x8ac46181bb049a 0x4a440841bb8642) (w 0x82c0dd824d8232 0xc8416d822b0636 0x7a401d82408377 0x1d942de85208077)) (q (w 0x19061078b468457 0x38a3ffcc651151 0x30ea408c4d9036e 0x1824270840b08ae) (w 0x22d42ca84ff0a0a 0x121415f883d1022 0x216445e865d0cb6 0x4941088069115a)))) (q (q (q (w 0x70c080824d025a 0x303415888c11142 0x6f40df822100ea 0xb6c18d81bb1132) (w 0x260c1b88c6f0646 0x1ffa126c32305b6 0x6fc32d8de50d82 0x359445a41bf8386)) (q (w 0x1bb4377876b094e 0x232c0df88bd0d96 0xac415f8a19107a 0x21e4458863b0d62) (w 0x4dc6db81471172 0x70c0de8323049a 0x6ec44c8c0d000a 0x6ee4e48520800b))) (q (q (w 0x1b1c25b8805105d 0x180c22c874f18e6 0x31a20dec5c70c0e 0x1c3c18341bf8c56) (w 0x93625386068387 0x205a376c45f081d 0x11bc1e947ff8d2e 0x20f6197843c9023)) (q (w 0x216639185c70e9d 0x1d0243cc5931349 0x292436448998d6e 0x19b424d84009143) (w 0x50c045816c9153 0x16002889c915b 0x91244ec6d11c41 0x2c32458c09503ca)))))) (q (q (q (q (q (w 0x19f457448b587b6 0x22f63658a249173 0x2c7a460c2e1062d 0xca438e48c387b6) (w 0x27262ad89da9197 0x2c724edc55b1615 0x2740b74a198202 0x29962498622944b)) (q (w 0x2ba6269854f0c45 0x1c342928b5d0375 0x171c18e8317026e 0x2c2e3b38d609613) (w 0x386a45ec67d1179 0x160c3044b0d8282 0x2d1e02583d2963b 0x18825c2c54b138d))) (q (q (w 0x1ff25d3c1b709b2 0xe743fb47fd873a 0x1fee1ce87fa8fef 0x35ca1cec39d0c51) (w 0x13a46e34629864a 0x10de0968436975b 0x37ca5f1c53d1af1 0x152c5864bff8aae)) (q (w 0x24562a78914961b 0x24125f2c32117c9 0x1dac5f549058ab6 0x30362ad8e0497d7) (w 0x2182632c3271ca1 0x1a0c5764861836a 0x244e350891295db 0x22b220fc32d083d)))) (q (q (q (w 0x167462548ad864e 0x274e2a589d29897 0xb721fec44d07f9 0x112c2fd42dd864a) (w 0xb7c20f45f78bee 0x17ee2768cc4883f 0x262a537c45914dd 0x1244fc498b8b3a)) (q (w 0x164421f49f98852 0x189c5354c6f8b0a 0x33160118cce94d7 0xbd2667cc51043d) (w 0x137c5464ceb83b6 0x353e0028d549a1b 0x1c626aac76b1b45 0x18b43884d738652))) (q (q (w 0x368e192871a9af3 0x36d6025864307a9 0x189c6dbc3e10cb1 0x103c26e8bfc9b8f) (w 0x153c30c4bfd8a3e 0x151c5d34de589a6 0x14c1024df38bda 0x5140a0882c9c0b)) (q (w 0x387640485e29c37 0x248c4bc8e218faa 0x33a609a8ce89c63 0x33a428a84170a21) (w 0x38f627785389c77 0x353c21f858b09f9 0x13f2720c0050f02 0x2962721c59d152e))))) (q (q (q (q (w 0x13fc27e87430066 0x1e5c0884a59800a 0x782726c0050ee2 0x4a46a24e4f84d6) (w 0x50408c81709a8b 0x4b46ab8e189ca3 0x173c2e489549aaf 0x22242e388969cab)) (q (w 0x4fc41b4e559caa 0x19cc35586d89cb3 0x2996532861c8db3 0x187a72dc5ed0a71) (w 0x63a72ec4cd0b62 0xd7c3a1418f85b6 0x4845e585fa9cbf 0x1b403885368bf7))) (q (q (w 0x18403285369797 0x398e1fa8abc9cc3 0x33ea049c3c70125 0x1d3a044c0130112) (w 0xfb267dc7290ba2 0x175c4f04e658fe6 0x1452733c0050ba2 0x140bc4e698e16)) (q (w 0x2d0e0028b4282f3 0x300a486c0051219 0x143b84c03800a 0x4600280108ee3) (w 0x295a3bac0050ee9 0x143c04a57800a 0x1dde00287768f03 0x1f2a3bec0050ef9)))) (q (q (q (w 0x143e647cb800a 0x1f1e00287c68f9b 0x1f0a3bdc0050ef5 0x1412a47c3800a) (w 0x2f760028bdc84ab 0x278265ac0051969 0x1462249e1800a 0x32860028ca0988b)) (q (w 0x34b261fc005187d 0x144844d2d800a 0x34ae0028d2a9213 0x2782002c00517a5) (w 0x1a444654bd38952 0x15642a089529197 0x22c10582429cd7 0x39be2a689389cdb))) (q (q (w 0x39c608b81231241 0x1f2a739c5710bf1 0x1efc1024e758efa 0x39de0748c4f0efa) (w 0x278273cc3e50cb9 0x39f661d8e7b857a 0x148273fc607132e 0x39ac7374e818276)) (q (w 0x266c18d4e6f8e26 0x2bb61958aec9d07 0x19b2742c1d505e1 0x19ee315820d0cf6) (w 0x9e614282790ddd 0x1ed23c2c7710f09 0x812743c1df0efa 0x20da744c7c70f76)))))))) (q (q (q (q (q (q (q (w 0x25740118019003e 0x3a363c0843e9d17 0x3a3e27881490a65 0x3a46121803d0479) (w 0x2bea153c323054d 0x201c2d24afb828e 0xc474345a58fa6 0x147a403c2f105e6)) (q (w 0x1fea743c5d707ba 0x3a4e1f083e3000a 0x2a7a4eac77513a9 0x152c5154e958642) (w 0x3a660748e4c9d2f 0x182427f84a914ad 0x1fe274dc3a90762 0x1b1a74ec5c50b7e))) (q (q (w 0x82453b4e9f852a 0xca418e831914ef 0xc7453b8bcc9d43 0x3a8e0868ada94ef) (w 0xc8c5c54ea58b42 0x28143b24ea78252 0x3aae1d48e8c9d53 0x4ac756c5570a2d)) (q (w 0xc845b04eaf878e 0x3ac6106867296c3 0x26c07b80b90339 0x35440bb81710fbe) (w 0x404086887316b6 0x1baa0cec44704b6 0x3ace35486ab09a6 0x111c3238b470c91)))) (q (q (q (w 0x379a5a3c6ad0d52 0x3ad635686a90cf2 0x75475bc64f12cd 0x7f420b821f039a) (w 0x1aa4355866d0cd6 0x19d433644178d5a 0x3aee0ea82249d73 0xc146cb870f16e1)) (q (w 0x19aa6cbc12d1aa2 0x1aac75ec66d00e2 0x3d43ef4ebf8d5a 0x1abc18183050e22) (w 0x1fb41f643038d5a 0x2c9c4394ec18ff2 0xc6a761c101024a 0x3c40bb4ec5828e))) (q (q (w 0x50c3ef4ec782ea 0x1aa46f34ec9827e 0xf6c6a94de78d5a 0xc5c6ba83189d97) (w 0x3b3609581769aeb 0x23e2732c7811cc9 0x1ab45fb4ecf83aa 0x19244b34bf78d56)) (q (w 0x192454c86469da3 0x1ab4354825b1533 0x3b5627387029da7 0x27b63ef8ec913d9) (w 0x3b5e08c81290fbd 0x2d3276cc3af12cd 0x46c0b94b4d80da 0xdec4494edb8282))))) (q (q (q (q (w 0x23e41ad838b1dbb 0x13743884edf8562 0x3b8e5e788929dc3 0x3b8635686af1dc1) (w 0x1dac4bd83231dbd 0xb3c35484d90dd6 0x3b7e355826104b6 0x6dc772c14702e9)) (q (w 0x224a773c22300ea 0x3b9c4a88ee99742 0x1ab433681fd1dbe 0x1dac4bd88e30562) (w 0x1aac35484d90dd6 0x3b7e130825b059e 0x3b9e35586ad0cd5 0x113428c855b0801))) (q (q (w 0x3bac2a389509dd7 0x3b7e7738edf1d7e 0x1aa41d383af1d6d 0xb6c19183069d6f) (w 0x1404083810111f2 0x12a421f8a570f02 0x3adc20784af1822 0x1f40e685411286)) (q (w 0x24cc111821f00f2 0xf6c48c869f07ea 0x26341bc81bc9dd7 0x10242e38a450df2) (w 0xf6c22689510802 0x1944158897b1dd6 0x3b7c4ae80cd11c6 0x3afc0fe825b059e)))) (q (q (q (w 0x1aac356866d04c2 0x149c4f88764837b 0x113435586af0802 0x172444945278562) (w 0x23e416d8ee09dd7 0x254428f84171ddb 0x3bac35586ad18ce 0x6f42938c6712a2)) (q (w 0xac435686ab1d7e 0xf6c76f895d11c6 0x105e52a8892837b 0x3bb2293c2b112f6) (w 0x3ad44b3821f03aa 0x100428f84df1286 0xf6c22685191dd6 0x1ab433681fd1d7e))) (q (q (w 0x45c1d04c678d56 0x3ad60d8816f0246 0x51c75a8a5110e5 0x319c4a8822300ea) (w 0x6f43368ebf03fa 0x1aac76f895d1dce 0x238c15886ad118e 0x6f6130825b059e)) (q (w 0x23e2633c2b114a1 0xb8c69f83231d76 0x1d404883a109e2 0x51c63388731d6a) (w 0xb3c47182b1118e 0x98412d867512ce 0x38d269fc3ff037a 0x1f425784a914ae)))))) (q (q (q (q (q (w 0xebc208840f00f2 0x151c4ae85411286 0x246434f83db1a7e 0x259c33f893311c6) (w 0x300252bc1bd0cea 0xe2c1d7834b0b26 0xc6470c83711286 0x75447c82db0646)) (q (w 0xac40a3821f039a 0x29a45734d3f92ce 0x2ce463387df10e6 0x1ba4167844d0a8e) (w 0x7f469f895d0422 0x1ab43558a570ce6 0x96c33a867f1266 0x1ba647181bd04c2))) (q (q (w 0x295e16d83231aad 0x7541d788f91286 0x259c47182250822 0x27542ed8cde98cf) (w 0xb5428f85230b7a 0x23e41ad82f10e02 0x3a3269fc91914ae 0x3a422c856508fa)) (q (w 0x13f428f8523081e 0x1a7c26f83af0a02 0x3b3c69f4d579232 0x1f46ab894314ae) (w 0x1004009804f18ce 0x238c158844d07b6 0x319e4a889671266 0x37e269fc0eb18f1)))) (q (q (q (w 0xc8c70c8943075e 0x75447c82db1dc2 0x19cc0fe821f039a 0x1ab435586e918ce) (w 0x24cc37388e30562 0x6f433a89670cfe 0x1922374c681037b 0x994130896713a2)) (q (w 0x2fda4e8c6ad0d52 0x105a0dec1bd0dd2 0x284429944178562 0x1ab43558eb08dd3) (w 0x2db65b6851497ef 0xe2a633c2b11515 0x17d43b24d5786b6 0x3ac60f487de9bf3))) (q (q (w 0x3afe19082db062d 0x366e63388f91b36 0x2dbc28584291265 0x4dc58c8b410a0e) (w 0xc0c7708711046a 0xb6c0c78a9f0636 0x25bc35686af0642 0x366c1a58951037a)) (q (w 0x18ea11acc6711f2 0x902181c27104ea 0xc8416d89e31d62 0xc8416d831b0292) (w 0x141e11a8c6711f2 0x141c11c82db1d89 0x8d663388f9046a 0x141e0228049133d))))) (q (q (q (q (w 0x20635586af0101 0x2c661a683570f99 0x300a633c09b0855 0x3b3a6cdc2d305aa) (w 0x193c4a1896716ee 0x10440e683a71d6e 0xbe2758c6a9044a 0xc8c47c8eb786b6)) (q (w 0x8645ce8ed09d9f 0x5bc0808ecf039a 0x1aa4758807502ea 0x6f44b782b10d5a) (w 0x3b744c342199266 0xf6c29b8eb18b7a 0x8660a381b70432 0x224a767cb211125))) (q (q (w 0x2bce57d85bd15e6 0x2782768c385063d 0x319a76fc35106be 0xebc5354c678a96) (w 0xb6c1ad88f89dcf 0x3b4c0ea89669ddb 0x238c18e832311f2 0x11340a385f49ddf)) (q (w 0xbc447c4ef188a2 0xc7c19182d11dda 0x1d947788eef063a 0x1aac35785fd1416) (w 0x3bb620b897b046a 0x1aac26c876b0dd5 0xf846ad4eef8d52 0x3bbc776895c9ab7)))) (q (q (q (w 0x8d4167841712f6 0x20a11ac26104b6 0x189c4b347858f0a 0x161c61d8de71a26) (w 0x181c30189971286 0x25bc48c869f1502 0x1d7a6f3c933037a 0x3bb635586af1416)) (q (w 0x1cfa777c1170fbd 0x8d2778c7250b16 0x49461b42358dce 0xd6c1b088f910e6) (w 0x3bce158838b0696 0x1aac35783710ebd 0x8d611a8eec9deb 0x34e629a8d3902dd))) (q (q (w 0x84a11ac2350a4d 0x360a293c063045e 0x378277bc21300e2 0xb6c3884de180e2) (w 0xe4c1ad88f91df3 0xac435686af09d2 0x8c411386489df7 0x7f47758d5a9dfb)) (q (w 0x3bfe0de896f046a 0x8d435686a91df9 0x16f43b5875c9dfb 0x1abc32e86fd0a3e) (w 0xf8411a81fd0d56 0x3bfc4ae81bd12de 0x3bee4998efb12a2 0xf8432e86f71d9d))))))) (q (q (q (q (q (q (w 0x3bec4bd823503fa 0x3b3e0de896f1266 0x82c2018eb10a61 0x14ec77b84e9089a) (w 0x25ec13081bd046a 0x3bfe76789511df6 0xb3426d876f0dd5 0x113422386ab0462)) (q (w 0x3bfc38982350d52 0x150477b44db9df6 0x984767895109b6 0x3bda26dc235037a) (w 0x1b9c6f34ecf8a7a 0x1abc7758a0b0ebe 0x1dac7764de78d56 0x3bb46f3895c9ddb))) (q (q (w 0x334204841712f6 0x3b3c4a8825b059e 0x9840de823509b6 0x136e3e68830882f) (w 0xd2c1ad8e9511f1 0x379e11382b10726 0x84a20bc235082e 0xf6c5eb82cf0112)) (q (w 0x111c12d862f173a 0x8d429381fd12de 0x134c20b8261037a 0xdb4308819c8113) (w 0x2744747850111f2 0x101c3ef86fd045a 0xf6c038865d0426 0x3acc6dd842b074e)))) (q (q (q (w 0x2244b3868b124a 0x1134132825b09a6 0x98411a852703fa 0x105c4a181bd12de) (w 0x67603884028113 0x89e11882270c9d 0x10432786e70c45 0x13640e681b702de)) (q (w 0x89c47182cf043e 0x4c036806907a6 0xac4354844704b6 0x6f411a852703fa) (w 0x84a020c41704c2 0x9844b380411dfa 0x10604481bd046a 0x51c29a83851c95))) (q (q (w 0x98411a8265045a 0xb3c34e821880db 0x2e7c4a8806d11c6 0x24cc0ce80410c5e) (w 0x1134130825b0112 0x8d40fe81bd12de 0x259a020c7490e26 0xf84499406d9dfa)) (q (w 0x2262a3855b12a2 0x7f40368041173a 0x1b60de896f046a 0x137c28f874d1de5) (w 0x151c04489510cbe 0x1b4471821f039a 0x8d40fe82b10082 0x105c4a181bd12de))))) (q (q (q (q (w 0x104776897a8083 0xf4c326404192ba 0x84c10f8013039a 0x111c130823111c6) (w 0x7f415886ad0d52 0x2d1c20b81bd046a 0x2934324406d882e 0x1ab435489d111c6)) (q (w 0x18bc11a81fd0562 0x86477e8ed28433 0x8d2036c06d0d16 0x1d3430142199bce) (w 0x1f344188c6f0d92 0xe4c1c8829f0666 0x864471821f03a2 0x250c15889190d3e))) (q (q (w 0x2e745c78485082e 0x25bc03689670082 0x10611a81fd037a 0x259a036cb9f1265) (w 0x25bc3448b511dce 0x238c0208977037a 0x3b8c4bd42278432 0x1044bb835b0ece)) (q (w 0x25dc113832b0e32 0x282c31442278082 0x1044bb822711f2 0x8d413082190426) (w 0x1b9c57e4227837a 0x1044bb82271286 0x1044dd89768463 0x14fc77b42318462)))) (q (q (q (w 0xb3c5cf8950859f 0x8c43448b5112ce 0x7f44b782271286 0x6f411a82610432) (w 0x1d02020c04112ee 0x4b418241bd8e46 0x89e3be87be8433 0x224a118c3d50a1d)) (q (w 0x1c044bf42358b9e 0x75c1d9863c859f 0x149e0938170882f 0x100a11ac23512f5) (w 0xebc280406b80d6 0x1b9e0e6864c8c23 0x357238cc59319c9 0x348c31c49258b8e))) (q (q (w 0xb4c17849778c7a 0x172c361874e93a3 0x2936556838c9417 0xebc556c58b196d) (w 0x13942e8851e968f 0x1dec40e4b5187c2 0x195e32b82209a47 0xe4a6aec77d1941)) (q (w 0xae41124de79942 0x200425c4e4b83a2 0x75c1db863c9003 0x80c1f48b9c9d67) (w 0x3b4e018863c9d9f 0x1c0a771c3751921 0x135430d4eed8f8a 0x1c942b2873e89ab)))))) (q (q (q (q (q (w 0x1c9c1a987409de7 0x3bee19089829def 0x25ba77ec0290eed 0x389c18e4bf797ee) (w 0xde41ba87ca9dff 0x51c1c289829e03 0x69c4b34f0392a2 0x7f41058b9d1dae)) (q (w 0xc8c7748f029e0b 0x3c0e3a4826504c2 0x250a783c4df1c85 0x1f7a761c12d1d86) (w 0x3c260ba8b651cc2 0x3b744288e0f11c5 0x186c78484d9064e 0x21cc0d98eb11d1e))) (q (q (w 0x51c57989431d4a 0x1c8c77489510a8e 0x23e41ad89a90b06 0x250a579c95d1e06) (w 0xb6c5b98ec916c2 0xf6c0448bf696c3 0x1dac26c8b3c8113 0x88c10982bf10a2)) (q (w 0x1aa4130807500c6 0x98647181fd0082 0x185e30b860d19bd 0x2247048f0512dd) (w 0xc8c18d816d04c2 0xc5436c408985b6 0x2dbc115840112de 0x185c04481370286)))) (q (q (q (w 0x1aac357825b1d86 0x1ab42268265118e 0x156c499851912f6 0x2262a9894309be) (w 0x9860b982610635 0x2d3c30bc1b306dd 0x96c1308ec9060a 0xb6c1918ec304ca)) (q (w 0x7f4036896e84c3 0x5cc18d8e09013a 0x5dc30b830a80db 0x1b4764809503d2) (w 0xb6c13081a712ce 0x3b0c132825b0646 0x2bcc4bd895d0112 0xe343b58ef480db))) (q (q (w 0x25ec4ae88f906b6 0x202036c06d15e6 0x25ec03689510ed6 0x934036c95d15e6) (w 0x283c1598e7e8103 0x1a7c1bd8a5518ae 0x189c2048c611232 0x19fc4b7868b12ce)) (q (w 0x1b42e380810dde 0x224c35486ab0082 0x265c5e9408991c6 0x359450782b90566) (w 0x246434f837b14aa 0x224c03685c718c2 0x238c4bd80891266 0x20604086ee8113))))) (q (q (q (q (w 0x30d462b897f1cfd 0x29544c68a0f0dee 0x246434f837b1642 0x224c03685c718c2) (w 0xb6c5b08e0912de 0x226044832d12f6 0x196a126c2bf17a1 0x1a6404042618dee)) (q (w 0x20602086a90d56 0x265c132c47f13c1 0x1d545078357186a 0xdec5e78a551aca) (w 0x246434f8c611126 0x23e4036897b0b8e 0x1e6408940898112 0xdc46fc46178f8e))) (q (q (w 0x114422686ab0d5e 0x1b42fe80890a32 0x31fc2c389e0889b 0x180c4cb82b90566) (w 0x147c6b2847b0722 0x1a7c16d8ee11126 0x11460368eeb1232 0x114436ccda911f1)) (q (w 0x24ca228c44d11c6 0x2fe44b7897f0102 0x3bac35682db1dc2 0x1b64228806d0112) (w 0x165c2594081889a 0xa5c14f865a8113 0x11460958172889b 0x27a2259c2031cf1)))) (q (q (q (w 0x160c4398943024e 0x25443018bc30b26 0x36fa356c06d0102 0x3b6420a46d98a96) (w 0x21443ef84b5083e 0x1d404a80990116 0xb4453e441f80da 0xc9c10589e30476)) (q (w 0x27823efc08b0082 0x231e6828893895a 0x2ec5e5815f1755 0x96c09481251dae) (w 0x2044a88041088e 0xc8c16d86ad0b7a 0xd2c15f8851060a 0xc6c1b8838d0722))) (q (q (w 0x238c16d83231306 0x2a341d789c291c7 0x238e47188f892bb 0x1abc1b887650469) (w 0x1b435685bd0d56 0x1abe0918eee846b 0x8d647182351b51 0x238e577870114f5)) (q (w 0x25be2a085bd15f5 0x6c442884b5184d 0x24cc20f816d12f7 0x254419681250db2) (w 0x107e03682350102 0x1abe08087df0d5d 0x21440d184b51639 0x5b404a80990172)))))))))) (q (q (q (q (q (w 0x2e6036844704b6 0x27b212dc97b00d9 0xd2c1c68371115a 0x96c0b680b9012a) (w 0xc9c35786d91266 0x23e411a808112a2 0xfdc21240b9883e 0xe9c74d89330a96)) (q (w 0x3b5c282804f0116 0x254448c869f0202 0x259a12dc06d0102 0x24cc377868d19ca) (w 0x1824253825b0db2 0x10435486ab065a 0x165411a808112a2 0x10603680b910e6))) (q (q (w 0x21cc02088e311f1 0x14ca020c06d0172 0x1044a184e90a82 0x1ab42de808112a2) (w 0x1060408951028e 0x88a036c10f0eed 0x2061f6805500b6 0x147c05cc0591d31)) (q (w 0x8d600384df1312 0x44404080e9159d 0x10fc3fc879f0fda 0x3b04291425b800e) (w 0x111e2418522883f 0x10fc1dd8565196d 0x144567469f8fd2 0x80e10183e90446)))) (q (q (q (w 0xed61da8c6309f9 0x1a9c12987c90e05 0x1aae2428cfc8d53 0x3242356c5d70a3e) (w 0x1abe78085d71d3e 0x327236cc6a50d51 0x16143fc47df8b16 0x147c4cb860308f6)) (q (w 0x1d02428c4df0c0e 0xa4410348738d6a 0x88247cc221044a 0x1c9c44c491980b6) (w 0x1f4c4f0881d1133 0x1c9c3a049338b16 0x88c12382069287 0x254647c8e4f03c2))) (q (q (w 0x6aa44cc3511131 0x30c1b9838d066e 0x2542061c2b31942 0x1dd43be87b90f6a) (w 0x88472782228357 0x259e22b8608866f 0x25ee35086a715ad 0x27824e1c35905f1)) (q (w 0xe6467e8c5f090a 0x27b63be82d893d3 0x175c3918f07087d 0x76417c4a7d8ba2) (w 0xa7c4f44acf86ae 0x32f24f4ccfd130e 0x1c0c31383ed0fe2 0x2c841bc89d501de))))) (w 0x164003875319f6 0x137c2b384390a3e 0x1fc61d783b71312 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,140202833797318),(6,16711983305),(7,810740302977540228),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(28,515044718053547161499015979150),(29,70124486754712069675851909),(32,235),(53,1035941177416278159),(54,119989023840511190087385094),(64,98531217785703672605704233),(68,6510190609),(73,65289853509024612403519621),(82,454905898461274129),(83,564565947324812474809859621012),(89,544759511306622050728527675525),(92,21460868502579972841578500),(97,67131490300198101722605409701690736646),(103,8080475631340185878675),(152,8117540287063193264261),(188,2150128559605231334346751075393563),(189,136904768757944),(192,10884011393588319059984),(194,119859250946199),(199,103366241099924),(201,8781695141208057831625),(205,1035950524204638342),(206,1035941177416278183),(211,125906229469332),(213,2069053387529522128980127495798788),(221,572017632124526614),(222,8523710524),(223,1148544913942175945),(224,12148088965),(225,950360688592978068),(238,10773132750418941878276),(239,10773348923201055662084),(240,10773348927599370608644),(247,828761848849604741),(250,810742502202318980),(251,1026915284316102788),(252,1026919682362613892),(253,1026919682631049348),(257,3800421139084214607879),(258,1324083581899038726),(259,1324114368627269638),(265,1035923583082487942),(268,959370087072440498),(275,1328598175166021636),(277,77078245444430635421286422),(280,564567156804165031984178462852),(282,28412966877247168575610884),(294,29139809837073),(298,1806001728584532012),(301,79327934937812714005050131038843789684041601314365444),(303,12685050031),(304,67627347927078),(306,2251609936497483573855380341899308),(316,1071984268623061157),(326,71333560125763489279221905),(339,12148138134),(359,463922444504735795),(364,1819486138784964626),(366,9372067511108141121686),(385,55531914371117),(411,88255274414892394825711620),(418,124258908332187),(426,6174498845),(436,8633927506343123763357),(446,572024229194063903),(458,80273342496835),(462,213861857525859),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(469,55531914502217),(474,454917444139106381),(476,11953868503918762827780),(477,11953940561512800755716),(478,11953940565911115702276),(489,954875284611965060),(490,1026932878649892996),(491,1026937276696404100),(492,1026937276964839556),(501,12027664488512367419431),(502,12027736546106405347334),(503,12027736550504854511622),(510,1148545463630962895),(512,963883583378350214),(513,1035941177416278150),(514,1035945575462789254),(515,1035945575865442438),(523,454917443333464069),(526,1648386740299874343),(527,144296673057056456867193687902728659058694),(536,981901280825409620),(539,99515802632276),(542,140754200207544),(543,15053020595190753755202),(545,923326993851793540),(547,427889798859579414),(548,932334193106534532),(550,56631426015279),(551,986377388634980484),(552,7969952807728293412997),(553,119860593524899),(562,122407650373614628820762655),(582,38387453479846891496267846),(583,990910679573217349),(601,463924642588205063),(618,68010268698602296885641361),(621,1652879341253935148),(634,981902380739747986),(641,70126147096801536703266948),(643,66498963746517840032841861),(659,7969952807728964673686),(693,52232909922324),(704,9224371956933029240979),(722,2150173130585465956269840052797468),(730,123160135106716),(733,1747456585514975276),(754,2555846082063747991168796903096350),(763,139653010940118),(765,65289853472986468395065491),(776,454910297112125460),(779,2150143409444798691865274177699844),(788,136901949825159),(790,15436906723),(800,1071984270167023791),(811,4095641094160554164232),(817,1076488417469587590),(829,130857387729065),(839,7969898764534040232086),(847,67792777968065419576748815993490915332),(852,14757877198009343049746),(853,69825297244231),(854,69824827506767),(855,67133437463521998369287479569699708972),(859,1639370194458083372),(863,130307430383788),(867,1648378493358686254),(868,1648386740299874350),(876,1801498680323637266),(877,1144045712428351662),(883,1062975421309026341),(884,8191327264456402321558),(886,490936345016475718),(907,136904768757975),(908,6789217026189516513353),(920,9408969982265559056532),(922,139654822838458),(952,1751936540138848260),(953,53332622876701),(954,1769950938648330244),(955,1787965337157812228),(956,454914145604149268),(957,1751958533056086060),(958,1823994134176776196),(959,3318039),(960,1842008532686258180),(961,7748447747163028619411),(962,21763099804354644795244548),(964,3252489),(965,3318025),(966,3350793),(967,1017933926738911410),(968,3318029),(969,3318031),(970,3350799),(972,3252501),(974,3318037),(975,3350805),(977,8301940157860812161174),(979,1143996227424780340),(980,3350807),(981,3318043),(983,3219749),(984,3252517),(985,3285285),(987,3350821),(989,3252519),(990,3285287),(992,3350823),(993,1769972931565568044),(994,1787960941393371154),(995,1783483730447679532),(996,1801471740275482642),(997,1819512527466643500),(998,1842030525603495980),(1000,17614096554156082120596519043035627536),(1001,14352044320389790793794),(1002,14499618272979467206722),(1003,14794766178158820032578),(1004,3187007),(1006,3350847),(1007,6107603004),(1009,5704810525),(1010,3252549),(1011,3318085),(1014,3252551),(1015,3285319),(1016,314467298823838629867398275141),(1018,14942340130748496445506),(1019,218259904036963),(1020,14610298737421724516418),(1021,224307217989731),(1022,222108194734179),(1023,140204444156073),(1024,262472305868950137102397882384),(1026,3318097),(1027,2028404386586195586886435954900998),(1029,1841988741812600838),(1031,3318111),(1032,1067469673342738564),(1034,3219821),(1035,140204444549304),(1036,80273342496875),(1037,756685010740740136),(1039,1026900988382969956),(1043,900800198816596040),(1045,954843394345042004),(1046,1143994578694602878),(1049,963850593599782998),(1050,1035908187637710950),(1051,1008886589873487968),(1054,140754200207541),(1057,69823657410009289765077124),(1064,119687567288492761461465154),(1068,69826371133527),(1072,8301958157414907936913),(1073,810728206269186100),(1081,67076987781165),(1084,53332153114644),(1089,80273342496798),(1097,17614238560735380151424580822902341649),(1100,1639365245045006380),(1102,9445881511201511907504),(1104,311994441502525245713119985710),(1105,54429382639636),(1107,486444288650321940),(1108,574474002033391393989526339718),(1110,92919471177863),(1112,8560118009301302583429),(1114,109411541114962),(1116,136904701550776),(1118,140204444541154),(1120,104466155503782),(1121,127008962322503),(1123,17614238560735380151424580822768017425),(1125,136904567357609),(1129,69218973125751839574630450),(1137,53332018634781),(1140,454900949786730532),(1148,10847144905045612494854),(1152,454900949786730537),(1154,127008694149255),(1156,2150098844208105591415719610859524),(1158,2150098844208105591415721020260358),(1159,16711983319),(1160,8449581680390435315848),(1161,15053034108739421585474),(1162,1031448024021803144),(1164,319778115947659271),(1165,68915560935102388437680265),(1166,1117012568181407864),(1168,1116972980930379896),(1170,6788973832909150150729),(1177,17614299415393040341799765633323614252),(1185,7248248891),(1192,5963751411287831749918539980521476),(1198,454914145604149284),(1203,53332488593477),(1207,14430150751),(1211,88255311515560969450618884),(1213,876597),(1215,463922444504809545),(1216,463924093772251215),(1217,104465954152598),(1218,6936804533563372576901),(1219,8523595838),(1220,51682885672982),(1221,5704917069),(1222,69825297276990),(1223,108313439240333),(1224,436896997308620822),(1225,9408812373322977894598),(1226,463922444504735766),(1227,6510329933),(1228,7564052382712138514580),(1229,1071984270166614182),(1230,1153061708313116883),(1231,66498963579883003948712076),(1232,51682885394454),(1233,1130524467246309524),(1234,50583374045204),(1235,9187550532977523703905),(1236,8523579452),(1237,1013428127551529110),(1238,7969952822025367494789),(1239,60480052568134),(1240,136903760969800),(1241,119305065365576),(1242,119305065463880),(1243,977380080823631924),(1244,990910679573217461),(1245,17181909224),(1246,12950091770787864870978),(1247,977373484559269928),(1248,119303454752840),(1249,29139474292756),(1250,8707894651363880632489),(1251,8523368657784919367830),(1252,1153045214430568608),(1253,7933005284632488460420),(1254,1144033610820223048),(1255,119303454654494),(1256,32989308690468),(1257,8634107674520226177159),(1258,2435105338364073656324),(1259,81919253839900),(1260,8117540287063462060180),(1261,8301940157860812161172),(1262,977366887489404956),(1263,756686656652083240),(1264,262470492037476332793191841836),(1265,968375086901174407),(1266,846777897163399315),(1267,6936804533563641110676),(1268,38386863166016086363029548),(1269,855785095612776583),(1270,19949416080169151068422148),(1271,55529901023268),(1272,1564720),(1273,3252503),(1274,51131451678741),(1275,12415565864),(1276,574473094970082794893888102536),(1277,1053947328648847525),(1278,119305065381960),(1279,7969952819276588228755),(1280,571989054014914218706867503236),(1281,1071984270166769833),(1282,1148546560659128482),(1283,88521222914078),(1284,1044936279962443912),(1285,572024229798355023),(1286,8302007697010540576904),(1287,69825498669118),(1288,116010826121366),(1289,382843355748802580),(1290,9445804950007913750725),(1291,633896030576569881606447734944),(1292,990910679572062229),(1293,83021986971678),(1294,12349366422),(1295,139648111247486),(1296,29140413816852),(1297,454896551270359060),(1298,7969898756287098962068),(1299,1017935026519163058),(1300,7969952819276588228756),(1301,7969898751338625532049),(1302,1450044),(1303,968391031363379333),(1304,8523579445),(1305,7969822190145429897349),(1306,954842291477291049),(1307,1157562007659987028),(1308,8560262140434176311432),(1309,8560320698775009566884),(1310,8560262144832491298952),(1311,6174507059),(1312,136904768684213),(1313,45633759518740),(1314,572010484829143110),(1315,69825498677335),(1316,13540387581146570522690),(1317,274854729019115366590001463342),(1318,1148555359906676796),(1319,972894631594852445),(1320,393245),(1321,140204444549336),(1322,8523218975),(1323,1026937825176912004),(1324,20272877098944614066588075082010214406),(1325,959382182504931349),(1326,15905800245),(1327,2150183033198643116711202311913476),(1328,67627213692964),(1329,101167217803412),(1330,9445746396616225054880),(1331,828761849185075261),(1332,13825794191),(1333,463926291520200745),(1334,81919790981188),(1335,55531042119757),(1336,15905800284),(1337,137454121795771),(1338,124259512541371),(1339,631420149206582900915682164886),(1340,8523710556),(1341,436895898602479645),(1342,123315119551120691188899906),(1343,3557179412),(1344,6510329941),(1345,14966071381),(1346,1153052362061512877),(1347,77380034159485224383807692),(1348,1148555905367113890),(1349,434224),(1350,454914145604223049),(1351,14026547292),(1352,414377898519330836),(1353,810717758425366580),(1354,8412616116498780954676),(1355,67076383940677),(1356,71335183677961894102401192),(1357,579425762190514891892708401302),(1358,584377824689863841435209760933),(1359,103366442524836),(1360,6641476438213530296372),(1361,131404458352762),(1362,1031425481885720733),(1363,136901345706132),(1364,53332488560657),(1365,67623992074260),(1366,6107603012),(1367,59380406452284),(1368,6174695484),(1369,50583239688252),(1370,10847149439983603220486),(1371,136901815607429),(1372,828761849185280148),(1373,66497856775238581375606917),(1374,1013430327178879174),(1375,136901949825174),(1376,108307600261140),(1377,436895898602676292),(1378,83019436843078),(1379,810701265616691252),(1380,507933),(1381,50583239368724),(1382,117656267702335),(1383,55528894341140),(1384,972894631594008597),(1385,1121523864859910328),(1386,8560320698775009263749),(1387,8188166197),(1388,62870636653085369849487502),(1389,50581561843732),(1390,98410317651988),(1391,104465953898547),(1392,7674624745369370738828),(1393,137454121820307),(1394,140754200363189),(1395,936835043887792261),(1396,9445746396616023679136),(1397,69821740081169),(1398,16711999689),(1399,46732801359901),(1400,3557179428),(1402,69825498619957),(1403,7047484998006233858196),(1404,136904768659625),(1405,122060287959253),(1406,16712007893),(1407,8523595807),(1408,8523620383),(1409,436896998114246687),(1410,9371382886442767892550),(1411,103915929829531),(1412,69822476674246443893792855),(1413,140204444541112),(1414,127008023060627),(1415,4026867729),(1416,67626274054214),(1417,16712007896),(1418,16712007895),(1419,972895731307806868),(1420,1842030525804879918),(1421,1044961022799618212),(1423,127008962560169),(1424,69827176357919),(1425,69824693108765),(1426,108312768209028),(1427,47834460299284),(1428,47834460495901),(1429,1121523864994226360),(1430,495452589698629654),(1431,136904298913976),(1432,46734747541533),(1433,17047216301),(1434,66497856833787026402869393),(1435,105016045437084),(1436,118761685827731),(1437,1117010915222388856),(1439,4624934140076169162931527503552660),(1440,109413756452999),(1441,314470321470415540720478142508),(1442,56630419439654),(1443,55531444805705),(1444,1121523315238314168),(1445,69521204589670401026965672),(1446,972878685790273671),(1447,7969822201691711471749),(1448,572013783632502857),(1449,9445746397715736682656),(1450,14429913251),(1451,9445746394417134690464),(1452,1121524414547656776),(1453,7969898764533436227717),(1454,1040455769877504071),(1455,12818833502),(1457,101167015452695),(1458,972878685320429701),(1459,846777897163456669),(1460,1040435979876712623),(1461,1013431976379195542),(1462,66498779337617297264885796),(1463,463918595878494230),(1464,972894631594852533),(1466,70126147029240945290018964),(1467,118211795779765),(1468,9408852906269715513494),(1469,8449626707038779580580),(1470,1040432680938946695),(1471,463918596079820822),(1472,495452589698654246),(1473,139650796069038),(1474,1040449725517078678),(1475,103915594285212),(1476,59379332644893),(1477,8449437547608159715461),(1478,633902377769191260138602070178),(1479,60480052568102),(1480,9187505472788638302376),(1481,9408852906269715611798),(1482,1017928977191755954),(1483,8523522077),(1484,77077654905420954740211862),(1485,8301827554674377588872),(1486,56631627399206),(1487,463926292795432998),(1488,8523538463),(1489,1144015472569794708),(1490,77380661366775035649687714),(1491,1153045214564909201),(1492,8523409190730717511816),(1494,1121518367436087446),(1495,1044961022799618249),(1496,1153061708312854707),(1497,1071984270167023814),(1498,7969952822021810364549),(1499,8523726910),(1500,136349576364152),(1501,2751701009),(1502,9445881505702812680354),(1503,109961632350269),(1504,125355601207437),(1505,6510329885),(1506,1044962122311188649),(1507,9445804950009323200717),(1508,9408893443614701092999),(1509,999917878961823879),(1510,77077654905419305472770198),(1511,8523317279),(1512,3557163037),(1513,17614238560735380151456110419145769004),(1514,104465954128007),(1515,8302007721203017785480),(1516,69822545387549),(1517,8486403092793753395252),(1518,119989355976491107170304004),(1519,9371972920119111884869),(1520,70125667436400930337128580),(1521,1031445275377049801),(1522,99517144924293),(1523,12080873533),(1524,63777626147688221615734916),(1525,1148541614803321039),(1526,7859263343234412232836),(1527,9408893446910618443912),(1528,1148544910586355878),(1529,92369111253032),(1530,98966181019700),(1533,14831853662),(1534,544757998046121431976292982854),(1535,125908377215123),(1536,56826302738913760392159300),(1537,2150190453584585897409895756611588),(1538,91812442480676),(1539,7674638256168252833801),(1540,64079746868077093224218708),(1541,53332488708127),(1542,125909182521477),(1543,53332018757692),(1544,53332421550148),(1545,69825498669141),(1546,53332421550111),(1547,4501496501875354673202),(1548,1116962534630105180),(1549,887303695062114436),(1550,1026932878649893029),(1551,9408812373322977894601),(1552,8117540287063797440645),(1553,1144034165945630846),(1554,131403317633158),(1555,6510256208),(1556,876604),(1557,876636),(1558,990910129817329812),(1559,6174507067),(1560,69827176046639),(1561,6174711875),(1562,69825296998447),(1563,103366241058964),(1564,20251647521559262446026768),(1565,262470492148165809933201719312),(1566,1040453574143418569),(1567,25390246441303524251942918),(1568,52230829105175),(1569,7181475876),(1570,32038858743756181790359570),(1571,549495786166698034),(1572,753709),(1573,6778691661),(1574,753723),(1575,56631425687559),(1576,56631627227183),(1577,59380540940324),(1578,463924644064911433),(1579,56631426293839),(1580,9445881511203122577584),(1581,59380540940356),(1582,55531578957860),(1583,8523702366),(1584,8523595835),(1586,16711852201),(1587,8560257638483816398993),(1588,1148544913740849353),(1589,56631627014151),(1590,990910129817288852),(1591,123314344747336099095494722),(1592,1564861),(1593,69827176439887),(1594,67076987691053),(1595,1040443),(1596,4021845122763840700453),(1597,108312969494662),(1598,454914694219014180),(1599,483359),(1600,184668476852469765),(1601,1148555359436914878),(1602,1148545463832068262),(1603,8117535783463230546077),(1604,1148548761762906235),(1605,3221610527),(1606,959366236768223379),(1607,7181475908),(1609,67707889651730002742575252),(1610,579421832775745762476176982148),(1611,269902968788186869195566759980),(1612,1837529677708247086),(1613,1153049061915754605),(1615,1148545463832297638),(1616,1819512527466668073),(1617,8523218991),(1618,127558852821167),(1619,981902380337037398),(1620,53332622827593),(1621,14757962747159198941214),(1622,1148544913472413897),(1623,1148548762098712766),(1624,972895731106521223),(1625,4161232925),(1626,2576128491365168170659189658861612),(1628,69826371108895),(1629,56631627382820),(1631,1117012568382709880),(1632,963840145755914325),(1633,68916741670855888258367620),(1634,8634058124478226407589),(1635,75264155635147806638129303),(1636,216198623388565511),(1637,963840145755963478),(1638,7969952822025031262302),(1639,3800484168587807080484),(1640,4746648413806832134428326526255252),(1641,122408425186410819356295234),(1642,119688342092277903713206338),(1643,900789750972801096),(1644,53332018831433),(1645,1121517267924459668),(1646,9408965499558397796542),(1648,1130504673687797908),(1649,1153061708312854651),(1650,6789217026189180969033),(1651,959366236432547868),(1652,7859209291242790887558),(1653,454892702778163205),(1654,8523395679932774949014),(1655,8560262142083443769477),(1656,7969952822025031950483),(1657,136903694819512),(1658,139654822863034),(1659,999917878962102407),(1660,6789194545579406041221),(1662,8523726942),(1663,1148538315999994054),(1664,66498484090639526938181777),(1665,579420320474669516182225436829),(1666,3154370577),(1667,393261),(1668,756658070088278056),(1669,56631627333679),(1670,454914145738465353),(1671,463914747386470468),(1672,32946918275626545650696196),(1673,56631426162767),(1674,1765480330611507246),(1675,972885833756622981),(1676,67076383744045),(1677,7674638256168252850309),(1678,368657),(1679,53331683303455),(1680,828761849185280133),(1681,1643872141999194156),(1682,1148544913740734662),(1683,1076486768202145926),(1684,140754200223928),(1685,302089409145388850703717744677),(1686,1886474563802689492889026859032582),(1687,53332622778385),(1688,4219246330294658346999938901147780),(1689,140204444491960),(1690,7969898764534845538437),(1691,454910296508121096),(1692,4665489063924366846435385509331092),(1693,569520428118590078569229238409),(1694,9445777926760882086064),(1695,32946955245681382145564691),(1696,972878686528372871),(1697,122060287959250),(1698,7969822201690503389317),(1699,972895730301075622),(1700,7785431311700773118084),(1701,53332488675359),(1702,1035950523265114246),(1703,247610980104290664207699984388),(1704,972878685320413319),(1705,8560194582591139020881),(1706,9408852909568585629841),(1707,4161183792),(1708,68915560935102388437680260),(1709,463922444504735782),(1710,262463237744567271133242507268),(1711,1044961022799421613),(1712,140754200355000),(1713,756691059061342248),(1714,53332153073695),(1715,1062977070912282788),(1716,685850821877394178768682688578),(1717,140204444524728),(1718,6789122481387224572037),(1719,1121526065091354820),(1720,972895731307823254),(1721,140754200363177),(1722,8486358059002610696360),(1723,1153058409308528824),(1724,1126026365982359730),(1725,1121523864994128056),(1726,454917444139032612),(1727,463926292661215268),(1728,9445795942809799827632),(1729,972895731307823239),(1730,6510305367),(1731,9445746397715736633504),(1732,1126026915805282482),(1733,34087612243977),(1734,69825565704242),(1735,990910679573217413),(1736,4161085457),(1737,7969822195093433720965),(1738,6510256195),(1739,7969952809929598738592),(1740,5030592243528567713122289257185425),(1741,2150190453584401461496005454520324),(1742,9187491980684071469264),(1743,1013430876733325493),(1744,9445746397716005183689),(1745,140754200232117),(1746,1153061709118496990),(1747,69825498636355),(1748,507957),(1749,75321446023236),(1750,123709958054086),(1751,50581092057133),(1752,9445881514501254799550),(1753,1153061707440578750),(1754,1049450876786745509),(1755,495452590436966473),(1756,57128534157826009028919432),(1757,8560302678878136598664),(1758,69218973125754595333799996),(1759,7969898764534040150164),(1760,8449581680390569533588),(1761,55529901039657),(1762,972895731106570390),(1763,495452590638293065),(1764,6789163015433138372753),(1765,972894631594926228),(1766,9408879927867479834831),(1767,131398552535110),(1768,140754200355032),(1769,16711950517),(1770,8302007727800557535380),(1771,999917878962176135),(1772,5476483349289677751890474807984134),(1773,999917878962151559),(1774,1121518367436087431),(1775,574473397570472581674774593668),(1776,972895731106242695),(1777,22542404427784),(1778,9445746397716005167305),(1779,1819512527600959529),(1780,81917643235378),(1781,14314894102872073764880),(1782,62870636581021727692275848),(1783,1130525566757953671),(1784,8302007727800892760212),(1785,1153061707440644241),(1786,118761685926086),(1787,1031445275242733749),(1789,118209647952019),(1790,77380661308244735987212496),(1791,990910679572709523),(1792,9445804952206936891567),(1793,1013428677844263047),(1794,1324083581899038729),(1795,7969898764533436170375),(1796,1040432680939102358),(1797,14832099388),(1798,7969930299079227113605),(1799,34088887328785),(1800,999919528296767623),(1801,64383048409796655747317887),(1802,1121523315305283753),(1803,7248511029),(1804,959367887847833764),(1805,1144032512986611838),(1806,118479379334138030998536222),(1807,7563957791726800871560),(1808,2555846082366163931527589801771038),(1809,1062977070777794597),(1810,9150634525732254580777),(1811,1564732),(1812,65289927291497307614773383),(1813,97867676172351),(1814,1564725),(1815,7969898751338625532039),(1816,628911624662493794067850821662),(1817,569519521424225367597751271558),(1818,53332018872388),(1819,120960709206197),(1820,999919528296767638),(1821,544758000333999643855835906182),(1822,999919528229519510),(1823,986407080079573087),(1824,144296340648633082010574631419854062665732),(1825,67075914219597),(1826,101166211055763),(1827,972895729361166471),(1828,1144037465621381325),(1829,55528357437448),(1830,19949194611137382822494212),(1831,10773348927599706152964),(1832,7969961814929628725395),(1833,972888032779960455),(1834,139652338819167),(1835,4161183773),(1836,1008889338652557408),(1837,9408852905719624155286),(1838,9445746397714998100125),(1839,8188035117),(1840,999917878961578119),(1841,8523409192380991725769),(1842,252563344724350999821138575364),(1843,2576128491667288936085707345477676),(1844,1022438075987951764),(1845,119311306784854),(1846,1044936280432255111),(1847,136903760986196),(1848,1116979029250982008),(1849,1144037465621504206),(1850,262463237744553761983627837444),(1851,2089330845372795292462036887445508),(1853,2150158270771006118241827769663505),(1854,17614096561584327188257083268694155310),(1855,17614238570641620622615758229192712238),(1856,423386199231815687),(1857,8781695141205238923414),(1858,454896551270432809),(1859,572004986935435337),(1860,32038674249289998237229062),(1861,1008926177124515936),(1862,262470492037476332790507159556),(1863,122060287959187),(1864,8560118009301034123397),(1865,2028486098790218399601680219283477),(1866,103366241099940),(1867,7933005263191206428817),(1868,19949194611138482535448580),(1870,119687567288493311217205314),(1871,1648378493358686257),(1872,75264266203015660738723990),(1873,414377898989232157),(1874,46733271146525),(1875,125906229543045),(1876,77078245444454833737531554),(1877,17614096571487847391846150224063021060),(1878,990909029500354708),(1879,120960574890117),(1881,454917444138770437),(1882,534850247008262334054359171206),(1883,3557064724),(1884,1071983720276967590),(1885,454892702644117512),(1886,1071984270166999175),(1887,104465752727718),(1888,2150187984958800258232302042628102),(1890,118209849475238),(1891,972878685320405128),(1893,8560194581487600410695),(1894,7969952807728964501637),(1895,463926292795170823),(1896,9371783756843356307606),(1897,454917442997755909),(1898,549493036447842323),(1901,7969961830872748548232),(1903,32039854985043497655443502),(1905,8523726907),(1906,972895729361354888),(1907,3800484189480675614761),(1910,119990389043703778071969810),(1912,7248502869),(1913,7248535643),(1915,7248240693),(1916,137454121795765),(1917,104465752727702),(1918,14647012043646870560774),(1919,101166211055676),(1920,1819524075560099884),(1923,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752893,get4 s2752893 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752893 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a4439c35f10e5 0x117428f8c610e46 0x27a626f84ff0a02 0x27a2579cc4707d9) (w 0x137c28084ff0fe2 0xc6c0e38b988fe3 0x27a6020832305b6 0x2c7633f84d30845)) (q (w 0x20da59ecca10711 0x348455c82110232 0xc8c16d89e90636 0x23d25b0c95912c2) (w 0x2dce1ed83e7163a 0x10fc3c0813910fd 0x2dce54a855b16e6 0xdfc100829f171d))) (q (q (w 0x1c9c39d8ca10716 0x1e0407781390e06 0xf9c21f87f50fba 0x25ca3eec0590c4e) (w 0xe9c4e68bdf163a 0x21ba5d5c3af0c5e 0x156c4e48b1d0366 0xdae1b58b3e963b)) (q (w 0xc8c4f481b3024a 0x1dac58e49e990ca 0x137c3ee8bab13d2 0xe9c2c18137000e) (w 0xedc31783db08ba 0x262426f851f075e 0x11741d3800716e6 0x262426f851f00b2)))) (q (q (q (w 0x27a62c583b70c5e 0x27a447887dd16c1 0x1c3f8858b164e 0x147c27f845d026e) (w 0x137c28083b71312 0x3bc00886a88fbb 0x1f7435386a50e06 0x1642808007076e)) (q (w 0x1aa64c484df0a3e 0x1fe43d687bb12a1 0x1f044a847dd8fa6 0x102c1f089508fe3) (w 0x10fc3e087b714be 0xd432b8ec093d3 0x12144f483b1005a 0x1fc232bc58b19fa))) (q (q (w 0x1fc61ce87fb0f5a 0x16422e80070cad 0x195e4c484df0a3e 0x1fc438185670fb9) (w 0x102c1f081ab01de 0xc8c18d47dd87ba 0xa5c0f0821e93d3 0x32841c5837f048e)) (q (w 0x1edc38187270e76 0x1fa43f387d9073a 0xf9c07781390fc2 0x117452f8d4f0776) (w 0xd44499424780b2 0x250a3ecc58b13c2 0x22643e14b1d86a2 0x23e43dc8815902a))))) (q (q (q (q (w 0xa4415c87d907ce 0xb401a82250442 0x1f74123489988ba 0x16422e84df1132) (w 0xf7474642478b16 0x195c12347dd8762 0x147c27f8501000e 0x91e354898909be)) (q (w 0xd2c32bc3230609 0x1d0459fc1250d53 0xb443508b2710e2 0x1a9c26f86a50e06) (w 0x2782123c24711ee 0x21425b9c3e70402 0xc09e48518eee 0x1c6378a5f0f52))) (q (q (w 0x91a5d5c58508ba 0x91e26f84ff0b26 0x3a325fbc2110cdd 0x2fe6085858d0b3e) (w 0x892623c0291901 0x27a2631c0290062 0xb6c18d4c8185b6 0x8840fe8c809923)) (q (w 0x4dc11a80290062 0x3540414c9d9312 0x81c650822301ab 0xf9c0d6837706e6) (w 0x2fe423d848707ba 0x443c387b90db2 0x62c4ea87750efa 0x1c64e810b031a)))) (q (q (q (w 0x137c28f805901d2 0x1a94381418b9312 0x19fc642418d8d4e 0x1e1e6508390890f) (w 0xbe215ac2b50f8d 0xdf264ec1cf06ae 0x1ca421f437d8e56 0x32de3aa8753090a)) (q (w 0x6aa65ec26f0449 0x108a0d5c033075e 0x337e2ad84d30d16 0x33ee20583e111f1) (w 0x2dcc690c7bb11f1 0x1d4a6fcc2210f8e 0x2eca199c72b0666 0xe2a395c6750d96))) (q (q (w 0x39e63e38ca106ee 0x159c38182d305d2 0x353c1f087dd0ffa 0x7544ea87770efa) (w 0x117400384df03a6 0x1e1411242e980b2 0x1ee46508d0519f6 0x1ddc3ba877d0f8e)) (q (w 0x159e02c800713aa 0x10e42b48dd90279 0xe1c6fc87930efe 0x8941488ca1057e) (w 0xb4c2b3802d0442 0x327417482f505f2 0x140402c845d000e 0x262426f851f09fe)))))) (q (q (q (q (q (w 0xf843fa87fc85d3 0xf9c1ce456987ba 0x15a41dd8a5f0fc2 0x1e4e22e873b0e06) (w 0x25ec17482d514fd 0x1ddc73c4247848e 0x2722174c0070efa 0x162c3fc4a7f8366)) (q (w 0xaec15a4dd98b3a 0x328413b82e8856b 0x1c3be82d305d6 0xa443c2822084ef) (w 0x1c3bb87c7056a 0xaee1a989d0856b 0xba61b983770f8d 0x2fc14c87850445))) (q (q (w 0xd3c0c487c7035a 0x1c3bb82e90712 0xf8420581aa817f 0xe2c1bb82068313) (w 0xb4c1758ca1043e 0xa66174838c8357 0xd3e3bb81cf05de 0x195438182eb0725)) (q (w 0x250c6504785843e 0x30a417486b70716 0x73c0d582f093a3 0x30a421f83e713a2) (w 0x27541ad87df0b3a 0x14412877d0eee 0x16408787750f72 0x13ec6e1800701d2)))) (q (q (q (w 0xba43968b3c93a3 0xbbc0c687030fba 0xea467d81cf05da 0x1df43bb84df1d26) (w 0x1cb608787750f72 0xd3e00380e9069d 0x159e1ab834d0acd 0x11841a7827705e2)) (q (w 0x1cb46a7843508be 0x1c074810f13aa 0x32843c2427780b2 0xbc437d82d30356) (w 0x9dc0ea8c430ace 0x275426f89d109fa 0x43c3ba87b90efa 0x6ae00380e900b2))) (q (q (w 0x1c60182b5043d 0x147c0d5824684ef 0x6020d5c98909be 0x105447c82bf08b2) (w 0x8d4014803118c6 0x13f40c588f717f2 0x137c1ee83e10312 0x32cc6504181800e)) (q (w 0x1df43bb80bf05d2 0xd741c940bf800e 0x1b6405f834f8572 0x1c11a89d50022) (w 0x137c28f805901d2 0x6dc51540bf9312 0x23c447588410ab6 0x318c27e82bf0316))))) (q (q (q (q (w 0x4040c080bf0066 0x16412380e9026e 0x6ac4c484df0a3e 0x10fc3e08206817f) (w 0x353a0c0c3dd07c2 0x62e27f850108ba 0x21420d5c45f0e8d 0x16400380e9021e)) (q (w 0x2fa103c4df0a3e 0xcc05c42358b26 0x137c4c484fd0a3e 0x8d430140b9800e) (w 0x104c1dd40bf817e 0xea41f187dc846b 0x148c09d8004848f 0x137c1d48247087e))) (q (q (w 0x156c6c34435820e 0x17642e9843488c3 0x159e02a8918886b 0x10fc002813b0a46) (w 0x1cb626f85d90ba6 0x148c02b80510441 0x10c00745678ace 0x1e1609d8522801f)) (q (w 0x1f760e481c7062d 0xd8e0e7836305f1 0x244c428c2d50f01 0x140445382f5076e) (w 0x148a453c1d509fe 0xb5424185d913aa 0x140417a88a7076e 0x229e0ea800709be)))) (q (q (q (w 0x1d7a13bc2d304ed 0x1dc42dd49138d96 0xb5417c81d3193a 0x328466445bb85e6) (w 0x297c3fa89e100f2 0x2074159877a9233 0x14402b86b70446 0x246648c84830a46)) (q (w 0x1bec16987410b76 0xbe41798c2903a6 0x197a2ddc35b193a 0x4e410085e31686) (w 0x27843c087f71012 0x274621f87f90faa 0x14042b5859d0b75 0x16ee26f800709fe))) (q (q (w 0x353c4ea8cfb0a45 0x1d14350845f0e5a 0x1ee417586fb09f6 0x137c17685670eea) (w 0x1d160038107021e 0x1cb46ec89d5088d 0x43c26f85670eee 0x2cf62ce8007020e)) (q (w 0xbac3a284fd1852 0xbae2dd84df05da 0x1d1c3a2c45f0d6d 0x20941ad8daf17f3) (w 0x18ac3658eb89967 0x1c0028cb29993 0x32ce2dd84fb05d6 0x1f7c3a3845f1231))))))) (q (q (q (q (q (q (w 0x387248cc4df189a 0x43c52f87d5086a 0x73c1778918886b 0x63427d8cb30ace) (w 0x16ec08784df05d6 0x148a48cc007017e 0x120c2ec8cb3827a 0x14008843f0f4a)) (q (w 0x41c087800709be 0x167415989328023 0xdfc1c649338726 0x208267dc2550fb6) (w 0x1c0c410c6b70fee 0xacc67d87271286 0x14402b82230cbe 0x12242eb85d90a46))) (q (q (w 0x63400389330906 0x1d026c3c59d09be 0x42410c7031042 0x2cf40e782ef1b0e) (w 0x246427e85650b3a 0x2fc2dd82eb031a 0x1ad413b42eb89be 0x39943138c530e06)) (q (w 0x2a3421c856d0a46 0x1cb459e801113aa 0x159c453810f020e 0xbac0ea8c4b1886) (w 0x9de05f800709be 0x148c5b7840b12a1 0xeec3c080ef05d7 0x16ee3de88f88873)))) (q (q (q (w 0x178a396c143106d 0x297c40483e30f0a 0x1ed23c2c0010faa 0x104c19b83bb0fce) (w 0x11f4291805100ae 0x148a453c0010906 0xf8c03c833700ae 0x229c3fa8a5f0f6a)) (q (w 0x176474689198002 0x1efc1754b3d8ba6 0x297c175c0e90f6a 0xcc59e84651232) (w 0x148a6c3c5d30bb2 0x1c26f89d50312 0x353e6a781898066 0x24643fa82eb0311))) (q (q (w 0x1c26f80330752 0x37e62ed887e85d7 0xcc00382eb14bd 0x298c0e6856685d7) (w 0x63419180eb13da 0x3876080800704a6 0x25e24b3c96705d5 0x39964b689651992)) (q (w 0x39e631586750c8d 0x285a133c04104cd 0x10454d4a178082 0xda602083689537) (w 0x27ea543c041150d 0x10450249fb8082 0x2e660208b98940b 0x2fba5e6c0411799))))) (q (q (q (q (w 0x10400c4bef8082 0x7e020801e8033 0x2f22011c0410045 0x1046684bc98082) (w 0x340e0208d0299a3 0x2e3264ac0411929 0x1044e94b8d8082 0x33160208cc493a7)) (q (w 0x3aa2749c0411d41 0x10453b4e9b8082 0x1e6c3d981e08083 0x3a8613981e094ef) (w 0x1f22396c13f0e59 0x1ecc1ce8703066a 0x3bcc3ef8ea10f5a 0x13ec61582eb0ada))) (q (q (w 0x229c2b380090066 0x137c10a80bf04ee 0x1c0c20587f0866b 0x62407480eb0a46) (w 0xcc10a827709be 0x1f841ce87028313 0x62472083bb01d6 0x2fc26f82eb0ada)) (q (w 0xcc10a800704ee 0x3a44ea4189866a 0x387447b439d800e 0x6241ce84468f93) (w 0xcc3e480bf066a 0x62626f821504ee 0x148c02b8051066d 0x159c7278081066b)))) (q (q (q (w 0xe741f68522888f 0x20343d787ef088e 0x117c53c85e31012 0x62421784330752) (w 0x85413b80bf09be 0xcd20c4c03309f6 0x1e6c3e987b30906 0x408887c90f2e)) (q (w 0x388219ac0070012 0x120c76085691b1a 0xe74726852301d6 0x120c6594447800e) (w 0x1ee43df87d50efe 0xc014803111f2 0x111e19a8007088e 0x1e7c5b780e90221))) (q (q (w 0xcc003843f14be 0x80c3d98e4e8eff 0x444726879b0ace 0x854003827709be) (w 0x229c1ce85228407 0x11823cdc42f0906 0x4dc5b747e18ed6 0x203600c88628fe3)) (q (w 0x17142e4827712cd 0x164c61580bf0b7e 0x229e26f8e35042a 0x117c6c389191a9d) (w 0x1f2427e87df0e8e 0x41408585a106c2 0x1c13b80bf09be 0x80410f4967842a)))))) (q (q (q (q (q (w 0x1d1c1af87c303c2 0x203c22f87af1942 0x6242f18e211012 0x229c0038277017e) (w 0x85427e8033189a 0x4ec74c480989be 0xb6c32b480f800e 0x254468280828caf)) (q (w 0x1ebc3e187c10f1a 0x1fce1f687eb0fe6 0x242b38a770221 0x195e080865692a3) (w 0x2f6c4788cdf11e5 0x25443f986510cae 0xd7c407852307b6 0xea422f87470696))) (q (q (w 0x1c13b80bf1b0e 0xe9c6268967114e 0x137c10a84fd0066 0x3a84159821e8caf) (w 0x1a7c32a87b70f9a 0x397c2918b6f0e06 0x15b477980e901d6 0x62440482030866)) (q (w 0x1c13b80bf0cae 0xcc6268967114e 0x62626f821509fa 0xcc0c485d90f35) (w 0x9dc05f84df09fa 0x2f540124189842a 0xb6c1918ea715ee 0xae41c9465790da)))) (q (q (q (w 0x1ff23cdc9330d3f 0x784381821f0caa 0xd441af873b1942 0x37643fa87b10f36) (w 0x3a6407585230906 0x1c13b84df1c9a 0x167410a80bf0aca 0x4f440a87a08fe7)) (q (w 0x120c2ec85230f43 0x318c15982b90fb2 0x167419a87f30006 0x2fc26f81890aca) (w 0x259c10a800704ee 0x30a416886a88313 0x137c0c488f7031a 0x626080821504ee))) (q (q (w 0x1cec3e387f70e05 0x34ac10f46a986a2 0xdd478082bf06be 0xcdc5db808306f2) (w 0x2dbc38186550ca6 0x80c74c80eb0a46 0x111c2eb87f5066a 0x259c3918f070bb6)) (q (w 0x137c13b85d1114e 0x62453e878d0f6e 0x80e10a80bf000e 0x318c15982b90fb1) (w 0x137c17584fd0406 0x17442ed800704ee 0x1c8c78380bf0bae 0x318a101c2150312))))) (q (q (q (q (w 0x1f246148bb7070e 0x9dc26f82030d46 0xe420c4c189042a 0x784101c21f052e) (w 0x1aa43fd82b30f6e 0x78639d870306be 0xeec1bf8d8b0825 0x1f3412a87e90fb6)) (q (w 0x3bc0f0865f0402 0x11f4244852313aa 0x1c48c8e210906 0x148a0f0c35f06a2) (w 0x4e43f284390f26 0x1fe421f87b50f7e 0x7842ec8465167a 0x33ea0f0c0071232))) (q (q (w 0xcd61c982eb8566 0xe4a19bc8210e4e 0xeec209837f8436 0x1d0435b88230fce) (w 0xcdc32c865f0dee 0x148c4ea80ef0d3e 0x3884241847d0912 0x1e6a19bc0071232)) (q (w 0x9dc0f083370bb2 0x2fc2b58501000e 0x62427f859d10f2 0x1e820f0c21509be) (w 0xacc15c87d90bb2 0xb444c82250a46 0x140448c8003006a 0x6242b584ff0b3a)))) (q (q (q (w 0x85400380bf04ee 0xd7c4e8400389be 0x15a4291879b06a2 0x1f043f284390e06) (w 0x29f43fc8a5f0f6e 0xc0f085d70e46 0x140400382771232 0x167443c80bf0ad6)) (q (w 0x85426f818909fe 0x21c41688b3e8007 0xc47b818d1852 0x624593827709be) (w 0x1b2c3354003842a 0x88c02885228313 0x7865b98cce831b 0x148c2418ec113c2))) (q (q (w 0x18dc35a85671d32 0x1f7c3a187470e4e 0x8540038277017e 0x13f41db8a8d1896) (w 0x393219bc00309be 0x18c42b3870301d6 0x1c2b68ef30c6e 0xa6c14b8bb6870f)) (q (w 0xeee3918c31043e 0xc4759862711f1 0x10e608880010052 0x1c0c16b81e10f95) (w 0x189c31d87370d6a 0x111e39b8c1683c3 0x88c14f8d910105 0x1f340048201171e)))))))) (q (q (q (q (q (q (q (w 0x32841af811104b6 0xedc19b87890f32 0x10fc3fa8a8d189a 0x164c71a88791d3a) (w 0x2fc26f85c50b7e 0xc625800704ee 0x20c111425b842a 0x1e2465085699a0a)) (q (w 0x1fe43fa89e11c42 0x148c2418ec116e6 0x194e003800901d2 0x328424181ff0319) (w 0x1e5c3ce87d30ef6 0x63600381111c9a 0x194c3918c1714f1 0xd7c1c3818d01d6))) (q (q (w 0x13f46268337076e 0x2fc26f89a5151a 0x8540018c4b04ee 0x49418341ff84b6) (w 0x23c443582db0646 0x27845b98568866f 0x1fe43c487f51942 0x18dc58e80071d82)) (q (w 0x148c76081e103a2 0x1c3fa8e210272 0x1f2a1c3c0090aca 0x892101cca10406) (w 0x20c69040d581aa 0x35415982bf0f8e 0x80c3c587910152 0x1bdc3a0835106be)))) (q (q (q (w 0x20e1d783b70c76 0x1c0c393873b0669 0x26bc04181d10c6a 0x176429180ef088e) (w 0x120c23e848b0912 0x2fc26f8009070e 0x7fc12d82151896 0x20e00183af076e)) (q (w 0x18dc0408b1d1941 0x4ec76785670a46 0x1fd471087ed0eee 0x250c17540818ff2) (w 0x1cec77687c68153 0x18dc15980a906a2 0x159c72582230c6a 0x148c4ea805700a2))) (q (q (w 0x20c04084830bb2 0x9dc26f83b7075e 0x96c0018c4b000e 0x85405f81ff0aca) (w 0x78463c863880af 0xa5c0c040818c4e 0x30c041c21f0716 0x18fc47c873d00fe)) (q (w 0x1e543fc87bb0fea 0x15942418ec1087e 0x27846508c8a8153 0x74463c8aaf06a2) (w 0x1fd471080810152 0x3a407585230906 0x10e2054c5650012 0x1e92061c7990f76))))) (q (q (q (q (w 0x393409e80290b76 0xe3206ac0070ace 0xd445578c79188a 0xc40e8818d049e) (w 0x176429189af01aa 0x30c6ec84830912 0x137c02b85010152 0xc625800704ee)) (q (w 0x2fc0ff856504b6 0x7847604057842a 0x1d02054c0090fea 0x148c07784471dbe) (w 0x2a639183bb0152 0xb5c0778b43083d 0x18d478087030ea2 0x137c1d780a903a2))) (q (q (w 0x312c2eb87f50e46 0x1c05f85650006 0x20a054c009042a 0x1ad439e8e670d5e) (w 0x1fd4417863f0776 0x20e2b285d71d82 0x3c0455783510f0d 0x20404181d118f2)) (q (w 0x140407480eb0a46 0x1fd426f80090152 0x15940018c4b0bae 0x2fc003805703fe) (w 0xd443e24081842a 0x18d431b87030e82 0x14041db87770ace 0x1c8c3fc80810186)))) (q (q (q (w 0x7fc2b280570bae 0x1c13b80bf09be 0x15e10a80031896 0xe4410f82970f8d) (w 0x1ad42b382b50eee 0x1d1c082810b0c6e 0xd545938a8d09fa 0x137c02b85a106c2)) (q (w 0x21c202bc003000e 0x7342d0834b16ce 0x310c6158c290646 0x85413b805711ee) (w 0xfa43bb40038006 0x1fe4291810b020a 0x15e26f8c4b09fe 0x206241847d081d))) (q (q (w 0x20e04e86991b75 0x2745eb88b502e5 0x1a345ba40a98ab6 0x7c40640bf83d6) (w 0x1aec32440c38046 0x63634681e701ab 0x223471a83a7017d 0xc1a05fc4df0b92)) (q (w 0x178a0f0c1c9038a 0x206a0ffc42f0866 0x1f2a101c0190046 0x2ad2127cc4d1892) (w 0x189c291825b989e 0x2fbc213888f07b6 0x2a34442809d0d32 0x3a743dd887d017e)))))) (q (q (q (q (q (w 0x172400184a708ae 0xe9c61989a50202 0x13205fc4df09fa 0x2fc30442778156) (w 0xad631b81de817f 0x3a741788daf0f62 0x1d1c3a1845f0df6 0xe3216bc8cf06b6)) (q (w 0x93e12783930526 0x115c3fa887f06b6 0x30cc2df85c50b92 0x2fc30484df09fa) (w 0xc8c19382d6817f 0x13f461989a50066 0x2fe05f800309be 0x395216bc6fb05e1))) (q (q (w 0x93a05fc519017e 0x1f8446a42eb8efa 0x176443f4335951a 0xeee2ad8a24870f) (w 0x1f2a20fc26b0725 0x2e3221cc34d06ae 0xd8442e44478ed6 0x93e0d9824f0917)) (q (w 0x2e2c0f88bf31799 0x93c19a88dd14c6 0x239446d887d08ca 0x16f400184df1136) (w 0x30cc4d28101017e 0x2f32127c32305b6 0x7a40f1844f0286 0x15c3bb833701ce)))) (q (q (q (w 0x12f44ac8e8b07d2 0x1a642138bef0992 0x30cc45b892b013a 0xb6c17384fd074e) (w 0xf6c26f8a8d0646 0x109e26f80a8866b 0x209c00b81ef1719 0x219407381b3115a)) (q (w 0xb6c17381010222 0x1cc46d2892e8ad3 0x1dac2b4818700ae 0x1fe43cf8335084e) (w 0x16f4241851d087e 0x13f40198c33017e 0xc8c26f8a8d049e 0x24ba02bc9a50202))) (q (q (w 0x7f45ce89590152 0x148c09b8e0913d2 0x93c16d80bf00ae 0x40419184df151a) (w 0x2a449b4057934a 0x137c546805712c2 0xc8c4d28101017e 0x7bc5024057849e)) (q (w 0x22b4106881f062e 0x195c3bf81b312c6 0x1e143bb80e7020a 0x255c44685d90ff2) (w 0x69c02b81e112d6 0x30cc08080bf049e 0x269426f84fd0066 0x15e19182db05ce))))) (q (q (q (q (w 0x15c22f8a670e8d 0x137c27e89a50202 0x1d0a02bc32305b6 0xc8c02b856d14ce) (w 0x15e4d2810105b6 0x18dc127c2d70e85 0x109e70b835b066b 0x2a454a451d919e)) (q (w 0x109c31784df11e2 0x2352054c51d064e 0x14446f86790826 0x73429186590c9e) (w 0xbc4241847d0912 0x4437d86f7086a 0x1ac422f87430fbe 0x233c46e8e1706b6))) (q (q (w 0x15c05483a71866 0x269408084df09fa 0x23d2213c003017e 0x3a43bf85231186) (w 0x1fe43c28777020a 0x1476479803309be 0x1d1c4ed81b317cd 0x14741d4845f11d6)) (q (w 0x23c443f85d90ba6 0x13f402b80a91866 0x2fc4d2810109be 0x109e21383270006) (w 0x1ed402887e70469 0x120c23e81df0a46 0x1bec21a8daf05e2 0x117c3a187df0022)))) (q (q (q (w 0x2a42138e1706b6 0x13f4619803300ae 0xc26f89a50202 0x2745eb4057817e) (w 0x2dbc49b40a98ab6 0x8d61f18522817f 0x7c00c80231105 0x20e2ad8082884f)) (q (w 0x2a345ef89cd014d 0x137c0d3896b09fa 0x215a053c2db0646 0x6c441d4435940e) (w 0x1a646c0451d90ae 0x15b62c980568ad3 0x16ee0f586930481 0x21122f1c3510719))) (q (q (w 0x1cb45cc46359aaa 0x18fe45b81e303d2 0x236c31f85a1066d 0xc8c2b680570006) (w 0xdae552836a866f 0x217409281b3088e 0xc8c16d80031136 0x28141b489e6888f)) (q (w 0xf8441a463f8706 0x148c1b48985104e 0x4dc09f8209041a 0xb6c31f8efb062e) (w 0x276c45681e1024a 0xc8c26f81250366 0x19566dc830a8ca7 0xc5c0a88a0503c6))))))) (q (q (q (q (q (q (w 0x5ca32bc2db13d2 0x27743b2809d062a 0x2e3c1f086c110ca 0x7f4106886f173a) (w 0x69c398886d0cae 0x82c4f4465790b6 0x4a40a680250d53 0x195e16d86570232)) (q (w 0x940f180950ca9 0x27a418b813f140a 0x21ba32ac85b05b6 0x19540fe820d173e) (w 0x276c456886d10ca 0x50c3544655834e 0x195408c8129004a 0x168422386530cae))) (q (q (w 0x15b402b85830b7a 0xcde19b832305b6 0x111e04e855b02e5 0x2b1a2b6cac711e1) (w 0x1d45f74655866e 0x129c207841517b6 0x276c475876b0c3e 0x2f6a32bc8cf064e)) (q (w 0x148c357c3db163e 0xec43c287810272 0x23ac32b83af152a 0x160c2de84df13b6) (w 0x6cc00188cf064e 0x10fc47885a110be 0x19542ce85651c42 0x195e19b88e700ae)))) (q (q (q (w 0x2a540f38b7b0475 0x5d4502870d0ab6 0x82c045831d0636 0x14045fa8863074e) (w 0x227c08081170246 0x195a39bc1b3064e 0x168442f8737070e 0xc467805709be)) (q (w 0xcde19b865511e2 0x27aa1c3c5d91115 0x48c41b46558286 0x2745f74657822e) (w 0xf8c1f4892b12b2 0x137c002813b0a46 0x164c46d83271216 0x18dc3c2473b8006))) (q (q (w 0xb5401a87410eee 0x140417982f90df6 0x3764710843f0e76 0x242c2ce856509be) (w 0xcdc02b859306b6 0xb1416482668e77 0x164c1c3873a8efb 0x39ec1c9438780ae)) (q (w 0x16741ad8c7f1a0a 0x10d441c85d90e77 0x17f42b281b3036e 0x204442477f800e) (w 0x1e1608084fb0776 0x1bfc7048659111d 0xc9c3c282f305a2 0x1224291813710fa))))) (q (q (q (q (w 0xc26f8e210906 0x1dfc00385fd0aca 0xd6c02b859d070e 0x156c26a4785866e) (w 0x8d609d82348f0f 0x140417983b110a1 0x10fc26f82350022 0x23523c4c0070bb2)) (q (w 0x18d23c3c83f0f0e 0x1e1c193810113b6 0x1cec2ce835b0f12 0x160c2b280070bb2) (w 0x297a31ac0030b7a 0x1bec01a87410c6e 0x18d428082f305f2 0xd6c3c285d90f12))) (q (q (w 0x1c2b284df0b3a 0x15c19b83870efe 0x3a5219bc0570b42 0x176444b438783d6) (w 0x8ec15183688c6b 0x287c04a81e9130a 0x23341068e09062e 0x189c55a473b85b6)) (q (w 0x8d439d897307c2 0x276c0d3893712d6 0x37643dd81b3024a 0x23f419186351c62) (w 0xc472856509be 0x164c4b0859d1246 0xcdc02b85a110ee 0x27450f81748c6b)))) (q (q (q (w 0x1cee4e689371b26 0xf6c3bfcb1f12e5 0x1ddc09c852316de 0x102449183b117be) (w 0x34b211ac4df046a 0x204291841300a2 0x1e24710848308fa 0xd6c0d983270e76)) (q (w 0x23942b284df0c6a 0x25842ce89230006 0x15c2d088770b26 0xab40644057866e) (w 0x1ce21280730976 0x2ad431385bb12d5 0x82c32a807307b6 0x111c08c882d009e))) (q (q (w 0x8d44e68937013a 0x258426f8501074e 0xc9c50f8e0912e6 0x225c00188e505b6) (w 0x32602b8a8080e7 0x1d7211ac10f0739 0xab620384990936 0x26ba020ca050081)) (q (w 0x18fc77d43378d82 0x7c01245bb824a 0x255a31ac0190046 0xe3a31fc8f1034e) (w 0x129c20a473b98a2 0x1c08582ea8f0b 0x137c27f836101d2 0x147c02c84ff0172)))))) (q (q (q (q (q (w 0x16ea05cc98909be 0x236c45b886b065a 0x21941f0886e85d7 0x111c16d86531c12) (w 0x4940d9836a8b77 0xdae50e885d1732 0x1aa22ddc0030b76 0x464094802505b6)) (q (w 0x27dc1b585bb024a 0x16842c181370006 0x147c09b800305d6 0x2e42d0898909be) (w 0x3824171886285d7 0x111c0b68bdb012a 0x137c4fb8737115a 0x23c442f81b3119e))) (q (q (w 0x147c05c85a105d6 0xc26f8989026e 0xa6205cc0570192 0x3a408782350eee) (w 0x18dc0c5429986b6 0xb5401a82470e82 0xbcc17c85010df6 0xa620c5c7df09be)) (q (w 0x242c193804104d2 0xd6c0c58137116e 0x16400188db1216 0x15c4c484df0a3e) (w 0x382214cc0c90172 0x376427e42eb85c6 0xdae26f83dd048e 0xe4c1c682bd05d1)))) (q (q (q (w 0x6cc2ad8a2a8b77 0x194e42e88d5107e 0x1aa60d981b71071 0xeec42283271b91) (w 0xe742dd86530d52 0x1ddc1b58101026e 0x1f7c0c58107021e 0xc26f8b3106b6)) (q (w 0x137c28f8059000e 0x2e414c80571312 0x62e00f82028173 0x24da101c59510ed) (w 0x2f7a14cc9cd0d1e 0xf6c20483e10efe 0xeee16d8e0886d7 0x40402b8603014d))) (q (q (w 0xc47281c1143e 0x13ec31e40a78172 0xeec4b98627014e 0xc1c4b58a1f039a) (w 0x40416d81a70382 0xc05c88e5065a 0x26220e0c9a5014f 0x1efc03945bb826e)) (q (w 0x147c1f387f50ff2 0x25cc053892309be 0x111c09481b70776 0x21dc2cf858d126e) (w 0xcb42dd82990366 0x2a044b0800311ca 0x25fc0e080b900ae 0xcb42dd83bb12e6))))) (q (q (q (q (w 0x2e4472805709be 0xbac41640738006 0x5b41f0809512e6 0x111c0d98937115a) (w 0x21dc103832712c2 0xc4728101021a 0x23f428f8989026e 0x15c26f80b900e6)) (q (w 0x1a4c6a98d6480e7 0x1c345e240a79756 0x25820e0c6871c12 0xc47280c90152) (w 0x15c26f851f07b6 0x14041b580b9126e 0x2e4472851f00e6 0x15e00184df00ae))) (q (q (w 0x1ce41a86871789 0x220a05cc20d062d 0x156c72940c9827e 0xa662ad8e2e840f) (w 0x21f21b5c3b11d55 0x167e00180570bb6 0x21f22ddcba110f9 0xb6c182834b179e)) (q (w 0xd745a1465393ee 0x91c1c684851d82 0x21f41bd81390eaa 0x140442e858d08ba) (w 0x194c0808125134a 0x31844c4851f00b2 0xc26f88d10b3e 0x3ac16c424780ae)))) (q (q (q (w 0x313453c86310e06 0x1c8c01984fb14be 0x1cc41342d98fea 0x69c4464073874a) (w 0x29e41d786b686bb 0x137c27d82d91cbe 0x1c8c78387f51046 0x18fc4ed892c85b3)) (q (w 0x240758af28b1b 0xc465d83ec8b3f 0x16342cf81110002 0x19ca2c6c32d034e) (w 0x223c10683171546 0xb6c07587030c4a 0x223c06483ba8b3f 0x22b42cf8111004e))) (q (q (w 0x148c1ed858d16de 0x1f543f58723065a 0x10d42e880070bae 0x442064c5c70bb6) (w 0x324074813d0002 0x137c16c84fd0b42 0x175c2e885db048e 0x1ea43cf87231e0e)) (q (w 0x32602b800714fa 0x24ba16cc3af06b9 0x2d6a2c6c95913b6 0x1cc4428857139e) (w 0xcb42c683bb027e 0x2212039c435115a 0xb64445858d93b6 0x14045938435065a))))))))) (q (q (q (q (q (q (q (q (w 0x176c2e384df0192 0x1042064c24700ae 0xb661f1852300a2 0x111c09f81431105) (w 0xcb45f2888b110a 0x18c659388568b3f 0x18fe44580831109 0x18c608081250c61)) (q (w 0x32602b85db0192 0x194e496844712ad 0xde44f98dd914b1 0x2e843918987027a) (w 0x147c02c839918c2 0x1a3e02b898909be 0x1a3a363c29f0d8d 0x3a1c4c4873781d2))) (q (q (w 0x1dfe064805709be 0x14041d78ba106b9 0x91c02b84df0efe 0x15c5d0863086bb) (w 0xf9c347435d86ba 0xe644ea810b00e6 0x137c28f805907b6 0x194a039c98901d2)) (q (w 0x3b4a085c32d034e 0xed421f87810066 0x1ca43aa84850216 0x1cc590837b0dee) (w 0x1641cc8137048e 0x3a41ae84df0a3e 0x2a0402b80c91312 0x1e0465b40738192)))) (q (q (q (w 0xedc2cf837b0272 0x1641cc81370216 0x42e22e84df0a3e 0x2d0c73f8303071d) (w 0x69e31387550d8a 0xde43a58205171d 0x3bc3138703034e 0x161422e813d1756)) (q (w 0x1404540810a81df 0x262426f8073134a 0xd7412380570192 0x15c5d0863e80e7) (w 0x4042808a81074e 0x324123835d00e6 0x1cdc280407389be 0x33f4242898909be))) (q (q (w 0x32602b84df0a3e 0x15a085c6270769 0x3240d3c0731bf2 0x91e3578a948193) (w 0x13ec223860311e1 0x4dc00188cf0202 0x4e407743039312 0x16463083b70f02)) (q (w 0x23c463787a90f82 0x23d41f384090152 0x262409b83db0382 0x27dc18189a511ce) (w 0x233c26f851f048e 0x1cc0d380c90006 0x29c47940ef80ae 0x269405488f101de))))) (q (q (q (q (w 0x70447a83e70606 0xf6c09b89f7013a 0x10241d3898900b2 0x233c26f851f048e) (w 0x69c06480730006 0x734340824080e7 0x83458f888d18ba 0x10541ed8075111e)) (q (w 0x8d422c852316de 0x137c16c85010022 0x15c2e885db00e6 0x4626f84fd064e) (w 0x10d4053c3270b19 0x137c2808101021a 0x442ed85c700e6 0x10d40b6401180ae))) (q (q (w 0x222a064c101021a 0x15c2ed85c70022 0x3be13982f08023 0x69e3a88e9f0715) (w 0x21f211ac4c10c3d 0x15c2ed80030022 0x1d0413981de8023 0xec41d7835b05f2)) (q (w 0x15c39180730006 0x2d6c0788882848f 0x273c05387a3040e 0x10d442b8247110a) (w 0xc9c2ed85c70b42 0x117421f87b709f6 0xe5c02b85d70ba2 0x81e618838a814f)))) (q (q (q (w 0x15a008c0a70021 0x222c00880731462 0x4602b85db0b8e 0xbe413980350569) (w 0x21f2053c35b0e82 0x15c00185db0022 0x43c3bb8dd88023 0x91e28084fd020e)) (q (w 0x13ec6ec87b1014d 0x33f424282470e46 0x137c003851f00b2 0x41c0878e74814f) (w 0x26a427f8d190666 0x33f402c829f014e 0x261c00389890a3e 0x15c00184df0e46))) (q (q (w 0x702008c01100e6 0x9c40ef40579402 0x103a039c2f505e6 0xedc4f640a788b2) (w 0x20644b280e70c72 0x21c41a58985070e 0x1a9c35085a10e82 0x23dc48b86a504a6)) (q (w 0x259458f896c81cf 0x148c62183db07d2 0x83432d896c8383 0x91e35286a303fa) (w 0x2c7c4b283af0c71 0x1a8c3508db712da 0xc00888e10d4a 0x81432d83ec84a7)))))) (q (q (q (q (q (w 0x39a102c7bd0fde 0x1b6407589a50286 0x148c1ed8253040a 0x1c0c123831b026e) (w 0x94421d86a709be 0xc47086a50d46 0x4447b832305b6 0x77409b81c081cf)) (q (w 0x1b6412387b30636 0x137c07380090002 0xb6c00188e10496 0x25ec00888f70646) (w 0x22a433740038022 0x39e0fe8b9e8023 0x2e8443f40eb92e2 0x131c1e184248383))) (q (q (w 0x91e5dc8b98840b 0x21d2125cba11129 0xf9c0bc4253972e 0xad61c287dc84e3) (w 0x19b216cc5c91501 0x16a448e43038d9e 0xd765bf89708667 0x17bc2f485b11239)) (q (w 0x164c6a58894876b 0xfb626c8622876f 0x223221dc5931a19 0x111e1f0851f0b92) (w 0x163609283690615 0x192c32480491021 0x17461bc89868b3f 0x399a318c5c7130d)))) (q (q (q (w 0x16c4011463f8d6a 0x92c4be46538b52 0x1a3e0e088fc8497 0x193a199c5b10665) (w 0x2472357c6b90782 0x81a367c5e90bde 0x1244203420786f2 0xc6236cc429085a)) (q (w 0x2e8444247039c4e 0xd601a8a128e6f 0x222a3a5c3a7181d 0x1e1e4b0877f9742) (w 0x19723c4cb410741 0x10923c5c41100a6 0x162c4f0478d893a 0x348c35b458b8b3a))) (q (q (w 0x7346bf89688f23 0x1e5644e84068f27 0x1bd23cdc4cd0c45 0x1a446b947a18992) (w 0x4fc0a188268d23 0x7140e3823c8f47 0x2f1420d82428f53 0xf9c746441b841a)) (q (w 0x25fc4b843e987d2 0x1ef617083848f67 0x21da3e2c3310ffd 0x1a244b147c9821a) (w 0xe5c1b547d98cfa 0xd8e1b1890c86d7 0x192a1cbc08d1241 0x28223edc3c903e6))))) (q (q (q (q (w 0x209a3eec8ab013a 0x1f860118019003e 0x1fbe36586cd1845 0x1fce4be8bcf1129) (w 0x64a1cbc097072d 0x43451141938d9a 0x3b9c4b947f790ca 0xdd45a147fb92d6)) (q (w 0x99a3fec7530e9e 0x19d46b347ff994a 0x1c6e195871a9013 0x3c02407c4ad0c0d) (w 0xb4c4f048118fea 0x15740d98622902b 0x21460e782f09043 0x13d243cc1231575))) (q (q (w 0xd2407ec0fd0afe 0x306a1a4c2e114e6 0x150c7314045808a 0x22662f88e3c8aff) (w 0x3a9a44ec54115f5 0xc9c32a48a785b6 0xeee19083ba8cab 0x37ca357c68b0d5d)) (q (w 0x150476d48a98ed6 0x22d61938e6c9157 0x39320c9c67f0325 0x1a1c20d48c3800e) (w 0xfa61cc83e88837 0x3a920c0c3e30301 0xe640c043e386ce 0x245e6a588968303)))) (q (q (q (w 0x193a48cc55f0e3d 0x1c2418f493387a6 0x259e707885292a3 0x261626384bb0031) (w 0xb6c4538ab9048d 0x5ba123c8c90646 0x43447549898122 0x8c40649a590ca)) (q (w 0x20362f785e91792 0x27363158a9d1011 0x23324e7c3270081 0x27460e381cb193e) (w 0x7c01180190749 0x276e1bd887c93ab 0x2b3c17c81db1211 0x279e023851693bb))) (q (q (w 0x2b7a4f4c34d1941 0xe3417989eb86e2 0x23e60e988f893db 0x19e631586791475) (w 0x99a12ac2551955 0xecc4f749f38546 0xbca4f7c1db19d6 0x1c3418b4a0185a6)) (q (w 0xf6c36083710ce6 0x148429281bb131a 0xd5c20f82f88377 0x1a0e3418ad2883f) (w 0x114c00f8023073d 0x147a503c3d10796 0x32821ccc3990736 0xe6e1c9838d06ea))))))) (q (q (q (q (q (q (w 0x1482504ce550c0d 0x1e5c0894a2389ca 0x2f723cbc0070ee2 0x147a3bbc7770276) (w 0x4fc1754a2596ba 0x28943aa42eb864e 0x4ac41b498d931a 0x2f6443a4a258236)) (q (w 0x29664be8a2b912a 0x7544808a1905f1 0x297e3e68c989433 0x219a533c3311c29) (w 0x30fa539c88717b2 0x273253bc2f905aa 0x1c3c18b49cd8cea 0x137437e8b6c94fb))) (q (q (w 0x2a8e2ac871a953b 0x3692073c0e7062d 0x2d8c5cf4ab58bd2 0xe8a55dc3e10a4a) (w 0x16643044acf88a6 0xacc1c84599895e 0x2b7e03f8de295a7 0x2b4a579c62718ad)) (q (w 0xb1c1334afb86f2 0x155c04d842c858f 0xf142ab850e963f 0x2cf62ab8dc09663) (w 0x1dda59fc12d0a29 0x24023bbcbdd0272 0x29de0ea8e8514ee 0x1d3a5aecc5f12f1)))) (q (q (q (w 0x49c28b46c78d8e 0x1bf412d852496c7 0x180a5b3c97f07c2 0x215a2c4c5bf0b12) (w 0x8443384b6d824e 0x2dd61e28eac96e7 0x5ca4f7c10913dd 0x36fa5bdc517164a)) (q (w 0x371c4b64b7f8aae 0xa6c68a4b8b8d46 0x371c5cf8b8d8faa 0xb41de4b8b9716) (w 0x3a725d5c413081e 0x19625e2cbab0fca 0x191a28dc6fd0a36 0x2d8a5eac46b08ce))) (q (q (w 0x1be44bf4b638aae 0x140a2edcb210bb6 0x16f44ca45038256 0x89e113825a9643) (w 0x2f5e25e84c90031 0x36da26ac1b509a9 0x13ac4cf4bdd8dee 0xde41c5499f8a2a)) (q (w 0x305e1068ebe97cb 0x1f3a60dc0e90f2d 0x147a619c2c10ef6 0x372c60e4c3f89ca) (w 0x28c03d8036983b 0xde0ed83b30212 0x14c20edc1471709 0x25025c2c5ed0a86))))) (q (q (q (q (w 0x160c2c988f71c6e 0x1a846158c4395ae 0x2502622c94f0d4e 0x323c1d383af190e) (w 0x39941868aa498a3 0x160c4388c5112ca 0x30ac1b0893111ee 0x30a45028c6915ae)) (q (w 0x1dac6d287630e0a 0x1a9c46286a10d96 0x21c64bc85ed12da 0x253c4388c4512b5) (w 0x25960ce831c90e3 0x1982552c09708a1 0x14b4374866183fa 0x17b435286a307b6))) (q (q (w 0x31162c987428a5b 0x14c2628cad711ed 0x314262ec4e90a76 0x314635386a10646) (w 0x151c005852d1725 0xf6c330452d828e 0x1a9435185370dd2 0x310c3014661828e)) (q (w 0x19842de86a70d42 0x30aa330c52d12b6 0x19842a089410b26 0x21c4628852d12b6) (w 0x2242296c94f12f2 0x1a8c353875106f6 0x1a962788d3a8cc3 0x2eca296c6610a59)))) (q (q (q (w 0xdec5db46a78d9a 0x21c61bd8da88dd3 0x32e25d9ccef073d 0x290c27f4c438b9e) (w 0x132436d82789487 0xc7a36dc2570882 0x140c2874c519666 0x51c18f45038a2e)) (q (w 0x11f437e851e98bf 0x17244434c879a26 0x14ac5a084009917 0x19b4337831b0d9a) (w 0x323e1d78c5a8a57 0x14c264cc071063d 0x32ae2f5854307e2 0x14dc29a85790bf1))) (q (q (w 0x1b5c1fd866a8af3 0x52c0a4839e9967 0x32e615c8d06996f 0x333e6248c4d0f8d) (w 0xc7418d82a30f79 0x210404d88ea8547 0x1cac0388cc88f7b 0x337e2d6850e80e3)) (q (w 0xd944284ceb940e 0x33ee3878dca90a3 0x10fa1b7c33d06dd 0xadc61d4d078b0e) (w 0xb8c0a480fe9a43 0xe8c2984d2389e2 0x16f44c34d2b8742 0x34ee3b68dd09a5b)))))) (q (q (q (q (q (w 0xb6c19585c91575 0x374c49d4d4f927a 0xc126a7c93f1a9e 0xb9c1a5836113ae) (w 0x1d6448782dc9aa7 0x34a421b8bcb0416 0xb6c0a3831b157e 0x28145d142dd8656)) (q (w 0x51c55f82dd1572 0xcac45789391cde 0x1d9c6d142dd85b6 0x19f46a78b588eb3) (w 0x221c41588a705ba 0x35043ac8ba3027e 0x1d6652082db0656 0x28dc2e38d5b16b1))) (q (q (w 0xc6c0fe8211127e 0x29043ac84370286 0x24ec16d832b1b46 0x2ae23acc2dd1ba6) (w 0xc5c18d8a05029e 0x28145d24a3785b6 0x83c33284371572 0x353a332c2db0422)) (q (w 0x1d9c4dd86650d12 0xcac4578887146e 0x1d6438989b305ba 0xb745d089468ccb) (w 0x192a16ec8870cca 0x2c2c4a346658cee 0x2f3c44347598656 0xb74476835b1377)))) (q (q (q (w 0xf844c847598eb2 0x1c4c2ae89b31276 0x51c49c8887026e 0x1c6a4c8c759127e) (w 0x2e844a38a378ece 0x264444381471272 0x29062e48bc29323 0x75455d82d105e1)) (q (w 0x2f3c4a38d6b127a 0xcac44385c906b6 0xb744768759127e 0xb24458882a8eb3) (w 0x195418c8e9305c6 0x1a5c4c8832b115e 0x22d4748882a9163 0xb8c17083130efa))) (q (q (w 0x309406f4313915e 0x26412282790506 0x1df625384b5108e 0x8243be8c8b0c0d) (w 0x22c4189831b0416 0x1d6446b86971322 0x26ec4a343138656 0xcac45780410efb)) (q (w 0x10416483128083 0x264416e88ed06b6 0x1c6a020c75911ae 0x1df2189c55d0eda) (w 0x1c7c3acc35b0ece 0x1c4c02089b316b2 0xc4c49d88ed0656 0x1d64694404185ba))))) (q (q (q (q (w 0x24e416e88ed0656 0x6c442340418082 0x1d665d0888685bb 0xbe23bec29313c1) (w 0x2cc4080870b0dce 0x1d042c186b116ea 0x180a373c3c50e86 0x72c33748b19caa)) (q (w 0x22cc1fa88b5838e 0x17cc2f880c29323 0x108c6f08bb29377 0x2afe1fa8b0d0a96) (w 0x1d9c48cc6951231 0x2e961958b5496b3 0x98c12e832b0569 0xad600188ae84bb))) (q (q (w 0x9741958767087a 0x9764648ba51166 0x2d5644f832316a9 0x71c0e4837118bd) (w 0x2e945db89d0974b 0x71c0e5866d0d82 0x740084bb3917e 0x2ecc008c1cb038e)) (q (w 0x2e8443d4bb3917e 0x227c4eb8308984b 0x7241a5835b06c2 0x1c845264d29838a) (w 0x74010882d0e86 0x159428f4a4d802e 0x11740534d4f89ca 0x3284340889a814f)))) (q (q (q (w 0x359e46288a50fea 0x35ce0018d290719 0xe4a6bfc37310f5 0x29c6b98d7f1ace) (w 0xf6c24c8a4d1a9e 0x22fc0e581c70ce6 0x309423c80031a52 0x5c0108bb3104e)) (q (w 0x10043394a4d803a 0x72c0e388b3149a 0x1692526c01d117e 0x2e945264d6788c6) (w 0x17864de85e0949b 0xd6c44f81250611 0x2b241c6885b0696 0x216e52681c50392))) (q (q (w 0x16f43aa837b1105 0x36b400e80170042 0x1d542e7887a937b 0x198c46689bd116e) (w 0x7442d86c11766 0x22fc42d86cb174a 0x1b2c61288cc8cc7 0x22fc42d86631166)) (q (w 0x1d04231863e8cc7 0x26a467e837506f2 0x207c4e88bb70e46 0xc4158d290cf2) (w 0x5c010867f1322 0x231445281c5003a 0x18fe3608663117e 0x216e28b85830e8d)))))))) (q (q (q (q (q (q (w 0x198c31f867f0cd9 0x18fe0e581c7117e 0x754331c6991135 0xbe437d86e7103e) (w 0x404096886305e6 0x1b9e00e80170042 0x206c0ea8a57113d 0xe9c313863d0d32)) (q (w 0x160c5ba8517103e 0x7400b80210e86 0xc8c70c487b8aae 0x26460e281c9117f) (w 0x36f440f8e850cc5 0x21ec37d899110c6 0x20ac69485570dce 0x8431f81c50006))) (q (q (w 0x218a331c01d002e 0x1d0c37d89911d0a 0x145c04e85831036 0x34a42ab85190db2) (w 0x71451d881f09ee 0x7431f86510396 0x1f72373c0170042 0x1f760ea889b064e)) (q (w 0x18f43ee88bf113d 0x207c31386e7074e 0x72c0e281c91476 0x7400b80210c7e) (w 0xad615a86630812 0x218c40f87dd05f1 0x20ac69484371476 0x198c15a81010006)))) (q (q (q (w 0x5c01081cb038a 0x192215ac409003a 0x178a331c1cb038a 0x1b0c65a8b430e9a) (w 0x207c6e386b50d8a 0x353c23186b10cc6 0x229439189a90e82 0xc69483e1118a)) (q (w 0x1b9e00b8021003a 0x1d410d823f1135 0xac437784a70826 0x1ac41c981c7038a) (w 0x1b040018d2907c2 0x96a10dcdc7173e 0x1fd44f087bf03a2 0x1c945b7851f0912))) (q (q (w 0x1d044a1863b0df2 0x2e7c1d5829b0436 0x231445286271b8e 0x7460018d2907c2) (w 0x344c6db8b8d0cb9 0x103c37b8725014e 0x1ac41d387410e8e 0x74445d86630c96)) (q (w 0x22940e581c50dce 0xc69483e1118a 0xa6c24488a083a3 0x29c6db865d0a3e) (w 0x1bdc37c87230e4a 0x231445287410e8e 0xdfc40d421b87c2 0xe9c20881d10d1a))))) (q (q (q (q (w 0x34a410d86b10c9a 0xc45d81cb038a 0xad4413863f07c2 0x96e010801d002e) (w 0x1fc6a785ff1001 0x1bf440d87430a3e 0x96c32e868d0dee 0x103c208845b190e)) (q (w 0x86c358864d074e 0x22940e581c51176 0xc69483e1118a 0x18fc15a882703a2) (w 0x86e00e80170042 0x2e2c5a18f010bc5 0x1d046a786b50fea 0x194446288a50e86))) (q (q (w 0xeac6e380031a52 0x96e1f08c870c4e 0x194439187251715 0xf844528c8704b6) (w 0x386212dc6270756 0xcb60e281c9065a 0x1ee429184e70ee9 0x218c4ee8e051cee)) (q (w 0x103c0168053065a 0xa6c10a825b0826 0x189c6e38b9f0d3a 0x34a40e8821b0c5e) (w 0x209c1f080031056 0x8446288a5056a 0x1944389801d002e 0x14d2016c25d0c7e)))) (q (q (q (w 0x51c029c89d1a9a 0x216a0e8c54109d2 0x343a10dc3a70c6e 0x1a2c51d425b9a26) (w 0xb45aa883284bb 0xad600e8021002e 0x7240e38e2d18bd 0x7401080171066)) (q (w 0xdfe24189e0865b 0xad2036c10700d9 0x13fa016c02d065a 0x71412e42b589c6) (w 0x1244201425d8396 0x148e55884fe865b 0x178e44f8ce70611 0x72e0e581c51635))) (q (q (w 0xfae32d83eb0cb1 0x2daa31fc5af0a2d 0xd842f146638bda 0x740e4834b06b6) (w 0x169c30e401d838a 0x169c22941c98bce 0x173c74544538b5a 0x14e46958a1b0a8e)) (q (w 0x110c22483a1089e 0x220a2f1c5190746 0x339c28a46e79a96 0x20aa28ac5830b36) (w 0x3bcc28f474d8006 0x154c31f477589ca 0x1efe2f38dd68c7f 0x20ca3eec12b0a25)))))) (q (q (q (q (q (w 0x20ca42dc1190252 0x339243dc13f0286 0x113439d48a18b42 0x1134685473b8c4e) (w 0x36d428948a58c4e 0x231618588bb9b96 0x308a4a1ca3f1d09 0x12924c8c4c3099e)) (q (w 0x1a5446244a58bee 0xcbc10c870f0e3a 0x1a5405f45f78ab2 0x255445c871d12e6) (w 0x144c5bb813709ba 0x356448d804b02e6 0x17dc17d8559065e 0x1564344871c817f))) (q (q (w 0x1e9c632832f017e 0x278205fc8fd128e 0x2fc4be42fb914a 0x12bc2cb8608817f) (w 0x17de1fd86a6865f 0x23162c1835b049d 0x36a48dc04b13cd 0x191a24bc0e5092e)) (q (w 0x231448d49bd8d72 0x2bf24e8c559039a 0x27440fc89dd8d12 0x1a2438f49d185ce) (w 0x27464e8897c8e3f 0x2fc4e88c6512f9 0x160c12740bf928e 0x27462a981cd1236)))) (q (q (q (w 0xd6c1278ad105f1 0x281c66f8c2293cf 0x286e27485eb0bce 0x1e9c09389c310ed) (w 0x270e0e689470202 0x251c2a08a1b1139 0x25be4b786029437 0x150451dc5110b06)) (q (w 0x25844a389c309d2 0x126450349c39436 0x13a442185350ae2 0x28fe4668cb69437) (w 0x29362d985ab0031 0x246c2d685a70031 0x73446288fc95a3 0x2c6c2a0891a9637))) (q (q (w 0x2c6e70d804b16ee 0x271c5aaccbb12e5 0x15045bb8cc3074e 0x7340fc82e70f4e) (w 0x270c58d896b09d2 0x231463641f9928e 0x12c0238b7711fa 0x7e64a381cd03f2)) (q (w 0x25ac2b88c3d16a9 0x25ac0e68b54918b 0x10ac1148670938f 0x30f43438493093e) (w 0x231464a8cc5138e 0x233460e83bf0a22 0x12c1d384e9039a 0x20b41718ed0893f))))) (q (w 0x14e412b825907fe 0x8341dd85f903f6 0x11042228a3f16aa 0x127c29e853b07aa) (w 0xe9c4b584e9039a 0x49f8096 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,15089819494550180372486),(3,67),(5,140202833797318),(6,16711983305),(7,98967322140813),(8,1044962121505898659),(12,119860593524869),(14,14295523389),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(22,163),(26,3136216737647807332357),(27,3726571094801131905029),(28,515044718053547161499015979150),(29,70124486754712069675851909),(32,16711843924),(34,108313439338637),(41,569517707998593450306912305286),(43,69822882502617717120614532),(53,1035941177416278159),(54,14647097636781151133702),(56,140203236565127),(57,88255274419400942389723140),(64,52232104517700),(65,123708548612265),(68,6510190609),(73,65289853509024612403519621),(82,454905898461274129),(83,51132458672198),(84,123708548628649),(89,544759511306622050728527675525),(92,1040435979876712617),(95,1144005023518097492),(97,981897982156111924),(100,455607274193202270102955999253),(103,8080475631340185878675),(106,1044961022799356068),(115,57430765635211376213024841),(117,74961887070548030472773705),(119,490925348289396781),(126,117661972979867),(133,463926292661289037),(152,8117540287063193264261),(188,2150128559605231334346751075393563),(189,136904768757944),(192,262470492369517729969126883367),(194,119859250946199),(196,1148545463832297670),(197,981897982156013608),(198,125909249401001),(199,103366241099924),(201,127008761307337),(205,1035950524204638342),(206,1035941177416278183),(211,110621398517228526578942012),(213,50582702825532),(221,69822255232231323395088406),(222,8523710524),(223,1148544913942175945),(224,98964570038324),(225,950360688592978068),(228,77379554476576516559511712),(229,127558718431395),(232,1035946126091026566),(237,127008023134409),(238,10773132750418941878276),(239,10773348923201055662084),(240,101167217795220),(247,828761848849604741),(250,810742502202318980),(251,1026915284316102788),(252,9371914355734387605588),(253,1026919682631049348),(255,12913288357932668919838),(257,9371648620262064889941),(258,68010047270111171421732997),(259,69827176136751),(265,1035923583082487942),(268,959370087072440498),(269,65289853238753650522161189),(275,2089330846582458981830818015526916),(277,77078245444430635421286422),(280,564567156804165031984178462852),(282,9445746397716005118112),(291,9408956496205688504440),(293,139654620708951),(294,29139809837073),(295,50581561843748),(297,1116978478018658389),(298,38085074311363110877102110),(301,463924642991120452),(302,125908377215139),(303,12685050031),(304,67627347927078),(306,2251609936497483573855380341899308),(307,102266259734690),(312,144296839149681463164869650319338067173403),(315,59243416400319521383055493),(316,1071984268623061157),(326,71333560125763489279221905),(332,8301940144665397461127),(337,1144015472301490326),(339,12148138134),(342,77380661420840224095264902),(346,50583239294995),(349,3959857188),(355,837766849014022289),(359,463922444504735795),(363,67623992074276),(364,53332153114655),(366,954851642225360912),(372,1783483730783207455),(373,15503532179),(381,2150190464163867563800249042944044),(385,1044962122311000230),(393,2040033),(406,1035942826683719814),(407,6510190665),(409,9150598491985956544632),(410,4021845122213212553269),(411,131398552559686),(418,124258908332187),(420,75566202618122521378521275),(423,3020234781),(426,6174498845),(430,74961886858860704970645526),(433,2150098844208105591414070947512326),(436,851279847053607069),(437,262470492295739760873408970758),(439,103915392827547),(446,69825297080351),(447,2150170653798176453410861072367660),(451,125906699329705),(458,80273342496835),(459,1117003218305491064),(460,6308945987),(461,1819524075560075305),(462,135120634614169604),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(469,55531914502217),(474,77078171598925696362324088),(475,1116958684795822165),(476,11953868503918762827780),(477,127005741097110),(478,11953940565911115702276),(489,954875284611965060),(490,1026932878649892996),(491,1026937276696404100),(492,1026937276964839556),(497,5704687645),(500,262474421489161483201370275844),(501,98531513046213137300832328),(502,9445746396616224669841),(503,12027736550504854511622),(510,1148545463630962895),(512,963883583378350214),(513,1035941177416278150),(514,1035945575462789254),(515,1035945575865442438),(523,454917443333464069),(525,69823804988457783964074153),(526,1648386740299874343),(527,3557138452),(531,119860593524766),(536,981901280825409620),(538,88517128732700),(539,99515802632276),(540,1819512527668027438),(541,454916894517534793),(542,140754200207544),(543,15053020595190753755202),(545,923326993851793540),(547,68912572197726342016024649),(548,932334193106534532),(550,56631426015279),(551,986377388634980484),(552,7969952807728293412997),(553,1013431426489106595),(560,1153045214564786336),(562,122407650373614628820762655),(579,1148544912062988454),(581,92369446215720),(582,38387453479846891496267846),(583,990910679573217349),(587,7637744768020833730696),(591,5152296604973060425651720635449470),(594,628945479308345479789888979086),(601,463924642588205063),(618,68010268698602296885616785),(621,1652879341253935148),(634,981902380739747986),(641,574473397349129672136303476904),(643,66498963746517840032841861),(650,64383048409795003325096029),(653,495452590235639891),(654,88512699531280),(657,50583239622676),(659,7969952807728964673686),(661,574474002033404904787401916582),(662,876630),(691,391858250309730311),(692,9445795938959898312873),(693,52232909922324),(694,1008905278953545780),(700,76775054659769705311027350),(703,1040455223679312073),(704,9224371956933029240979),(708,53332421566493),(709,262471398990104467996261335084),(710,6789217066326187851933),(716,53331481927709),(719,70126147164364328548991125),(722,2150173130585465956269840052797468),(730,123160135106716),(733,92367500271656),(744,8523595823),(749,572013783363952671),(752,2150173131189928875084353894891550),(753,549710363182915807476980899935),(754,2555846082063747991168796903096350),(763,1044962122512654543),(765,65289853472986468395065491),(776,454910297112125460),(779,2150143409444798691865274177699844),(788,136901949825159),(790,15436906723),(792,69825498636350),(794,981897982155915292),(799,1013427027301343380),(800,1071984270167023791),(809,1013431426018943123),(810,12752068743),(811,1008892638194090080),(816,1040491),(817,1148541614467752086),(818,9187519006130528878756),(828,1040457422299799716),(829,130857387729065),(833,1121523315104096440),(839,139650057035828),(840,140754200338601),(847,4026900521),(850,569520428118590073068315631753),(851,1044962122512588998),(852,123705862881296),(853,69825297244231),(854,69824827506767),(855,125907840344228),(859,1639370194458083372),(863,130307430383788),(867,110621398517228527652814911),(868,1648386740299874350),(871,9408956494009484279928),(876,574473699433001609407595872390),(877,76775349870719781553152165),(883,5387052824447534465111),(884,8523726879),(886,490936345016475718),(897,101167016362044),(907,136904768757975),(908,6789217026189516513353),(909,17181909208),(911,1153058409174204600),(917,140203236565190),(918,123155436830816),(920,9408969982265559056532),(922,139654822838458),(923,109959686316104),(925,56631627317295),(930,1639370194458026028),(933,108308405592124),(934,954843394345042007),(940,116556756082772),(952,1751936540138848260),(953,53332622876701),(954,59379735519302),(955,119989355976491107170377732),(956,454914145604149268),(957,1751958533056086060),(958,2150158270771006118244577152737324),(959,123153825923159),(960,1842008532686258180),(961,7748447747163028619411),(962,114903864606728),(963,139653009899607),(964,7342632901535245418628),(965,3800470672084522532871),(966,65289669037080275546398856),(967,1017933926738911410),(968,32947139744644019507281964),(969,74961813274564536514027593),(970,5192928278081047176273927941259398),(971,3099179116718851145732),(972,3252501),(973,9445746396616225038496),(974,3318037),(975,3350805),(976,9445795942808457650352),(977,109961297297480),(979,1143996227424780340),(980,1044936280432255139),(981,3318043),(983,3219749),(984,3252517),(985,74961886858864553395634249),(987,3350821),(989,3252519),(990,810723254305456144),(991,8302021240249378291847),(992,3350823),(993,1769972931565568044),(994,17114800297),(995,1783483730447679532),(996,9371648620261259255829),(997,1819512527466643500),(998,1842030525603495980),(1000,17614096554156082120596519043035627536),(1001,14352044320389790793794),(1002,14499618272979467206722),(1003,14794766178158820032578),(1004,136904834859108),(1005,8560320698774204096645),(1006,972894631594852485),(1007,6107603004),(1008,981897982156275784),(1009,5704810525),(1010,3252549),(1011,3318085),(1014,3252551),(1015,1076487319165960318),(1016,680100174420918345),(1017,139654620708924),(1018,14942340130748496445506),(1019,495223167547742228941564715049),(1020,14610298737421724516418),(1021,628943061603883818725048492073),(1022,314473646016437503046470615084),(1023,8560329705972452130978),(1024,262472305868950137102397882384),(1026,3318097),(1027,2028404386586195586886435954900998),(1028,129757876101284),(1029,1841988741812600838),(1030,9408852910117267865652),(1031,53332622827537),(1032,314468809833471633322033012780),(1034,2150158270771006118239079124811820),(1035,140204444549304),(1036,80273342496875),(1037,756685010740740136),(1039,1026900988382969956),(1040,9445854485756329459869),(1043,900800198816596040),(1045,954843394345042004),(1046,1143994578694602878),(1049,963850593599782998),(1050,1035908187637710950),(1051,1008886589873487968),(1054,140754200207541),(1057,69823657410009289765077124),(1064,29140413947945),(1068,69826371133527),(1069,963869836059918422),(1072,8301958157414907936913),(1073,810728206269186100),(1080,8523259935),(1081,8188108845),(1084,8117414157133615865989),(1085,117657878691926),(1089,80273342496798),(1097,17614238560735380151424580822902341649),(1100,1148538315932745878),(1102,14899929301),(1104,6789217026188711108637),(1105,54429382639636),(1106,6913040431),(1107,15369412741),(1108,140202833797265),(1109,968391030222250120),(1110,92919471177863),(1112,139652338819164),(1114,127558852591779),(1116,136904701550776),(1117,70427898945374174726889620),(1118,140204444541154),(1119,117110136520868),(1120,104466155503782),(1121,1918587496001439842308),(1123,17614238560735380151424580822768017425),(1125,136904567357609),(1129,69218973125751839574630450),(1137,53332018634781),(1140,454900949786730532),(1148,88859811116179601865359365),(1152,454900949786730537),(1154,127008694149255),(1156,2150098844208105591415719610859524),(1158,2150098844208105591415721020260358),(1159,16711983319),(1160,8449581680390435315848),(1161,1153061709118496958),(1162,1031448024021803144),(1163,1143983581094969431),(1164,140754200109240),(1165,990910679572848773),(1166,1117012568181407864),(1168,1116972980930379896),(1170,6788973832909150150729),(1177,584377824689800799288105926788),(1185,454914143926263849),(1192,138001461330070),(1198,454914145604149284),(1202,69520835587228885514125462),(1203,9150233644881137860649),(1207,118211794968668),(1211,88255311515560969450618884),(1213,876597),(1215,463922444504809545),(1216,463924093772251215),(1217,104465954152598),(1218,1013429776953188485),(1219,8523595838),(1220,7969714098256210960517),(1221,5704917069),(1222,69823804758733514997424190),(1223,108313439240333),(1224,9371959419221404950654),(1225,9408812373322977894598),(1226,463922444504735766),(1227,6510329933),(1228,7564052382712138514580),(1229,1071984270166614182),(1230,1153061708313116883),(1231,544757999817306139115287363724),(1232,51682885394454),(1233,1130524467246309524),(1234,7379508363184359145493),(1235,9187550532977523703905),(1236,8523579452),(1237,1013428127551529110),(1238,7969952822025367494789),(1239,60480052568134),(1240,136903760969800),(1241,119305065365576),(1242,119305065463880),(1243,977380080823631924),(1244,990910679573217461),(1245,9408843898519966613556),(1246,1044961022799618244),(1247,977373484559269928),(1248,119303454752840),(1249,9371977431967694045268),(1250,8707894651363880632489),(1252,1153045214430568608),(1253,7933005284632488460420),(1254,8707903660211597377704),(1255,1148512474322190486),(1256,8301994190608563404853),(1257,1031448024156020871),(1258,124809201172684),(1259,81919253839900),(1260,8117540287063462060180),(1261,92367500075048),(1262,16711983317),(1263,756686656652083240),(1264,262470492037476332793191841836),(1265,968375086901174407),(1266,846777897163399315),(1267,972894631593680932),(1268,14905446626656480796713),(1269,101165136601139),(1270,828744798835220500),(1271,454903698095841285),(1272,1564720),(1273,860289795288826018),(1274,51131451678741),(1275,12415565864),(1276,574473094970082794893888102536),(1277,105015844151461),(1278,119305065381960),(1279,7969952819276588228755),(1280,32989308690452),(1281,1071984270166769833),(1282,140200551743650),(1283,1031444175731146949),(1284,139652338819152),(1285,572024229798355023),(1286,8302007697010540576904),(1287,69825498669118),(1288,116010826121366),(1289,382843355748802580),(1290,9445804950007913750725),(1291,77379554463061318557016224),(1292,66498890031566697129222185),(1293,38386103597323469354081110995491799172),(1294,12349366422),(1295,139648111247486),(1296,29140413816852),(1297,51683154124822),(1298,1008923424519667808),(1299,1017935026519163058),(1300,7969952819276588228756),(1301,1116978478018658357),(1302,1450044),(1303,968391031363379333),(1304,8523579445),(1305,7969822190145429897349),(1306,954842291477291049),(1307,17114800344),(1308,8560262140434176311432),(1309,7969961830874493386849),(1310,8560262144832491298952),(1312,53332152672285),(1313,414377898989232148),(1314,572010484829143110),(1315,69825498677335),(1316,13540387581146570522690),(1317,274854729019115366590001463342),(1318,995412629462950021),(1319,972894631594852445),(1320,393245),(1321,140204444549336),(1322,8523218975),(1323,1026937825176912004),(1324,1144050655263916085),(1325,959382182504931349),(1326,15905800245),(1327,33551602663459632861003820),(1328,67627213692964),(1329,101167217803412),(1330,9445746396616225054880),(1331,136904701575337),(1332,13825794191),(1333,463926291520200745),(1334,81919790981188),(1335,55531042119757),(1336,15905800284),(1337,954848891433025589),(1338,124259512541371),(1339,250089278182088114108220383238),(1340,8523710556),(1341,436895898602479645),(1342,116011228922022),(1343,1153045214430568605),(1344,6510329941),(1345,14966071381),(1346,1153052362061512877),(1347,9445804950009255952588),(1348,1148555905367113890),(1349,434224),(1350,454914145604223049),(1351,14026547292),(1352,414377898519330836),(1353,810717758425366580),(1354,8412616116498780954676),(1355,67076383940677),(1356,71335183677961894102401192),(1357,69823804956923239918264470),(1358,8117526740523471757348),(1359,103366442524836),(1360,6641476438213530296372),(1361,17181909205),(1362,7969952817076424065157),(1363,136901345706132),(1364,53332488560657),(1365,67623992074260),(1366,6107603012),(1367,59380406452284),(1368,6174695484),(1369,50583239688252),(1370,9445881521098727366875),(1371,136901815607429),(1372,828761849185280148),(1373,55617155207089475902169161),(1374,1013430327178879174),(1375,574474001627545014367587459234),(1376,108307600261140),(1377,436895898602676292),(1378,83019436843078),(1379,810701265616691252),(1380,507933),(1381,50583239368724),(1382,117656267702335),(1383,65894242622850078675615876),(1384,8302007727800624390277),(1385,4161134633),(1386,8560320698775009263749),(1387,8188166197),(1388,62870636653085369849487502),(1389,50581561843732),(1390,98410317651988),(1391,40134926172177),(1392,7674624745369370738828),(1393,137454121820307),(1394,140754200363189),(1395,936835043887792261),(1396,9445746396616023679136),(1397,69821740081169),(1398,16711999689),(1399,46732801359901),(1400,3557179428),(1401,56631627620431),(1402,69825498619957),(1403,7047484998006233858196),(1404,136904768659625),(1405,8523210793),(1406,16712007893),(1407,8523595807),(1408,8523620383),(1409,436896998114246687),(1410,9371382886442767892550),(1411,103915929829531),(1412,69822476674246443893792855),(1413,140204444541112),(1414,127008023060627),(1415,4026867729),(1416,67626274054214),(1417,16712007896),(1418,16712007895),(1419,972895731307806868),(1420,1842030525804879918),(1422,884795),(1423,8560248631284561641617),(1424,1004359347591520278),(1425,69824693108765),(1426,108312768209028),(1427,47834460299284),(1428,47834460495901),(1429,1121523864994226360),(1430,495452589698629654),(1431,136904298913976),(1432,1031445275242807497),(1433,17047216301),(1434,66497856833787026402869393),(1435,105016045437084),(1436,118761685827731),(1437,1117010915222388856),(1438,1031441426750709908),(1439,990909030104334517),(1440,109413756452999),(1441,314470321470415540720478142508),(1442,56630419439654),(1443,55531444805705),(1444,1121523315238314168),(1445,69521204589670401026965672),(1446,972878685790273671),(1447,7969822201691711471749),(1448,572013783632502857),(1449,9445746397715736682656),(1450,9371981886634758537252),(1451,9445746394417134690464),(1452,140204444295352),(1453,7969898764533436227717),(1454,17046528094),(1455,12818833502),(1456,8264956579026261819488),(1457,990909029500354717),(1458,972878685320429701),(1459,10847149437785721085992),(1460,1040435979876712623),(1462,117107987824668),(1463,463918595878494230),(1464,972894631594852533),(1465,1071984270166769799),(1466,1031445275242733716),(1467,118211795779765),(1468,9408852906269715513494),(1469,544758907138968237733129027716),(1470,1040432680938946695),(1471,7859218300091782840468),(1472,495452589698654246),(1473,139650796069038),(1474,9408852905719624179910),(1475,103915594285212),(1476,59379332644893),(1477,38217860717472568246997265673957744706),(1479,60480052568102),(1480,9187505472788638302376),(1481,9408852906269715611798),(1482,1017928977191755954),(1483,8523522077),(1484,9408668239440653861014),(1485,8301827554674377588872),(1486,56631627399206),(1487,463926292795432998),(1488,8523538463),(1489,1144015472569794708),(1491,1153045214564909201),(1492,8523409190730717511816),(1493,97926681115946059326627910),(1494,1121518367436087446),(1495,1044961022799618249),(1496,1153061708312854707),(1498,7969952822021810364549),(1499,8523726910),(1500,136349576364152),(1501,2751701009),(1502,9445881505702812680354),(1503,109961632350269),(1504,125355601207437),(1505,6510329885),(1506,144296340892054186415794374466761719857218),(1507,9445804950009323200717),(1508,1148541615004549255),(1509,999917878961823879),(1510,9408668237791386419350),(1511,8523317279),(1512,3557163037),(1513,17614238560735380151456110419145769004),(1514,1044961022799651021),(1515,119860794826885),(1516,69822545387549),(1517,8486403092793753395252),(1518,554003234219024457),(1519,9371972920119111884869),(1520,70125667436400930337128580),(1521,1031445275377049801),(1522,69823015288879),(1523,12080873533),(1524,63777626147688221615734916),(1525,1148541614803321039),(1526,7859263343234412232836),(1527,1148544910921900168),(1528,1148544910586355878),(1529,92369111253032),(1530,98966181019700),(1531,1044962122311188615),(1532,13429680096205456506924),(1533,14831853662),(1534,544757998046121431976292982854),(1535,125908377215123),(1536,56826302738913760392159300),(1537,2150190453584585897409895756611588),(1538,91812442480676),(1539,7674638256168252833801),(1540,64079746868077093224218708),(1541,53332488708127),(1542,125909182521477),(1543,53332018757692),(1544,53332421550148),(1545,69825498669141),(1546,53332421550111),(1547,127006345175209),(1548,1116962534630105180),(1549,3099179117818564100100),(1551,9408812373322977894601),(1552,8117540287063797440645),(1553,1144034165945630846),(1555,6510256208),(1556,876604),(1557,876636),(1558,990910129817329812),(1559,6174507067),(1560,69827176046639),(1561,32038674262801896899411984),(1562,69825296998447),(1563,103366241058964),(1564,20251647521559262446026768),(1565,262470492148165809933201719312),(1567,51683154124870),(1568,52230829105175),(1569,69826371133471),(1570,67076719550524),(1571,22542538678277),(1572,753709),(1573,6778691661),(1574,753723),(1575,56631425687559),(1576,1144012173498171542),(1577,59380540940324),(1578,463924644064911433),(1579,56631426293839),(1580,9445881511203122577584),(1581,59380540940356),(1582,1013431976379195590),(1584,8523595835),(1585,26391030702085),(1587,8560257638483816398993),(1588,1148544913740849353),(1589,56631627014151),(1591,123314344747336099095494722),(1592,1564861),(1593,69827176439887),(1594,67076987691053),(1595,1040443),(1596,4021845122763840700453),(1597,108312969494662),(1598,454914694219014180),(1599,483359),(1600,12148064406),(1601,1148555359436914878),(1602,1148545463832068262),(1603,463918595811434566),(1604,1148548761762906235),(1605,954816453692547156),(1606,959366236768223379),(1607,486445391383535689),(1608,101167217819798),(1609,67707889651730002742575252),(1610,65894390187793823386845316),(1611,269902968788186869195566759980),(1612,896320791397974151),(1613,1153049061915754605),(1614,29140078370836),(1615,1148545463832297638),(1616,1819512527466668073),(1617,8523218991),(1618,127558852821167),(1619,981902380337037398),(1620,53332622827593),(1621,1013428127752904905),(1622,1148544913472413897),(1623,1148548762098712766),(1624,972895731106521223),(1625,9408884439714182652111),(1626,2576128491365168170659189658861612),(1627,968382232652865668),(1628,368681),(1629,56631627382820),(1630,490917101146767368),(1631,1117012568382709880),(1632,963840145755914325),(1633,68916741670855888258367620),(1635,75264155635147806638129303),(1636,140203236565158),(1637,963840145755963478),(1638,7969952822025031262302),(1639,217710416592942),(1640,564566552341255224669725327508),(1641,122408425186410819356295234),(1642,119688342092277903713206338),(1643,900789750972801096),(1644,53332018831433),(1645,1121517267924459668),(1646,9408965499558397796542),(1648,1130504673687797908),(1649,1153061708312854651),(1650,6789217026189180969033),(1651,959366236432547868),(1652,7859209291242790887558),(1653,567044548113810799563835556045),(1654,8523395679932774949014),(1655,8560262142083443769477),(1656,7969952822025031950483),(1657,136903694819512),(1658,139654822863034),(1659,999917878962102407),(1660,6789194545579406041221),(1661,972894631259168916),(1662,8523726942),(1663,1148538315999994054),(1664,66498484090639526938181777),(1665,64382089111547529435299997),(1666,3154370577),(1667,123314344747336098625716290),(1668,756658070088278056),(1670,454914145738465353),(1672,32946918275626545650696196),(1673,56631426162767),(1674,1765480330611507246),(1675,972885833756622981),(1676,67076383744045),(1677,7674638256168252850309),(1678,368657),(1679,53331683303455),(1680,2150158271677774314972788484874287),(1681,118207835963539),(1682,1148544913740734662),(1683,1076486768202145926),(1685,67103352950414751847989380),(1686,14966317118),(1687,53332622778385),(1688,4219246330294658346999938901147780),(1689,140204444491960),(1690,7969898764534845538437),(1691,454910296508121096),(1692,4665489063924366846435385509331092),(1693,136904701649112),(1694,9445777926760882086064),(1695,32946955245681382145564691),(1696,972878686528372871),(1697,122060287959250),(1698,7969822201690503389317),(1699,972895730301075622),(1700,7785431311700773118084),(1701,53332488675359),(1703,51133398310982),(1704,972878685320413319),(1705,828761849184550973),(1706,9408852909568585629841),(1707,4161183792),(1708,68915560935102388437680260),(1709,463922444504735782),(1710,262463237744567271133242507268),(1711,1044961022799421613),(1712,140754200355000),(1713,756691059061342248),(1714,53332153073695),(1715,2211045119104011747347490360803356),(1716,685850821877394178768682688578),(1717,140204444524728),(1718,6789122481387224572037),(1719,1121526065091354820),(1720,972895731307823254),(1722,8486358059002610696360),(1723,1153058409308528824),(1724,1126026365982359730),(1725,1121523864994128056),(1726,454917444139032612),(1728,9445795942809799827632),(1729,972895731307823239),(1730,6510305367),(1732,1126026915805282482),(1735,990910679573217413),(1736,4161085457),(1738,6510256195),(1739,7969952809929598738592),(1740,5030592243528567713122289257185425),(1741,2150190453584401461496005454520324),(1742,9187491980684071469264),(1743,1013430876733325493),(1744,9445746397716005183689),(1746,1153061709118496990),(1747,69825498636355),(1748,507957),(1749,75321446023236),(1750,123709958054086),(1751,50581092057133),(1752,9445881514501254799550),(1753,1153061707440578750),(1755,495452590436966473),(1757,8560302678878136598664),(1760,8449581680390569533588),(1761,55529901039657),(1762,972895731106570390),(1763,495452590638293065),(1765,972894631594926228),(1766,9408879927867479834831),(1767,131398552535110),(1770,8302007727800557535380),(1771,999917878962176135),(1772,14610298739071461736514),(1773,999917878962151559),(1774,1121518367436087431),(1775,574473397570472581674774593668),(1777,22542404427784),(1778,9445746397716005167305),(1779,1819512527600959529),(1780,81917643235378),(1781,14314894102872073764880),(1782,62870636581021727692275848),(1783,1130525566757953671),(1784,8302007727800892760212),(1786,118761685926086),(1787,1031445275242733749),(1789,118209647952019),(1790,77380661308244735987212496),(1791,990910679572709523),(1792,9445804952206936891567),(1793,1013428677844263047),(1794,1324083581899038729),(1795,7969898764533436170375),(1797,14832099388),(1798,7969930299079227113605),(1799,34088887328785),(1800,999919528296767623),(1801,64383048409796655747317887),(1803,7248511029),(1805,1144032512986611838),(1807,7563957791726800871560),(1808,2555846082366163931527589801771038),(1809,1062977070777794597),(1810,9150634525732254580777),(1811,1564732),(1812,65289927291497307614773383),(1813,97867676172351),(1814,1564725),(1817,569519521424225367597751271558),(1819,120960709206197),(1820,999919528296767638),(1821,544758000333999643855835906182),(1823,986407080079573087),(1825,67075914219597),(1826,101166211055763),(1827,972895729361166471),(1828,1144037465621381325),(1832,7969961814929628725395),(1834,139652338819167),(1835,4161183773),(1836,1008889338652557408),(1837,9408852905719624155286),(1838,9445746397714998100125),(1840,999917878961578119),(1843,2576128491667288936085707345477676),(1844,1022438075987951764),(1845,119311306784854),(1847,136903760986196),(1848,1116979029250982008),(1849,1144037465621504206),(1850,262463237744553761983627837444),(1852,129757876101316),(1854,17614096561584327188257083268694155310),(1856,423386199231815687),(1857,8781695141205238923414),(1858,454896551270432809),(1860,32038674249289998237229062),(1861,1008926177124515936),(1863,122060287959187),(1867,7933005263191206428817),(1869,9408965508355497230498),(1873,414377898989232157),(1874,46733271146525),(1879,120960574890117),(1882,534850247008262334054359171206),(1883,3557064724),(1885,454892702644117512),(1886,1071984270166999175),(1890,118209849475238),(1891,972878685320405128),(1893,8560194581487600410695),(1894,7969952807728964501637),(1896,9371783756843356307606),(1898,549493036447842323),(1905,8523726907),(1906,972895729361354888),(1907,3800484189480675614761),(1912,7248502869),(1913,7248535643),(1915,7248240693),(1916,137454121795765),(1918,14647012043646870560774),(1919,101166211055676),(1920,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752893 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c12c820d1da1 0x20b467480f303f6 0x13a4466853507fe 0x2d5424f850d0096) (w 0x7e41d3896b039a 0x25aa24fc9471386 0x386c24f450d96aa 0x40475b449f8096)) (q (w 0xbf44f1882c8d0f 0x1a1c47e81210602 0x251c0fc81cd008e 0x251c24f84e90a26) (w 0x7e62d6879a808f 0x11e4a38541008d 0xbf613a826f0725 0x12da24fc4ed19e1))) (q (q (w 0x12de304860308fa 0x3232343c3e10825 0xf9c28f436f86de 0x163c3e589e108ca) (w 0x1d0c4b9826f08c6 0x1bec38080b90e82 0x2e6491897905a2 0x86450f836f1059)) (q (w 0x23f416d81e303d2 0x225c63f80b915e2 0x61c0e683270caa 0xe4c1c6829306e2) (w 0x11c4aa894706c2 0x40417c87a68173 0x234416436f839a 0x19565ff8c0d122a)))) (q (q (q (w 0x21540db809b01c9 0x2f041c982b1057e 0x195647284d30caa 0x18242e2845b1875) (w 0xafc39287471786 0x25842cd83930e86 0x248c4bc84090caa 0x278232ac36111ca)) (q (w 0x16245e18c4d08fa 0x16262cd86090b32 0x12e423d847d0a3d 0x2f04603459988b6) (w 0x1adc1ee862f0826 0x1e6e3e6882513c2 0x7cc0f880751a61 0xeac22f896b082a))) (q (q (w 0x20142cc879b08aa 0x1bdc39288fd1942 0x93c5588c4d0e8e 0x73449189790e86) (w 0x215415c82b30562 0x1122ccc8e5057e 0x60420840458506 0x11407280750442)) (q (w 0x168c2c78517074e 0x6dc26c85990b06 0xdbc2c489610aa6 0xafc15982b910aa) (w 0x195449b83930562 0x61c1b080b911ca 0x25540e6892312f2 0x2582022c947008e))))) (q (q (q (q (w 0x2e62c185af1162 0xd2c07b816b1dfd 0x2e40d1819f0a22 0x20b427681b1024e) (w 0x8840fe803d010a 0x2644728075039a 0x27940ca80fe8303 0x65616f816b02b2)) (q (w 0x19143b780d90de9 0x144467888bb0b5e 0x6045e0800f032a 0x20b427682250562) (w 0x26404d808511ca 0x1d40938713039a 0x378c47240d9807a 0x279c47e418180ea))) (q (q (w 0x28220cac4ed0bf6 0xdbe4b08225896a 0x24dc41681950aa6 0x60404e82370116) (w 0x73401e80d910aa 0x60650f816e81b3 0x8944b085530366 0xc9c5bf4195824e)) (q (w 0xa0414181a101ee 0x13b409389b903f6 0x24dc05c8bff0aae 0x15a07bc0d9032a) (w 0x23342868a1f064e 0x49c5ba8b63074e 0x49c0d988ac80af 0x2e402b893706de)))) (q (q (q (w 0x15e0e680f7105a 0xaf415b861705f1 0x2bc41c982d305aa 0x9c0f488fd06b6) (w 0x11c0e6897900ae 0x11443b80bf128e 0x3954740825480af 0xbe463a82930f2e)) (q (w 0x1c0416982d5071a 0x258457883930df6 0x23f44b5835b13a2 0x25e401381e903da) (w 0x251c0238955039a 0xc9c0b640b9808a 0x21540d880b9143e 0x21dc06c812700ae))) (q (q (w 0x251c05f8047008a 0x49c2a9818080af 0x5b4191800e8173 0xdb207bc127143e) (w 0x68c19e828105fe 0x287c0b680f7033e 0x160c48b40f7824e 0x255405c896101ee)) (q (w 0xd7c2c388928173 0x352c6b289971a0a 0x395442a8b0f18fe 0x6cc0d88961112e) (w 0x3de4aa892312f2 0x225c6a58583133d 0x606021804b002a 0x25842a985af1235)))))) (q (q (q (q (q (w 0x239407b80b90302 0x21dc09380d900ae 0x251c0238955008a 0x2c1c0d14045817e) (w 0x115c1de4047833e 0x2e63b6871e80af 0x367205fc5e71c71 0x18ac33240d98982)) (q (w 0x6061e387dc81ef 0x14420cac12710ed 0x49c31f419f8b56 0x13b409085108343) (w 0x144401f8bec844b 0x16bc0d08d5102ee 0x1dac62c42378366 0x164c4c5860886db))) (q (q (w 0x143635e87a086df 0x3c23b85ad0ad9 0x1934323868d0dc2 0x1bf431286b90a3e) (w 0x1b046e38db711e6 0x1ae434686f4801f 0x2f6c4d788f28a3f 0x1b042b4851f0adb)) (q (w 0x147e47a84cd0de2 0x2f6c34e8a07001d 0x23d4222844111d6 0xc47687130d96) (w 0x1a54344856c801f 0x1b2c47a86f50d82 0x9c22b4c4cd0de2 0x19641a781910e76)))) (q (q (q (w 0x21fc313885f17ce 0x23cc0508101032e 0x2ba434584770a2e 0x3c2d6854f077e) (w 0xc28f88ed119e 0x23dc473856911f6 0x23d437a86c108aa 0x3e26686f10d96)) (q (w 0x286220844b0b6d 0x65e64a83f10031 0x15c424984690185 0x147e4eb851084e3) (w 0x15a627b85830b36 0x23ba2b6c3cb1ba9 0x2ca2c4c8fd1742 0x5ba059c4450b62))) (q (q (w 0x2f9c4d445998246 0x185e5cb885e8bf7 0x21021f6c1b707d9 0x1e34573463f9b22) (w 0x299a25fc097097e 0x133406146558a9a 0x52443146658982 0xffc6c146e18296)) (q (w 0x1cee2648d3c8e3f 0x3fa3b7cbe70725 0x33ac06142e585ca 0x14cc2bd87108f1b) (w 0x1c42079c0f101e6 0x144c2ba8a1b01f2 0x18ac27480f30a22 0x281c35c8e7881e7))))) (q (q (q (q (w 0x3ce00a80f281f3 0x100a2bac9bb0a65 0x21fa3cdccff1c22 0x23b23d0c5bd15fe) (w 0x154c3d3c8ef0006 0x160c54747dd8a8e 0x350a456c8f11127 0x1c420048bb8a96)) (q (w 0x182447848c58e56 0x350a466c4a709a6 0x9c430986650ae6 0x264a138c89311e2) (w 0x169c3324573933a 0x23bc00188ed115a 0x12442b9427184e2 0x13a42984495892a))) (q (q (w 0x1f945d546138a7e 0x22b65b1885e9127 0x23ba28fc5530a3d 0x295247dc0030016) (w 0x65c29b49238562 0x267e04b8d489327 0x2e724dcc4411c91 0xea456149bb83fa)) (q (w 0x17de33a85f68753 0x103a363c6c70ea5 0x172c254874f090a 0x105402a83ee890b) (w 0x12a430049c3881e 0x18724e8c5cb138f 0x14d24f1c62104e2 0x52418d49e587fe)))) (q (q (q (w 0x13a465849e785c6 0x2ed2504c8eb0a7a 0x160c2fd4a1b8256 0x287e3d0889c8bf7) (w 0x287c47e81471725 0x1dba50fc54109d2 0x15c40cb85b3057e 0x46c616889d1672)) (q (w 0x27404b8863119e 0x227c4758a090f7a 0x46c51d4a098a82 0x28ee2a084e910c6) (w 0x398442085bd1a5d 0x28265048541010a 0x13a45048a1b1475 0x287c4784a098a82))) (q (q (w 0x170c4f04a099412 0x9d462687c2943f 0x1c942c387430e7e 0x239c36488290faa) (w 0xa6c22a8c5711ee 0x15d431389af173a 0xf6c5c988f10e92 0x13a40a385410a6a)) (q (w 0x3ad45e1885e84eb 0xffc4758d2f1082 0x227c13a88f507ea 0x2e4c47885351412) (w 0x13a42a085330b7a 0x281c6664275828e 0x23c46e2827511e6 0x14cc2f885bd1726))))))) (q (q (q (q (q (q (w 0x9d60a384e90a82 0x2bfa2bac1271419 0x227443f88fd0b7a 0x1d9c551427584ea) (w 0x283673985109413 0x37745d680f10741 0x16b406146138c26 0x179c2f580c29477)) (q (w 0x229417e89e0947f 0x184c66d4a6798b6 0x184e274853f1b1e 0x347a547c1b50c35) (w 0x169c51d4ac38952 0x2b9e73585109477 0x6cc00a81230165 0x1d9438483168167))) (q (q (w 0x2c1e23d8c8695d3 0x2c6e0a1813f1055 0x27ce19d827b13e5 0xc84342803b154d) (w 0x2e2a01dc1e9041a 0x126466e43218ca2 0xdcc3bd46858802 0xfe45fb4b5586ee)) (q (w 0x289e2798a2696c7 0xb6c18283110f05 0x1904157831e96d7 0x2ebc20042af841e) (w 0x19bc24d8b758046 0x13cc278801b0c56 0xcec186830496ff 0x64c011433b85b6)))) (q (q (q (w 0x192423783d31717 0xd244c182ff0c96 0x13b438380150c56 0x3ee27980fb09e2) (w 0x3ec19d8b7f0cd9 0x2dd207ac62b01ea 0x19b418f849b0292 0xd0c399801b0cde)) (q (w 0x18ac16d80f50e22 0x19242378b8a8037 0x260c180859f0c96 0x6c5b5812101e2) (w 0xd1419f87330686 0xb6c31580f50e22 0x3d61b088668037 0x18ac1078d5f04cd))) (q (q (w 0x35207dc01b0042 0xabc18d82670602 0x6c01082db01e2 0xc2206ac62b01f6) (w 0xa260f886490512 0x2584157c77f1291 0xa24181826685ff 0x8400d80fb01aa)) (q (w 0x2e5200dc2db0c56 0x112c184826709ea 0x1924200859f0d76 0x35600981f30fb6) (w 0x3ee4aa86e91111 0x221a180c003128d 0xc04181cba10006 0x216441b40fb81f6))))) (q (q (q (q (w 0xd161b789e08677 0x71c10880d50741 0x18ac336866b0c82 0x1b2c06ac01b05b6) (w 0x167c5b1839e8693 0x7c4144864b0092 0x12600d82db0c56 0xd2406a86c101f5)) (q (w 0x4612e801081ab 0x13ac50389bd003d 0x1bc18f83430e22 0x99c16d86690802) (w 0x443158ca51abe 0x2a6a07dc6cd01aa 0x18ac0f983a30646 0x2b541cf42898422))) (q (q (w 0xc4470943438c96 0x13dc0228c7b0512 0xd0c0f983a30d96 0x6c07d866f0422) (w 0x443158d5f05b6 0x7cc1a140fb81aa 0x19b433582110742 0x354008801b0c56)) (q (w 0x108c2a7833a8513 0xe8441986470dbe 0x1f6c1e28679008a 0x1b0407d86cb16c6) (w 0x35427b80110512 0x2dda008c01b0c56 0x4400d834318f6 0x33d471b40d58c56)))) (q (q (q (w 0x3540e382631992 0xb6c00884e90e22 0xffc5fb40d58c56 0xf3c366801881f7) (w 0x16f42f14263873e 0x1fbc390874f0513 0x7cc22183a30e22 0x99c3c782630c96)) (q (w 0x22d410786c10092 0x6c16d866f0cd6 0x18ac00880fb01aa 0x643c787fe84c7) (w 0xe840f9864b079e 0x35400d82db0092 0x98c1fd862b01f6 0x72c6ef401b8022))) (q (q (w 0xfd400d8017038a 0x4407d80d504c6 0x2392008c6750c56 0x2df200bc87d1742) (w 0x2f345d1401b8286 0x6e2024c2db1572 0x159452540d581be 0x1d4c3a882950912)) (q (w 0x2b5c2318c290716 0x7161ad89a90e46 0x72e08d812b0891 0x98e2d385ad0315) (w 0x2a92188c2e113f5 0x116c4f0433b8aae 0xe4c1c687470526 0x29221a1cc49189a)))))) (q (q (q (q (q (w 0x26a43a081a708c6 0x1c8c3a185650e46 0x69e5db89870912 0xd265ce841d135d) (w 0x17b4200c1b51aa9 0x181c2c38bd2883b 0x1d92221c9970c06 0x126e39086f71b9e)) (q (w 0xd7c1c5826f0e81 0x29e422d86ec89e7 0x51c43d44f5814e 0x178e0d888788b3f) (w 0x1efa334c6750d4d 0x1a2c39d466f89de 0x12562f984948cf3 0x15ca2bac5530ae9))) (q (q (w 0x1a8c52f45738be6 0x71e0e38abe8d4f 0x1dda024c1e10091 0x94469041e18732) (w 0xe666e28d3884a3 0x333a128c2511cf9 0x30ac1a146df9856 0x37415280ca8687)) (q (w 0x134c1b642a581ca 0x93c3588e228dd3 0xd6c1d384fb1c2e 0x1cce4c780468ddb) (w 0x1cee3b5872f1569 0x2ef2067c2e3019d 0x28144604777940a 0x1f6e0168a048f7f)))) (q (q (q (w 0x19b23f7ca15150d 0xa863828a890542 0x37d23ffc257170d 0x256243cc3a10746) (w 0x1d0a43dc95714d6 0x11da45ac7250aca 0x230605b84778d7a 0x11c0d182810099)) (q (w 0x375a4c7c46908ce 0x16b43f049bd8bda 0x47c6ff47e18b4e 0x1c5e3448716823f) (w 0x3621e7c3cf1cf1 0x120c35549fb8bd6 0x11fc23e8cfc8d57 0xb840c6826688ff))) (q (q (w 0xa7c32f418d8e1a 0x15c208429f852e 0x125431040578826 0x18742348620892b) (w 0x11ce23980e4942b 0x34ca524cc05062d 0x25c2cc4a5f8656 0x285e50b8dba8b33)) (q (w 0x2a72543c5af0261 0x152c6764a9b8b06 0x83420d852a953b 0x14ae33f84068837) (w 0x286e50d870f169d 0x2a9627585a71b3d 0xb6c09481190f11 0x2afe2e687f4956b))))) (q (q (q (q (w 0xdaa56ac5bd1a85 0x141427f84e109c6 0x5142a58e0689ff 0x5042788b9296c7) (w 0x229426d4b6b8a8e 0x46c28844db8692 0x25c046886309da 0x2dd647689b711d6)) (q (w 0x1dbc2d78d4b11e1 0x9d4477887f057e 0x27447688cf0f7a 0x1dbe5ba858311d6) (w 0xa2e14584750d7d 0x275a23ac5c70ba1 0x17463008bfd0b36 0x20bc36485db0279))) (q (q (w 0x12bc3eb87f50f4a 0x36dc14d85d1160e 0x1bf427284e7189e 0x23dc4bf85251ab6) (w 0x4f61f088ed11ce 0x1dac0fc880d13c5 0x1a7416489ce8ba3 0x1ac436086f10dd6)) (q (w 0x1bf43a0878d0cb2 0x25fc09b86f909ba 0x227c32883e1132a 0x102400188ed0ed6) (w 0x28b437845db8626 0x1d045028ce28d3b 0x1b2c34e86b10d7a 0x1dac44f85db11ea)))) (q (q (q (w 0x30c306860f0b7a 0x2f9c47785ef0bd2 0x176e47885ed0366 0x20c306cb0f119d) (w 0x176c47688eb077e 0x23bc061800317ce 0x6cc2f685e90bde 0x20e47881b71082)) (q (w 0x176e476876f1229 0x22ec3838e270ec1 0x17b44f181b317ce 0x1d12307c76b0fba) (w 0x1d1c3b88269103a 0x4140198777009e 0x2ac42018a8d1566 0x11045f388fb0a46))) (q (q (w 0x217c3b588e7113e 0x30a082c58311d6 0x2af2291c66f1bb6 0x2faa34ec0c30806) (w 0x148c34e844b0b72 0x1dac4f181b304ea 0x1a763b58de48a47 0x145a375c27511d9)) (q (w 0xb2c16343cd879a 0x1d1e2e689e0858f 0x1dc61fb809b1d69 0x165c3fa478d8a6e) (w 0x1fd478089868f4b 0x1f5e2c98a928f7b 0x23ba406c68914a5 0x16fc61f41c18382)))))))) (q (q (q (q (q (q (q (w 0x24562e28ca891f7 0x209421f86b71de1 0x28b617e81bc939f 0x23b2529c0ad15c1) (w 0x17ac6d647d78fae 0xf3c4214a9387f6 0x227c3d086b9028e 0x2fc54980c311fa)) (q (w 0xf3e47881470a8e 0xf3e1e7868f11dd 0x145a2c4c2750b11 0x21fa2fdc1a10bf6) (w 0x11fc40045898b12 0x34dc2078b4700fe 0xfd422a88eb152a 0x2fc29b80c307b6))) (q (q (w 0x1e9c0a38a930f42 0x23cc3ee858911da 0x239c47b88f1079e 0x1f5c47e43cf91fa) (w 0x9d40e043cf879e 0xf3e47e83cf0d1f 0x1e862e38b5f1611 0x1d4436086811d05)) (q (w 0x23bc0a3831d06e2 0x8344fb87230f42 0x1e8647e83cf119e 0x218c04a8cf902e5) (w 0x51c6a382a307fe 0x233c10682eb13ee 0x1e8447887dd079e 0xc6a0e0c8fd0382)))) (q (q (q (w 0xbae10681c117e2 0x2fd21e7cbef0381 0xbae17583cf012a 0xbaa1e7c9510ec9) (w 0x2332175c21513ee 0x10ac38588f10ad2 0x19fc365866b1752 0x10243b787a70aae)) (q (w 0x23c21ffc8ef0006 0x15a625384d31aca 0x1cbc07f857d0ec9 0x30c17184ed0236) (w 0xf1c1df8bf510c6 0xfcc1fc8569085a 0x155c3b7887f07fe 0xc3d384090cfe))) (q (q (w 0xfce47781c10d96 0x1dac2e880830ec5 0x31f21fcc8f10fba 0x7841c981d70766) (w 0x12a43fa87f91942 0x359463f89970b0e 0x23ac43f85c91a96 0x23bc47388f707e6)) (q (w 0x233c3d386cb07f2 0x19221fcc1c105d6 0x124454486bb04f2 0x1cac462820f0d0a) (w 0x18ac66480710cea 0x23cc1f981c1113e 0x1c60e086cb07f2 0xfce2f68a8311e1))))) (q (q (q (q (w 0xfe647681c1195a 0x263c23682790099 0x2a2406180b50346 0xfec0b4816b02ca) (w 0x14e418c820f0cce 0x1c1c44f89510a66 0x2f9c1a5872f0e12 0x1dac47885930e86)) (q (w 0x1c413a88ed0ec6 0x70436587650e42 0x23b41f98071028e 0x13603881c104ea) (w 0x9c430482a51541 0xd2c5f380b70346 0x59454487430186 0x164c1fd816902d6))) (q (q (w 0x14e418c820f0422 0x1c84397895111e2 0x1d943b587070e12 0x23ac1f988430ec6) (w 0x70444f86cb07f2 0x13dc038804d0dc2 0x2e9a026c0710dd6 0x1dac6c888410fba)) (q (w 0x3c165863e80e3 0x1c42f780c30d7a 0x3e477873b0ed6 0x6bc0d6813902f9) (w 0x161c3d58c3b0902 0x2f0c4cb87cb0886 0xacc63f86031aca 0x23c42e48391057e)))) (q (q (q (w 0x23b413a88ef001e 0x233c13488e711ee 0xdbc3a38a80801f 0xacc038cc1518fe) (w 0x9a447388f70722 0x1f6c43f800f119e 0x704175804d06e2 0xc45488ee816b)) (q (w 0xdc43ed887f001e 0x23c40e082eb009a 0x233c6c88841016a 0x3e175804d06e2) (w 0x6cc29181050c31 0x2fc4f1860f0cca 0x3c3b581470a8e 0x31347218b42809b))) (q (q (w 0x21040db861b0b06 0x261c2ea84f31b22 0xdec47388cf176e 0x185a05ac7230a8e) (w 0xc9c5f48b650366 0x3c47a889f016a 0x1994747804d11fa 0x151c29984dd017e)) (q (w 0x1ca45a1404d828e 0x1d4c1be875504da 0xdec4738a55179e 0xf6c19b87ee816b) (w 0x23f422a80b48187 0x1342de85ed147e 0x30ea026c00f11ea 0x1c461385cd1a0a)))))) (q (q (q (q (q (w 0x31241b78c151502 0x239c47b84090b26 0x1cfa038c04d11e2 0x1adc148829504c2) (w 0x27841bb88a50722 0x1fd44118c7f1892 0x33645618593016b 0x23c403888eb182a)) (q (w 0x23d447388f7009a 0x13627b87a7001e 0x2622038c54b0f19 0x13443f41058246) (w 0x13434788ec809b 0x23bc2ff813c8273 0x359447682750b06 0x23b413a88ef1a96))) (q (q (w 0xe9c63f8a66827b 0x275c598851711e6 0x265c2c18587160e 0x23dc6a58d651786) (w 0x9d447785c911ce 0x4f447589b711da 0x13400788f510fe 0x5a6583843e827b)) (q (w 0xd840bec3430c11 0x4f447841ad8b36 0x6be2a98a4e827b 0x6dc1c980d11081) (w 0x129c2d2861b06c2 0xe9c20780810822 0x239c47b8553035e 0x160c2de813d0bfa)))) (q (q (q (w 0x23bc1f080a70aca 0x23d402688ed04ea 0x317447741af801e 0x197a0e0c3db17b6) (w 0xd2213cc291052a 0x3882152c62718aa 0x2eac779847d016a 0x20c415288250d6e)) (q (w 0x1f946268c490f9a 0x2b2428f42a58dbe 0x1b242ef8b2d0352 0xa940ff842f0866) (w 0x23dc3e688131062 0x31342fe88ed11ce 0x9e41c841a99892 0x23d40d481ff853e))) (q (q (w 0x16f420481c1035e 0x1344768139027a 0xdc424d41a9801e 0x217c5f38ac90e86) (w 0x6bc0e081a90b5e 0x16f400788f50812 0x23b409c88fd027a 0x1dac3b041a9809a)) (q (w 0x1d0c390838d06e2 0x1a742c185af17ce 0x4f42de81a911d6 0x134476813911fa) (w 0xff434c860c8353 0x6cc4208a3b17ce 0x17445d385db0d3a 0x6be47588ed0ed6))))) (q (q (q (q (w 0x197436081fd079d 0x20c2e841c18cb2 0x4e447e85530bfa 0x20e02688ed027a) (w 0x4dc56483710381 0x25fc4ca885f0dfa 0x17440d781b307c2 0x23f400788f50106)) (q (w 0x4f42a981a90272 0x134476827511de 0x4ac04a81728107 0x227c46789f717d2) (w 0x134476808309da 0xf1c13884248273 0x2eec420413d9d5e 0x15d414c885f036e))) (q (q (w 0x10945fa88630a16 0x2a44cf88cf027a 0x3c44f83db17b6 0x154c27488ef09da) (w 0x23b404184eb0cca 0x17442c440a9809a 0x217c5dd8841036e 0x13b444f899f0aea)) (q (w 0x23b404185530272 0x142430d41a9809a 0x2eec42081b702de 0x7062a9857510be) (w 0x2f9c5dd88b51001 0x115c1d381a110be 0x1d4209841108fa 0x23ac4bf85bd0382)))) (q (q (q (w 0x239c47b81390352 0x23bc26e800f11ea 0x19942a985fd09d2 0x134476808309d6) (w 0x17ec47e40a98152 0x154c0a8803f0ba2 0x6bc47e403f8256 0x160c5f3819b1352)) (q (w 0x23ac7578a87027a 0x2fd40a1803f16de 0x23d42a980a9026e 0x13a447784dd001e) (w 0xfe02688ed0106 0x3c47a8ac712fd 0x20c27488ef09ba 0xfc478804d11da))) (q (q (w 0x2f0c2c188ac8153 0x4e647685c91a96 0xe9c1e28a6711e5 0x352c09c89970b0e) (w 0x260443f85c918fe 0xfc47880a911d6 0x20c26e84e911de 0x239c47b804d11da)) (q (w 0x1cfa007c00f11ea 0xfe2cb860108b6 0x1aa026c5af151d 0x167c4c1406b893a) (w 0x9b41324083914e 0x283c1be89970c0e 0xe445e78c43186a 0x17bc5a940a986f6))))))) (q (q (q (q (q (q (w 0x4f62f782348273 0x329a0cdc45d152d 0x7220d4c5e90bde 0xc8c02441af8a76) (w 0x72619f82668383 0x279211ac5ad0799 0x1cc40074265828a 0x5640a88a1a84db)) (q (w 0x56616d88be82a3 0x1cbc2f885811395 0x18dc22f8d1084e3 0x9e62f88e3884eb) (w 0x3b5214cc5ad13b1 0x17b43bb42a585aa 0x19fc1fa8cee85d7 0xcfe1b381bc866f))) (q (q (w 0x25c6dd852b0409 0xf0c22080130ab6 0xd261808954840b 0xdf6434800310cd) (w 0x10c21e6c68b1b01 0xc721e7cca70006 0x65a1f9c06300c2 0x150c0a48b39017e)) (q (w 0xffe2f38da087f3 0x24fa14cc54f0531 0xbe2218c94d0006 0x9ce1b281bd04e6) (w 0x10ce2c9859b10cd 0xe6a22bc0031275 0x106a1cdcafb0872 0x1a4437287a9031a)))) (q (q (q (w 0x18ac33b8ca50652 0x3c1688af0831b 0x222222ec1cd0022 0x1564020448190e2) (w 0x1b743a586468937 0x19dc4d3832b1aee 0x44007835b0c56 0x142e24089548a13)) (q (w 0x1cd224dc5090935 0x126c58945098af6 0x13c46c4449b8cee 0x18ac07d8c7b05c6) (w 0x63446540fb8cee 0x147e37d8ad6831b 0x22f42a8853f05fd 0x147c17842ff8c56))) (q (q (w 0x734007852386b6 0x446b780f70d62 0x14ce3ac894681ef 0x1cd407e845d0e21) (w 0xf4c08084451332 0x273402582590a02 0x2b5c35886491532 0x252426f89b50812)) (q (w 0x21ac39186770e26 0x22f44b0893b07c6 0xe9c17f855d0c56 0x243c008800f01ee) (w 0x32dc284884281ef 0x191c324804b01f6 0x22f433b82590d76 0x1e3c74540fb8c56))))) (q (q (q (q (w 0x2a6413386b905c2 0x329400885f701f6 0x34ec45b862b0cee 0x34ec4b082af01ee) (w 0x126c31588bd01ee 0x3dc0c6867a81ef 0x3ee5d0888c81ef 0x133c31140fd92d6)) (q (w 0xbfe1af87cc831b 0x2e421e9c51f05e5 0x11163148b33166e 0x117650c85831285) (w 0xc1224dc38316d1 0xacc22144cf86d2 0x172463f83930572 0x147e0d881708a13))) (q (q (w 0x2c522a7c35b08b9 0x2bb449545518cfa 0x15ee1d78dc28ad3 0x40473488bd0f0d) (w 0x240417c8583074e 0x24ec1ad81d5049e 0x15444a489570af6 0xaba2b4c56901ee)) (q (w 0xca458589610caa 0x106a194c56911b6 0x106e106866d0dca 0x280c0c780f10f11) (w 0x305c16d86e513e6 0x2e844a4418f8776 0x90c03083a50292 0xeec445841b031e)))) (q (q (q (w 0xb6c45b820d0076 0xc9458589610e3a 0x212a01dc67d15ca 0x19c46c886e31bda) (w 0x844222806100ce 0x222c41b878906f6 0x22dc07b8d5901e2 0xc94585896105b6)) (q (w 0xec46d867d15ca 0x102033c329001e 0x258443588b91646 0x63e192834b1616) (w 0xda41078cc7055d 0x22dc0338ab7031e 0x3c1928b0b12c2 0x2c8c49d40678652))) (q (q (w 0x4bc09a834b10d6 0x2e5c49d42af956e 0x20dc08e812110d6 0xc940248b7d055e) (w 0x1e245b9411d85b6 0x22dc6ac80f1106e 0xda40c740f185b6 0x3c455b89f316d2)) (q (w 0xec08e80670dca 0xb6c5728b0b12c2 0x22dc194800f064a 0x211a01dc67d01ee) (w 0x134c50b4067961e 0x4762dd88d881e3 0x357201dc3130075 0x335c301418f8576)))))) (q (q (q (q (q (w 0xca61ad8942855f 0xe6a1ddc32b1ac1 0x29346c7441b8fea 0x1544660803a888b) (w 0xcac45c80408ad3 0x19f457e45698ad2 0x160662280408af7 0xd6c01d87230af6)) (q (w 0x26c42c982ae8af7 0x3c192871d0076 0x3ea157c67d0af6 0x3dc45c80410876) (w 0x3c192803b0ad2 0x339a157c2af0af6 0x15a616d804916fa 0x1d9c01d8e551785))) (q (q (w 0x4bc604457b8776 0x164c458412f90ce 0x2da409784ce8b13 0x22bc16d83250c52) (w 0x24e42e38b5f10ce 0x2d24341857b0b12 0xeec3b3803b064a 0xd6c2c0412f855e)) (q (w 0x4bc007803b0e46 0x2c4a097c67d15fa 0x10ec49b42af8cfa 0x15442af804112aa) (w 0x3dc4b5803b1172 0xabc38a8767025e 0x164c48b403b8776 0x2582097c95501ef)))) (q (q (q (w 0xd2c60740f781ee 0x41404283a2855f 0x16fc511432582de 0x13a429f850e8777) (w 0x11162228cc28877 0x3a267c6d71b61 0x13ac0cf453f9802 0x15465308ad6833f)) (q (w 0xabe2c982af1801 0x157e46a83af11ad 0x235a2bdc98519dd 0x6456745819502) (w 0x4d448d81c28b13 0xd8443445a59842 0x37413e80ba8ba3 0x6d40c640bb81c6))) (q (q (w 0x9f600f8588831b 0x3be1b280ef0e81 0x16e22c4c737126d 0x110430c86210366) (w 0x16bc08f45db8896 0x6362d8818c823f 0x143a2efc3c70db1 0x20f400745fb940e)) (q (w 0x18366cb800e8c03 0x1d74378872114e1 0x185e0938a288c1f 0x98a28ac515001d) (w 0x18a631086230bde 0x98c0c585e90c39 0x18de0fc86290982 0x38a231fc00311ad))))) (q (q (q (q (w 0x194196465587e2 0x1ac0568ad901b6 0xcb600188d880d7 0x3c02054c5cf0151) (w 0x22d41a14665945a 0x155c1e285028687 0x199e33f86e88a07 0x3a338c48b1645)) (q (w 0x38043af41338266 0x2c0443e46778da6 0xd6c2cd8ada8cf7 0x496092800e8cfb) (w 0x1e6a341c35b15b5 0x3a347c44b0be2 0x190c6ac42df85be 0x145c2d281c30e3a))) (q (q (w 0xbca348c5110e1e 0xe4c149841f102a 0x161c30146d7871a 0x3be38080ee8db3) (w 0x295a36ecb1d13c1 0x8d236fc3230b4a 0x33ea11ac5530256 0x782370c2d11bd2)) (q (w 0x57414c88d5006e 0x1b7c00786e10632 0x8d45f985530c5e 0x40455589de806f) (w 0x237435b856d0e82 0xba45aa881d006e 0xe341c98371057a 0x20fc2de85ed11b2)))) (q (q (q (w 0x154c31483ed0c32 0x2174266845511c2 0x122c5e788e50ed6 0x9ac16b403791ae) (w 0xd5c17e839315ae 0xbf61b0863485af 0x3a0f1c1e3001d 0x7bc0074307860e)) (q (w 0x18a64c1800e83df 0x3a182c305001d 0xc24007412d825a 0xc2e185800e8613) (w 0x3a08cc119001d 0x4a400741218242 0x4d609a800e8253 0x3a0f4c1e9001d))) (q (q (w 0xb6c00743238646 0x7ae0f5800e85b7 0x3a0f8c1f1001d 0xb9c0fa41f383e6) (w 0x7ee17381fa83eb 0x3a31aca9f001d 0x2a9c007436986d2 0x1b865b8800e8dbf)) (q (w 0x3a372cb77001d 0x2bdc00746e99572 0x1c465d1800e8dd7 0x3a38acb99001d) (w 0x30dc0074729969e 0x1cde4d6800e8e63 0x3a39fcd03001d 0x37dc00747479a6a))))))))) (q (q (q (q (q (q (q (q (w 0x1d566fd800e8e97 0x97a21bc437001d 0x1e0c007425f85ce 0x1e0e517800e8edf) (w 0x3a3c3ca63001d 0x38ec007478d9c6e 0x1e6e728800e8f1f 0x3a3d0cd45001d)) (q (w 0x33a400747a799ca 0xa9e153800e8f53 0x3a3d5c8a7001d 0x2d8400747198e32) (w 0x1f76640800e8faf 0x3a1c3c387001d 0x91c007458d8b1a 0x1f9617389a4848f))) (q (q (w 0x3a3f7cd53001d 0x89400742198432 0x11e1738046844b 0x3a409cef9001d) (w 0x127c0074815967e 0x126024800e893f 0x3a399c2e70e65 0x2a9400740118022)) (q (w 0x2106648800e907b 0x3a42fcce1001d 0x2ad400741c38386 0x21fe450800e90c7) (w 0x3a041c083001d 0x216c007415982b2 0x15a62b4800e90b7 0x3a0e0c1c1001d)))) (q (q (q (w 0xabc007415182a2 0x16962d2800e855f 0x3a173c2e70a05 0x151c347400f8d22) (w 0x5d4046885a8a07 0x12242f0469182e2 0x17863918751130e 0xd6087803505f1)) (q (w 0x193a13bc12304ed 0x119e35c86f508ce 0x60a44fc1cd0615 0x13a42fd45778aee) (w 0x154c11b45fb8a76 0xbfe1a882fe846f 0x22862f485a90801 0x2296274853d183d))) (q (q (w 0x1a72453c3230c51 0x8bc15148ad8bda 0x108c377852f0472 0xefc34c86c1085a) (w 0x1174213887d0e9e 0x261c0de837b0d62 0x223439185bd06b6 0x17b42748cab0a86)) (q (w 0xc7a117cbcf0bce 0x25cc1c683711376 0x131c1ad822f12d6 0xb8c2f683db07ea) (w 0x3a3c59c814907f2 0x2f8c2a18021044a 0x13a42a18d8e844b 0x16f400e8d2a845f))))) (q (q (q (q (w 0x761bd8987179e 0x20b211cc02d10f1 0x8bc44188ad003a 0x8942a184e91962) (w 0x8961b38ada803b 0x742d6802107f1 0x8be2748caa8043 0x308c39182fd0e85)) (q (w 0x114c00c83a1170a 0x16bc010822f003e 0x742c185a70b5a 0x373c4ce401d89d2) (w 0x17b45bc8b9307b6 0x702010c76b0a86 0x6dc3d0422f828e 0xbf62f684948547))) (q (q (w 0xfe619182db1695 0x32f2213c101060d 0x31f44ae4453839e 0x118c35b4495875e) (w 0xd6c3a18ad7098f 0x1e8663989e08a5f 0x22b63458bd70859 0x254a05cc55d0171)) (q (w 0x330449c48b18626 0x1a5c458894915f2 0x332c4a448b992a6 0x1c644a548bd9162) (w 0x25543e28952917f 0x1ba45e647c59172 0x1c6c16d815f02aa 0x252c2c983290656)))) (q (q (q (w 0xcac5518d6b1272 0x25244a988b30ece 0x5563e288d91162 0x5544aa8e5515fd) (w 0x55644488b11292 0x2d6449c8ee71251 0xec4a6832b1546 0x254c3b387c511b2)) (q (w 0x57e24089551296 0x1a0c1ad86ed181d 0x2c4c73783298b26 0x57c45889490d12) (w 0xcac6b5415f92a6 0x1de40e684269173 0x39bc007442792ba 0x166c2c989d71272))) (q (q (w 0x1f1445889490b06 0x1292465c9530656 0x329c26280c70daa 0x16cc0a8809f080a) (w 0x5dc6a8876706d2 0x18340cf800f02e2 0x22cc49c8e6f0c02 0x5543e288b10076)) (q (w 0x3e09289530656 0x27e0af88cb1179 0x254c1958d6b117d 0x102400788b11292) (w 0x27c4aa400f82be 0x57c16d400f801e 0x252c2138938813f 0xcac3b38d6b0c02)))))) (q (q (q (q (q (w 0x27c4a9815f1196 0x57c46589a8813f 0x27c4aa800f0ba2 0x1a443a3859e801f) (w 0x554007892913fa 0x3e4a9815f0656 0x27e1c683710105 0x1742063c2db0609)) (q (w 0x27c1a580c7024a 0x3bdc0ea84c6813f 0x2cf2063c2490576 0x28c44724155824e) (w 0x267c2ab891082bf 0x16da202cbff04ba 0x1a2c173442788d2 0x11a425e827c85cf))) (q (q (w 0x2ffc275840508d3 0x124413e42e785ce 0x1a4c4e2842908d6 0x13ac3858557078a) (w 0x10145ff825d133e 0x11a43a542e785ce 0x2ffc275840505ce 0x108c04683a085cf)) (q (w 0x8944354405885a 0x370408081550c12 0x134c59884a70b06 0x2ffc0c0868b080a) (w 0x155c17386e104ba 0x13ac13e4155878a 0x1bc64c418189da 0x1aec0f8864e80df)))) (q (q (q (w 0x9760548888844b 0xf4a13eca050ebd 0xbc17c42e786b6 0x19941c6402f8322) (w 0x30425580d28323 0xeb425884148183 0x15ba069c8d500f6 0x5e427287250b1e)) (q (w 0x28c06080d313c2 0x31fc3e381e100f6 0x21f441f8293057a 0x18dc0db8393071a) (w 0x26fc2dd88e50ed6 0x23841b08bc311b6 0x217446a84f711a2 0x23940a3866280f7))) (q (q (w 0x28c56a8afe8147 0x28e43e853b09d2 0x4ac04280c50175 0x226c0e581b7024e) (w 0xc8a05dc4c30882 0x38c0bb82b11516 0x3060db80bb0986 0x60c15882590071)) (q (w 0xb8c1ac80ff0726 0x2174225844113ee 0x11242768bf302e2 0x226c06080850122) (w 0xe60db80bb0986 0x57c12c83471d35 0x5c407f89f70306 0x11245f984ed05c6))))) (q (q (q (q (w 0x1d0a060c44b1136 0x27dc1ac815f1912 0x2440b78177061e 0x31430d85830182) (w 0x217401c84a10946 0xe60db80bb0986 0xe402685ef002d 0x5e26180a311b2)) (q (w 0x36ca01ccbeb11c9 0x163c408404d8ed6 0x13447289a90b46 0x29441c682bd06e2) (w 0x11e446888e10916 0x5e00b883f10ba 0x5c2d785bb0071 0x47200bc0a311b2))) (q (q (w 0x123c20740398146 0x60439d88df07c2 0x98c25384cd0316 0x236401c88e5002e) (w 0x6cc03d40bb8146 0x235405d86190b7a 0x5c13180a311b2 0xe4472876b0c6e)) (q (w 0xa64093803680f7 0x1a742f4887d0316 0x13dc01c88e500f6 0x5e2a9801704c6) (w 0x21f201bc0550f01 0x23845e688e50152 0x236c09686e911a2 0x27dc16d889b002e)))) (q (q (q (w 0x180c54d85208073 0x1eac43e88dd0b92 0x73401c813717e6 0x5c46d8159025a) (w 0x278425682c08073 0x2d5414987cf00f7 0xe344cb86d918fe 0xd6c6b282d71516)) (q (w 0x2344470887d0b92 0xe601c801711b6 0x16f4359807b0c09 0x1ec43e7889d03be) (w 0xe4c1bb82e916aa 0x236446888e1071a 0x5c46d859b0072 0x19f41278daf0212))) (q (q (w 0x5c46d859b06b6 0x1d0c37d872510fa 0x236c2cd8e1706aa 0x62a03dc35b002e) (w 0x350c2f985f11b96 0x23642748541024e 0x239403d885d0072 0x9bc63b87a080f7)) (q (w 0x81c1c985970b0e 0x1c8c1ad89a915ae 0x2ee2e086d88147 0x236c46888e10145) (w 0x15a203dc07b002e 0x13a41fc8323028e 0xe446c81870a82 0x15c444e40a380f6))))))) (q (q (q (q (q (q (w 0x4b43c680a31926 0x13a400b807b0a82 0x2f0a00bc03911b2 0x1c9430481ad08fa) (w 0x21f201cc59b0e86 0x16c744407b95fe 0x3061a68a008147 0x1862062c0170b01)) (q (w 0x34e2f684cd0a8e 0x151c2818beb0315 0x34c2f686511b42 0x1ec069c8e50ed6) (w 0x18fa071c0c511b6 0x38c196411d802e 0x62a071c01711ae 0x1b2c39d876b178e))) (q (q (w 0xc46c85f70cea 0x236a0afc01711ae 0x1ec472815f018a 0x4203dc0e311be) (w 0x38e00b88d70652 0x18ac3208a7504cd 0x226c35d86b90316 0x57e315866b07f6)) (q (w 0x192463d85471d1d 0x1ec2de815f0c8e 0x18ac75e80e311b6 0x5e62a38d4282bf) (w 0x6cc30d86e30c39 0x16f41f1885d0a8e 0x236c00b88d700f6 0x38e008815f01c6)))) (q (q (q (w 0x57e042814502d9 0x100a071c67501c5 0x72e2a28abd0cde 0x98e3628379176d) (w 0x3bf2137c0e311be 0x13d4271841507ca 0x1adc28284fd1316 0x104a187ca790e8a)) (q (w 0x120c23e865f1c0a 0x16742b2858b1686 0x1f1c41287b9061e 0xd441af82ff0f86) (w 0x1c8c4ed84f2861f 0x1e442448ee2868f 0x26a42ce8347192e 0x9bc18781bd116a))) (q (q (w 0x5c46b88d111c2 0x38c46f807b0c5e 0x341468e858a84df 0x238463b887d0bba) (w 0x16f426a883f11a2 0x168442e859311b6 0x236c2a1801711ae 0x9bc46a807b0b26)) (q (w 0x10fa187c01711ae 0x1bba1a3c5d50bba 0x2edc26986c11246 0x21f42e7837b11b6) (w 0xc3c53c86b10d16 0x9be13788d500f6 0xc3e618829104c1 0x10a42168bd5032d))))) (q (q (q (q (w 0x13bc385864b007a 0xf644d868b0792 0x13c401e8cf70745 0x350c03d85bd1136) (w 0x21f201ec07b0b7a 0x152c01e43558b9a 0x342405a85e4807b 0x235c2c988d111c2)) (q (w 0x146403d8cd9002e 0x235413780e311be 0xd5400b88d7007a 0x9bc069403d80f6) (w 0x38c46f803d11b6 0xf600b88d7065a 0x72a03dc11d11b1 0x290a069c03b0896))) (q (q (w 0x2b2c42e40e386b2 0xf42c1801711ae 0x72c080822e8397 0xc46c885d07c6) (w 0x8ba0e5c01711ae 0xf42c189a906b6 0x17ac2a38ddb1ac6 0xf42d885a90316)) (q (w 0x1dac17e426f8396 0xf42d885a90316 0x9bc47281b30a8e 0x9be0e5811d11b2) (w 0xbf627881490a71 0x77c3db88250d6d 0x1be412783a91c2e 0x43c1ad862f188a)))) (q (q (q (w 0x1bec6d7410f8d06 0xd6c622810f065b 0xf42c1801711ae 0x4413788db11aa) (w 0x170c2e680b4821f 0x238443e8cd9016b 0x3142c188d711a2 0xf408788df002e)) (q (w 0x31613788db11aa 0xf2087c06d09fd 0x9be00b85fd0b6a 0x234423e835b0685) (w 0xf42c186090c06 0x1f6c1918d748687 0xc221aac01105b6 0x8940f883a714da))) (q (q (w 0x1f34147836906aa 0x3124626868b139e 0x11f41a182db06de 0x226c47086030c12) (w 0xf42c1862f11a2 0x235c33d88e5018a 0x62a112c26f002e 0x236c01e85b10b52)) (q (w 0xf24706426f844a 0x12ec4d581411036 0x16c42d4826f032e 0x23642a189d30396) (w 0x31411288db023a 0x71a01ec89b007a 0x17cc38589d50992 0x32b467f848718d2)))))) (q (q (q (q (q (w 0x31633f83f50a96 0xd6c70b8335181d 0x1b241f541418b26 0x30543ea87eb1052) (w 0x182453784ad1a0a 0x239406288df0c4e 0x235c46888e10152 0x146401e88dd002e)) (q (w 0x305461d41cb8812 0x23843048a6f1a26 0x189c00b88d711a2 0x89601e88dd11be) (w 0x2a411280c511c9 0x102446888e10396 0x22405a40c590fa 0x16f465688df044a))) (q (q (w 0x239420485931502 0x234400b88d70152 0xd1a0e5c87d11c2 0x312c1c6875305fe) (w 0x1c8c52a8bb7052a 0x2344470822586f6 0x5c46b803d11ba 0x15ca137c87d11ca)) (q (w 0x62c147c1970da2 0x1dac30c85b10b52 0x150c269826f0bda 0x62e44d81cb11b6) (w 0x1eb43e98081138d 0x25741af803103ba 0x5046078c4b0a0a 0x23444708c110b26)))) (q (q (q (w 0x235401e88dd0abe 0x20600b88d70316 0x237400b8c4b11ad 0xd6c50941cb807a) (w 0x9be27c8ab083bb 0xbb41378c7909f9 0x7760ee82ef04df 0xc428084dd07f1)) (q (w 0x2ab421f87b712ee 0x32ec12d854703ba 0x2384328862718b6 0x157c46a88d711a2) (w 0x236c01e88dd002e 0x7760e5818b0102 0x401583ef1a6d 0x1f543db87eb12ee))) (q (q (w 0x1bf46be84e1087e 0x105423d8d3685db 0x4944fb81768613 0xc2403a81b30a8e) (w 0x235c46888e105da 0x5c2af88d50a32 0x20446d803d11ba 0x5de0c581dd0396)) (q (w 0x1ed43ce8d3f0221 0x13f40c3863912ee 0x237430880310abe 0x235400b88d7007a) (w 0xd2c39842ed8316 0x157c1768633155e 0x5dc3088101039a 0x5c46b803d11ba))))) (q (q (q (q (w 0x442176c18b11aa 0x1e643f683ef0012 0x3441c940099bb2 0x2400083ee81a3) (w 0x270c25c80d11a6e 0x37643ea87ed1006 0xc5472d4009955a 0x1b2c4ce87630ce6)) (q (w 0x1aac47285ed0ed6 0x107447240d187b6 0x103c255847f107e 0x189424a800901a2) (w 0x13f42c182ed0c7a 0x234447081770c22 0x235428c818711ae 0xf446e80170abe))) (q (q (w 0x237c0e5808111b6 0x284a004c18b03ba 0xd6c55788e904de 0x237400b855f11ae) (w 0x1ec004818b007a 0x5c33888d68013 0x236203dc00910ba 0x189c010811d028e)) (q (w 0x23942f68cad11be 0x236401e88dd00f6 0x16845594021823a 0x157c004885d0916) (w 0x5c46b803d11ba 0x30440d640218042 0x23542af86090952 0x165401e88dd11a2)))) (q (q (q (w 0x2442e801711ae 0x47406288d8807b 0x217400b88d70b2a 0x8446d803d0012) (w 0x145c59281c08013 0x5e0ac812d1236 0x863fc88011125 0x11fc36185d70919)) (q (w 0x1ee1c38008807b 0xd4462684fb1401 0x3162c1860e8103 0x3462218ac3143d) (w 0x10542078029006d 0xa402a88c2806f 0x27a02ac415081e 0x30c4651411d8646))) (q (q (w 0x1fd421f819105fe 0x22639180890176 0xf620bbc2450011 0x7ac004418b8d16) (w 0x46416f83068323 0x251c5468936835b 0x7064d48ab112d6 0x152c5b1879b1241)) (q (w 0x7760a382a68397 0x24ea0f5c7090609 0x11fc5fe42459916 0x1044a2426f8bae) (w 0x22e045800885db 0x8da00dc2db0035 0x1aec3784237824e 0x9061208008860b)))))))) (q (q (q (q (q (q (q (w 0x1c5219ac1d50aa1 0x1f321a1c1470646 0xe341c983750572 0x1a9a1a3cafb1632) (w 0xc460d43558912 0x2c940d08b1a86f3 0xe1e09f8143004a 0x2de05b84cd08ed)) (q (w 0xea609f874d0b3d 0xeb64248003108d 0xf162cf8003070d 0x66e359819b18b5) (w 0x221a137c3dd04dd 0xf664a083d38152 0x24c41eec0a91109 0xe7e016839e87d7))) (q (q (w 0x1b621f7c76b1bf9 0x2ec65a43f9916a 0x1a6400440bb98e6 0x6a62f681a8880b) (w 0x41200dc3230035 0x6c46b641058362 0x4f63b5813c882b 0x3e20a8c15702a1)) (q (w 0x152c32a40f98882 0x246048827682af 0x20a13bc32310c5 0x1dac17540838646) (w 0xf261e488ac85d7 0x1fba20ec6a10f21 0x1a8c525442386b6 0x11a63508c968887)))) (q (q (q (w 0xc3a235c54b0ee1 0x424017430f852a 0x5600a8506805f 0xc92084c723040d) (w 0xf9c01e42078362 0xc9650e8bcc807b 0x7240f5447785b6 0x220e4c7090dd2)) (q (w 0x1a5c00441eb8662 0xb2616480088663 0x220f2c1e50011 0x1a6c00441e383c6) (w 0x122e346800888ff 0x22246c6810011 0xb1400442cd859a 0xb0e1618008858b))) (q (q (w 0x22116c22d0011 0x27400440998132 0x25604a8008813b 0x22043c0870011) (w 0x7a4004408f811e 0xc9e193800883d3 0x22119c2330011 0x83400442098412)) (q (w 0x79e0f38008841b 0x220f6c1ed0011 0x82c00442298452 0x8f611e80088417) (w 0x2211dc23b0011 0x8fc00442438486 0x84e10a82128013 0x7d20fbc21503ed))))) (q (q (q (q (w 0x2bfc41641f5842a 0xe8454088371cb6 0x114c0de42158746 0x161c605423f86ca) (w 0x114e0c8864a86cb 0x150429482151055 0x7ac38e42158b7a 0x85429c448f8a9a)) (q (w 0xe8c1d08879028e 0x101421442159106 0x122c3254429813a 0x56c0ae81768923) (w 0x1256358852282b7 0x20cc2a58a830a61 0x12861d083a30006 0x207c370854f0851))) (q (q (w 0x128441581550aae 0x12861d083a3073e 0x300c17887390549 0x7444198b9f1b36) (w 0x105c62982bb0d6a 0x209c40c839503aa 0xc5a152c6270ca2 0x17d457444179762)) (q (w 0x1b040fe835b1c4e 0xc9c4198dc7173e 0x1944224844f03a2 0x20dc2508827054a) (w 0x11262cd8796854b 0x113e37286e71065 0xe8c1cf82a50a2a 0x296c17c42a5906e)))) (q (q (q (w 0x73424a44a1849e 0xe7c24584910c8e 0x62441a4491874a 0x6261d083a5054a) (w 0x21643a782891065 0xe841d2866b0d82 0x74441942898e46 0xa944168327124a)) (q (w 0x207c20485fd106a 0xa2441642a58922 0x207c152848d0312 0x10a20c4c5fd0922) (w 0x29416042898aae 0x1dec0f087cf08ca 0xe4c16b87cb0f8e 0x220c564837706e6))) (q (q (w 0xe544f788791066 0xd9c248881f1032 0x20dc2a981a1004a 0xe8414488270312) (w 0x852012c02d073e 0x20da0c4c833005a 0x154c01985670892 0x250c17c870105aa)) (q (w 0x754742845d1202 0x296c173428989ee 0x73432686b11c2e 0xe8c144881f0942) (w 0xe941cf802d06b6 0x862012c189004a 0x113a0c4c2db0646 0x154c40a88370b06)))))) (q (q (q (q (q (w 0x4b401683a30a26 0x114a012c39f004a 0x35a402a42198916 0x75c07683610222) (w 0x2d1c3bc8a8d181e 0x312c2c983af12ba 0x854001883280ab 0x96012882b005a)) (q (w 0x3b60f5833102f5 0x327a088c76d0879 0x18ea0bdc20d091a 0xbd417c86ff0e7a) (w 0x29dc3808566842b 0x30c4619428985e2 0x11f445a817c854b 0xbd630182c18c12))) (q (q (w 0x920dac1b51735 0xe56193809513ce 0xe7e193809d0481 0x921d0c3271d89) (w 0xb1413343a58416 0x5044af44298592 0x151c7358945087b 0x27f44c94449801e)) (q (w 0x110428c88c9126a 0x164c70b444f8896 0x12461058d4688a7 0x51c0b98e7107ee) (w 0x1256193809d0a96 0x177a250c20d0485 0x10aa251c0130aae 0x92252c09d080a)))) (q (q (q (w 0x25404582331c8a 0x82c20b4233864e 0xd6c3f944ab864e 0x7c00c80248963) (w 0x15144fd40198046 0x95423287ca8047 0x39402f80e08973 0x12ee0a1802480bf)) (q (w 0x2dba261cec702ea 0x2632263c3e1168a 0xc7418d83710e1a 0x6ee10681bb026e) (w 0x1326261808b0049 0x784000807d11f1 0xc40ef407d8f76 0xb4c15d84d585e6))) (q (q (w 0x13863d787c306a6 0xc72271c1170049 0x2592275c20b0296 0x13ce2748d711b8a) (w 0x5d40b88e4709c5 0x13e65b284e3828e 0x363c288811b0049 0x14165ec886a89ff)) (q (w 0x20da283ccff1d15 0x4c224fc783093e 0x67c7454513949a 0x14a60998a290a2b) (w 0x144c67f85ab04e1 0x4fc0124271914a 0xe0c10945518286 0x2c3417189e70632))))) (q (q (q (q (w 0x25c04e808d004a 0xb922afc14702e6 0x49c0cf417f82fe 0x13a42f98d4285cb) (w 0x49c28a893b1292 0x49c2748dcb1276 0x84a28ac93b1292 0x33dc10945699796)) (q (w 0x16cc1e585168adf 0x13ce0a384f28797 0x1bac3ff8213062d 0xc8c16d81891a82) (w 0x51c3eb4517825a 0x4fc3c445718ca2 0x16060f481588ae7 0x5cc0b880990371))) (q (q (w 0x114604a84508b17 0x4b43c4835915b9 0x11442c581010236 0x22dc19381471ae2) (w 0x11c406f458b90d6 0xb34121842d14d2 0x10b62658441080a 0x109c21244418372)) (q (w 0x33fc74583bf0a1e 0x289a213c8a509d2 0xb7c64983f50c5a 0x1e3c4e587a902aa) (w 0x22dc39b842707ee 0x106428342df89d2 0x35c21dfc8a5077e 0xefc24f83f700c2)))) (q (q (q (w 0x153c4ab42df85be 0x10661e88b16877f 0x5ca0fac6db03e9 0x109e5f0820b144a) (w 0x51c0ed820d1421 0xb842144471864e 0xe8619383a10486 0xf061e0868b1471)) (q (w 0x67224fcecd0985 0x7a4185419d8932 0x11fc38e45078252 0x13a4029459583d6) (w 0x16ae106839480a7 0x2bf22d9c3230e21 0xc4412145b58662 0x99a188c31d0636))) (q (q (w 0x2814170831d0412 0xb240bb45b7979a 0x90c25184268b77 0x175e0c88786884f) (w 0x21aa2eec18908ad 0x4b4092893b164e 0x26425045df8202 0x2e3c4258959091a)) (q (w 0xac414a8291056e 0xd2c2eb8957071e 0xddc19185df0bba 0x222c1bb8ad31116) (w 0x8342468242871f 0x82c72c85b68943 0x5dc12181e703da 0x25645c789570916))))))) (q (q (q (q (w 0xadc42580990942 0x22dc15882950522 0xddc44541ed864e 0xd6c0f682438716) (w 0x7b4159824283db 0x1dfc4b0838f06b6 0x255c0aa892a83db 0xc49d8b8f1702)) (q (w 0xe3e5908ae88487 0x25fc27084891a29 0x1dfc4ad8243173e 0x5ec4ac424383da) (w 0x258438682db0486 0x175c4ab417b8efe 0x25645128b9f0486 0x5ec18d820d0416))) (q (q (w 0x16dc13480031276 0x22dc3bf8961064e 0x1b2c1068e8282f7 0x4ec1bc4243891a) (w 0xb4456482f105e6 0xc6c1ad83711116 0x4dc00187dd063a 0x7f45a2817a8bbb)) (q (w 0x90c4ac83e10bba 0xc9c3bf8961026e 0x834263895882f7 0x29c62644c783fa) (w 0x20a413487d50f86 0x12241c786c90fb6 0x2dbc4ca86c109ca 0x15ca1c7c3e1165a)))) (q (w 0x90c642899b012a 0x256424686cb0942 0x242c0bd84c7071e 0x25840f6895b116e) (w 0xbdc3270efe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,15089819494550180372486),(3,67),(4,8560081975006121230376),(5,140202833797318),(6,16711983305),(7,14362280022),(8,15504023604),(10,8117549285463603519621),(11,990910679572824116),(12,14631420108),(13,15503253556),(14,123709488275657),(15,119860593524871),(16,144296340871759396504834106584161103396880),(17,1121520017039089871),(18,9798992004),(22,163),(23,270245116646735877),(26,46733271146501),(27,123615616863447787264712722),(28,53330743623709),(29,2040039),(30,69825901289551),(31,67076719624269),(32,16711843924),(34,139649050722388),(35,66497266479428222669914165),(36,101165137297460),(38,140202833731774),(41,69521204589672051367919750),(42,262473817284497084069859196969),(43,97926681115942210632744964),(47,7674638256168252833927),(51,954842291477381161),(53,569512871704852527901645709457),(54,14647097636781151133702),(55,109414159106183),(56,67103315993876210384027793),(57,88255274419400942389723140),(61,125906698272808),(62,982955222269371850474568097823),(64,46733875175477),(65,125906832769076),(67,79723788034088),(68,4685950429614276362257),(69,9195020328),(71,110510113611816),(72,882795697455374469),(73,65289853509024612403519621),(74,9195003944),(76,9731907624),(78,13490004008),(79,1031441974760751156),(80,123160135065756),(81,32039153918680209994088487),(82,454905898461274129),(83,51132458672198),(84,572015433302425631),(89,123708816728197),(90,262474421747451937826751922207),(91,8302025737800416338077),(92,136904567431352),(93,2576168109073461088146499926605868),(95,1013430327178879126),(96,3959857172),(97,633895426224304504989161414757),(98,77380661366792630990143664),(99,1639361395613409321),(100,455607274193202270102955999253),(103,986374640124461203),(104,2150175601326982523293919311396895),(105,1121520016971981000),(106,554660008236449403129098764424),(108,9187491980684071469263),(113,414377898519273492),(115,57430765635211376213024841),(117,74961887070548030472773705),(118,16711950376),(119,67075779764269),(120,633895426113660070443569381512),(121,571997517233665424539738456211),(122,116558702215229),(123,1144037459110846549),(124,1040457422635442381),(125,125352849211479),(126,139653278367831),(130,972863841242325125),(132,8523317295),(133,463926292661289037),(135,8052379083746471807875246555832326),(136,136904298897592),(140,10000425012),(142,125908443381812),(143,1013428677709635731),(144,117107988783156),(146,10537312308),(148,10000310324),(150,14295408692),(151,1144031961552789589),(152,8117540287063193264261),(153,117108525670452),(154,117107988668468),(156,9445881507353825239200),(158,1148541614803247264),(160,55531847458869),(168,959349742952816692),(170,15369674953),(171,968387732828618887),(172,14295531572),(173,8560081973906408382504),(175,7932928701997406888071),(180,1010191112391524742975638306882),(187,8560118009300698333224),(188,123709958054098),(189,8264934031338693533736),(190,3579082730948629381180),(191,7748474770410060284051),(192,117112150016204),(194,119859250946199),(196,14295728180),(197,8597137613633330126980),(198,9445746394416463192209),(199,2150098842092337810615132561129476),(200,125905154768936),(201,127008761307337),(202,1144031413340717084),(203,8043748802220925706402),(205,67077122334797),(206,1035950523265114279),(207,986407079945412756),(208,123709353918621),(211,4685950432362250092604),(212,1148541615004549206),(213,50582702825532),(214,101166076813364),(215,9445746396066402181280),(218,8301827553025110147208),(221,8523224494210546327592),(222,8523710524),(223,1148544913942175945),(224,9371972926721147764796),(225,950360687451996212),(226,572013232198762549),(227,70126220901799928511668391),(228,9261094283002015547444),(229,614083246664772770600571568180),(232,1035946126091026566),(237,127008023134409),(238,14429839412),(239,10773348923201055662084),(240,14647138180724011819012),(241,95118829191208),(242,95118829854760),(243,125905692565544),(244,90718635196456),(245,16711622696),(246,123151745474607),(247,828757449729155124),(248,125905692565556),(249,125905155432500),(250,5152306513026551402355797151621161),(251,1026915284114505769),(252,9445746394417000456352),(253,1026915284114505781),(255,6912786479),(257,9371648620262064889941),(258,1013427577661497477),(259,534853873785721177942084698257),(260,11745419304),(261,11208286248),(262,15503515688),(265,1035923583015108649),(266,454914693212176404),(268,1031448572635545640),(269,65289853238753650522161189),(274,4685950431813769379871),(275,2089330846582458981830818015526916),(276,91820295004200),(277,77078245444430635421286422),(278,101716705206312),(279,14429618228),(280,564567156804165031984178462852),(281,128103172087848),(282,123709353992325),(283,1013427026496077981),(284,972895726811005060),(285,6789194543930004275240),(286,8560118009300832780328),(287,571986292754423816),(288,8560118003803140194344),(290,1008922871139590228),(291,9408956496203473682484),(293,139654620708951),(294,29139809837073),(295,50581561843748),(296,2150158271677774314972788484948017),(297,1116978478018658389),(298,38085074311363110877102110),(301,463924642991120452),(302,7895778478980990681154),(303,12685008949),(304,67627347927078),(305,8523669551),(306,1040450275608510599),(307,102266259734690),(310,9408969982263881269300),(311,66498779058382574556143689),(312,631415616694129672019758039197),(313,69822545502228),(314,4021714505177957179396),(315,109412279820340),(316,1148538315999994006),(318,9445881521099196694690),(324,2048738796925900810285083424792612),(325,15906668685),(326,71333560125763489279221905),(327,5192928273849290303295560460345506),(332,1013427027905683604),(335,56629546967087),(336,631425288912419899384035377314),(337,8302007711853611884596),(338,314473646126955815360006520848),(339,11745280052),(342,77380661420840224095264902),(343,6788856736019498172468),(346,50583239294995),(349,3959857188),(352,436901396831813692),(353,97318524297256),(354,11879702568),(355,102266460979345),(356,11879686184),(358,11879456808),(359,463922444504735795),(363,434221),(364,53332153114655),(365,1466420),(366,954851642225360912),(367,5172569111358703126988606445191220),(370,120411020501149),(371,7248191508),(372,1783483730783207455),(373,1148541614467416226),(374,14228062292),(378,53332488503356),(381,2150190464163867563800249042944044),(382,122060220711059),(383,224857241919534),(384,139652204838999),(385,14228119639),(386,9445804948358646071469),(387,828760198978109492),(388,3726625152293264719880),(389,846777896022474804),(391,69825900978223),(392,70124486687155875168190504),(393,2040033),(400,2555838656236901012812690897838146),(401,1515572),(402,1148519071996018838),(403,1515560),(404,1044961014141591605),(406,67626139557933),(407,6510190665),(408,16712015912),(409,9150598491985956544632),(410,59380406329385),(411,8523368657784785150085),(413,959377233897767045),(415,69826236555293),(417,1148536114023514164),(418,2150175605558665667850484832387116),(419,1842042073696870441),(420,139652339761278),(423,3020234781),(426,4095636603756207259692),(430,74961886858860704970645526),(433,2150098844208105591414070947512326),(434,6510305311),(436,851275997957562420),(437,262470492295739760873408970758),(438,9408884439714115485872),(439,6510256205),(444,3099219652964123844614),(446,117661972529180),(447,2150170653798176453410861072367660),(451,8301764499330919202844),(455,347118589870452272934130734267469798948886),(458,968365188544774184),(459,1117003218305491064),(460,569517707998579934007787700372),(461,1819524075560017961),(462,135120634614169604),(463,1044945625609961512),(464,8560257615391454461992),(465,950348591616016516),(466,91819019894824),(468,116558367080580),(469,55531914502217),(470,117661972430864),(474,77078171598925696362324088),(475,1116958684795822165),(476,11953868503918762827780),(477,53332421566486),(478,11953940565911115702276),(479,68917036832273508780646441),(480,1031443075682607240),(482,1013398986734731292),(484,8449590689238487203973),(485,8449581680390233628820),(486,9445795941160532385968),(487,981902380739707084),(489,7821991502686152458306),(490,1026932878649892996),(491,1026937276696404100),(492,954832946501156930),(494,7379269644917123121218),(497,5704687645),(500,262474421489161483201370275844),(501,900789750972612674),(502,1153045214430691473),(503,9408852908468806017232),(505,104465953792135),(508,6510305340),(510,1148545463630962895),(511,9445746396616426447049),(512,9408852909568585605265),(513,1035941177416278150),(514,15638011944),(515,1035945575865442438),(522,828748653166469253),(523,9445881514498905800870),(524,8449581681490282053765),(525,314468809833471633322032930857),(526,4021840609816753848364),(527,3557138452),(529,101167015821373),(531,21194338631924817593624841067244182294740029145128),(532,102266460979240),(534,65289558329584886253420584),(536,126458200227942),(537,116558702321757),(538,88517128732700),(539,81922609545268),(540,1819512527668027438),(541,1121517267924459716),(542,9150593932853944950837),(543,15053020595190753755202),(544,4543794603279810134361169745477672),(545,33551455035463848864268334),(546,564565947767651439914572292244),(547,68912572197726342016024649),(548,9150562407656553365557),(550,56631426015279),(551,74961592138863465278144584),(552,7969952807728293388328),(553,59380138156085),(555,123159530176599),(558,7969952762092520382505),(560,1153045214564786336),(562,122407650373614628820762655),(563,9445777926760680521892),(564,32946918338680239438708780),(565,64987179291709346206105745),(568,127008023060520),(569,66800826302577616448790664),(570,69825498636335),(571,1148519071593185332),(575,136904835670056),(576,117656267702325),(578,4686022487208381456452),(579,1148544912062988454),(581,15638241320),(582,15638257704),(583,136904768675880),(584,7969961822626411241512),(586,9150553444991277924392),(587,7637744768020833730696),(589,1148544910921973935),(591,972894629849727112),(592,1040432680804614184),(593,70126184003809830262341765),(594,972891882211819560),(597,9445881514498905399336),(600,139654620708917),(601,463924642588205063),(603,12396648917279309365264),(604,20937491104265316480301141441202470956),(605,10134634628),(607,65289632116567778966773893),(609,972878685320315012),(612,7969822190144691666984),(615,9445881510652964102334),(618,722987208302000453386596843557),(621,311992930234619802579892650028),(624,118780872937270045722378280),(625,7969961814928219414660),(629,968378385838432296),(633,69521204589672051368247480),(634,69824156344390),(636,7969961814928219414678),(639,990910679573217414),(641,9408875429215923265736),(642,8264843976389180170271),(643,846777893941313576),(644,262472607989688540922271571999),(645,139652338729013),(646,9445777913566272553133),(649,7969952819826344042629),(650,77077286114641469384605780),(651,8486475168534363537449),(653,495452590235639891),(654,88512699531280),(655,7969822188495692791953),(657,7248191524),(659,7969952807728964673686),(660,554662427453350380565204566068),(661,8597146621932096512134),(662,876630),(663,1639377341283475500),(665,139652204519508),(671,56826302378620841930293300),(679,972894624278814761),(680,1237124),(687,9408812373322373726356),(691,391858250309730311),(692,69521425955105633276846121),(693,52232909922324),(694,8449622214436684669076),(695,569519521424225362647801192489),(696,8523404686576300326964),(698,1013427024684040328),(699,121508518396059),(700,76775054659769705311027350),(701,70125999554385140944257157),(703,1040455223679312073),(704,117106914263080),(708,139651399213128),(709,67707815860250104652628008),(710,6789185535631103860788),(714,136903694819368),(716,7969898751339095310469),(719,10134519894),(722,8117540287062052216884),(725,1040449720617582632),(729,139648044269620),(730,16711852072),(731,9408668234492180348968),(733,8560118007651430891560),(744,117658213859389),(747,1031425479670136872),(749,77379554490087315240255695),(751,1008888236590424116),(752,2576128491969631116495301265309726),(753,990895282651799685),(754,2555846082063747991168796903096350),(763,127008962699471),(765,69219305198682468769243342),(777,9187478468785342161058),(779,972894631259349149),(788,104465953898548),(790,15436906723),(792,69825498636350),(794,103366442385460),(809,1013431426018943123),(811,1008892638194090080),(816,1040491),(817,1148541614467752086),(819,1148544913673625776),(820,127008962633926),(827,9445881521099062771887),(828,1153047412447191216),(830,53329870954516),(833,6174449684),(834,77078245336349749439611014),(835,463918595744276488),(839,9408875425917187055816),(846,9408852909568586064073),(847,4026900521),(850,569520428118590073068315631753),(852,123705862881296),(853,8523472967),(854,69824827506767),(855,125907840344228),(863,130307430383788),(867,13503588686185123004494),(868,1648386740299874350),(871,9408956494009484279928),(875,262470492037476332793326116884),(876,6510329947),(878,267427088340627182875866153004),(879,136900204724276),(884,828760199582089268),(886,8560320621249774919701),(897,101167016362044),(907,136904567431383),(908,6788856736019498213428),(909,17181909208),(911,1040450275608535175),(916,7969822200041235849268),(917,140203236565190),(918,123155436830816),(921,544753163228583965060530044981),(922,139654822838458),(925,140203236532443),(927,64382089098034530724585524),(931,7969898764533436031028),(938,118207835955252),(940,116556756082772),(951,7748326147773932134452),(953,53332622876701),(954,59379735519302),(955,1153061707238965410),(956,454914145604149268),(957,1751958533056086060),(958,2150158270771006118244577152737324),(959,123153825923159),(962,114903864606728),(964,7342632901535245418628),(965,3800470672084522532871),(969,74961813274564536514027593),(970,5192928278081047176273927941259398),(971,3099179116718851145732),(973,7969961814928219332660),(974,3318037),(975,3350805),(977,109961297297480),(978,122407650382625127550009410),(979,6788856733270719143988),(981,15369019444),(984,3252517),(985,74961886858864553395634249),(990,314468809981099630207420612652),(991,9408681751888803446946),(992,3350823),(995,1783483730447679532),(996,9371648620261259255829),(997,1819512527466643500),(998,1842030525603495980),(1000,17614096554156082120596519043035627536),(1001,14352044320389790793794),(1003,8264816954242063138868),(1004,136904834859108),(1005,17114325164),(1006,11141300276),(1007,6107603004),(1008,8302030245798761529416),(1009,5704810525),(1010,7379400237759766896661),(1011,3318085),(1014,3252551),(1016,680100174420918345),(1018,14942340130748496445506),(1019,495223167547742228941564715049),(1020,14610298737421724516418),(1021,628943061603883818725048492073),(1022,314473646016437503046470615084),(1026,3318097),(1027,2028404386586195586886435954900998),(1028,129757876101284),(1029,1841988741812600838),(1030,140204444524760),(1031,53332622827537),(1033,137454121795636),(1035,140204444549304),(1039,1026900988382969956),(1040,9445854485756329459869),(1046,1143994578694602878),(1049,963850593599782998),(1051,1008886589873487968),(1054,123709756710964),(1056,101166211055668),(1057,69823657410009289765077124),(1064,29140413947945),(1068,69826371133527),(1069,963852242866847796),(1071,1130504672546816052),(1072,8301958157414907936913),(1080,8523259935),(1081,8188108845),(1085,69521647351997886754103337),(1087,6788856729421622968349),(1100,1148538315932745878),(1102,14899929301),(1103,846777894947946533),(1104,1148541614735728785),(1105,54429382639636),(1106,1148536116775346377),(1107,12751913012),(1108,140202833797265),(1109,968391030222250120),(1116,17114800357),(1117,122060220809417),(1120,8117504253867792375965),(1122,9408879935014238273736),(1123,17614238560735380151424580822768017425),(1129,69218973125751839574630450),(1137,53332018634781),(1149,53332421566534),(1152,454900949786730537),(1154,127008694149255),(1156,2150098844208105591415719610859524),(1158,2150098844208105591415721020260358),(1159,16711983319),(1161,1153061709118496958),(1162,53332153065545),(1164,140754200109240),(1166,1117012568181407864),(1168,1116972980930379896),(1169,11879309343),(1170,6788973832909150150729),(1177,584377824689800799288105926788),(1185,454914143926263849),(1203,9150233644881137860649),(1207,118211794968668),(1211,88255311515560969450618884),(1213,876597),(1215,463922444504809545),(1219,8523595838),(1224,9371959419221404950654),(1226,463922444504735766),(1227,6510329933),(1229,1071984270166614182),(1230,1153061708313116883),(1231,950370033166598281),(1232,51682885394454),(1233,1130524467246309524),(1236,8523579452),(1237,1013428127551529110),(1239,60480052568134),(1241,119305065365576),(1242,119305065463880),(1244,139653010940109),(1246,9408852906269715611783),(1248,119303454752840),(1249,98531217821736868141146180),(1252,1153045214430568608),(1253,7933005284632488460420),(1255,1010191112280821755587106193452),(1256,572010485164662857),(1262,16711983317),(1264,262470492037476332793191841836),(1267,118209849376915),(1268,14905446626656480796713),(1269,101165136601139),(1270,828744798835220500),(1271,454903698095841285),(1272,1564720),(1273,105016045478050),(1274,51131451678741),(1275,12415565864),(1276,574473094970082794893888102536),(1278,119305065381960),(1279,7969952819276588228755),(1282,140200551743650),(1283,1031444175731146949),(1284,17114800341),(1285,572024229798355023),(1286,628941248031092350388593606804),(1290,9445746397715736666272),(1292,66498890031566697129222185),(1296,29140413816852),(1301,1116978478018658357),(1304,8523579445),(1305,7969822190145429897349),(1306,954842291477291049),(1307,17114800344),(1310,8560262144832491298952),(1312,53332152672285),(1313,414377898989232148),(1314,572010484829143110),(1315,69825498677335),(1316,7010591508200822218788),(1320,393245),(1321,7674624745370176069774),(1322,8523218975),(1324,1144050655263916085),(1326,15905800245),(1327,17114800353),(1330,9445746396616225054880),(1332,13825794191),(1333,463926291520200745),(1337,954848891433025589),(1340,8523710556),(1341,436895898602479645),(1342,116011228922022),(1343,1153045214430568605),(1344,6510329941),(1346,1153052362061512877),(1348,1148555905367113890),(1349,434224),(1350,454914145604223049),(1352,414377898519330836),(1353,127008694264015),(1357,7858979563676698828836),(1358,1040453574143320214),(1361,17181909205),(1364,53332488560657),(1368,6174695484),(1369,50583239688252),(1373,55617155207089475902169161),(1375,1002763471934474052088797610015),(1376,108307600261140),(1377,53331616145439),(1378,83019436843078),(1380,507933),(1382,117656267702335),(1384,8302007727800624390277),(1387,8188166197),(1388,62870636653085369849487502),(1389,50581561843732),(1391,40134926172177),(1393,137454121820307),(1395,8117526774611486638166),(1397,69821740081169),(1399,46732801359901),(1400,3557179428),(1401,56631627620431),(1402,69825498619957),(1405,8523210793),(1406,16712007893),(1409,436896998114246687),(1410,9371382886442767892550),(1411,56630687965263),(1414,127008023060627),(1415,4026867729),(1416,67626274054214),(1418,16712007895),(1420,1842030525804879918),(1421,116558367064148),(1422,884795),(1423,8560248631284561641617),(1428,47834460495901),(1429,1121523864994226360),(1431,136904298913976),(1433,17047216301),(1434,66497856833787026402869393),(1436,118761685827731),(1437,1117010915222388856),(1440,109413756452999),(1441,314470321470415540720478142508),(1443,55531444805705),(1446,972878685790273671),(1448,572013783632502857),(1450,1751958533391613983),(1451,9445746394417134690464),(1452,140204444295352),(1453,7969898764533436227717),(1454,17046528094),(1455,12818833502),(1459,10847149437785721085992),(1461,140202833797267),(1462,117107987824668),(1463,463918595878494230),(1468,9408852906269715513494),(1469,544758907138968237733129027716),(1473,139650796069038),(1476,59379332644893),(1481,9408852906269715611798),(1483,8523522077),(1487,463926292795432998),(1488,8523538463),(1491,1153045214564909201),(1493,97926681115946059326627910),(1499,8523726910),(1500,136349576364152),(1501,2751701009),(1503,109961632350269),(1505,6510329885),(1506,144296340892054186415794374466761719857218),(1507,9445804950009323200717),(1508,1148541615004549255),(1511,8523317279),(1512,3557163037),(1518,554003234219024457),(1519,9371972920119111884869),(1520,70125667436400930337128580),(1522,69823015288879),(1525,1148541614803321039),(1532,13429680096205456506924),(1533,14831853662),(1543,53332018757692),(1544,53332421550148),(1545,69825498669141),(1546,53332421550111),(1548,1116962534630105180),(1556,876604),(1559,6174507067),(1560,69827176046639),(1564,20251647521559262446026768),(1565,262470492148165809933201719312),(1568,52230829105175),(1570,67076719550524),(1571,22542538678277),(1572,753709),(1573,6778691661),(1574,753723),(1575,56631425687559),(1576,1144012173498171542),(1577,59380540940324),(1579,56631426293839),(1584,8523595835),(1585,26391030702085),(1587,8560257638483816398993),(1588,1148544913740849353),(1589,56631627014151),(1591,123314344747336099095494722),(1592,1564861),(1593,69827176439887),(1595,1040443),(1599,483359),(1601,1148555359436914878),(1607,486445391383535689),(1609,67707889651730002742575252),(1613,1153049061915754605),(1614,29140078370836),(1616,1819512527466668073),(1623,1148548762098712766),(1624,972895731106521223),(1625,9408884439714182652111),(1628,368681),(1629,56631627382820),(1631,1117012568382709880),(1636,140203236565158),(1640,564566552341255224669725327508),(1641,122408425186410819356295234),(1642,119688342092277903713206338),(1644,53332018831433),(1645,1121517267924459668),(1657,136903694819512),(1659,999917878962102407),(1662,8523726942),(1663,1148538315999994054),(1664,66498484090639526938181777),(1666,3154370577),(1667,123314344747336098625716290),(1670,454914145738465353),(1673,56631426162767),(1675,972885833756622981),(1676,67076383744045),(1677,7674638256168252850309),(1681,118207835963539),(1682,1148544913740734662),(1683,1076486768202145926),(1686,14966317118),(1687,53332622778385),(1697,122060287959250),(1701,53332488675359),(1703,51133398310982),(1706,9408852909568585629841),(1707,4161183792),(1714,53332153073695),(1715,2211045119104011747347490360803356),(1717,140204444524728),(1720,972895731307823254),(1724,1126026365982359730),(1725,1121523864994128056),(1728,9445795942809799827632),(1730,6510305367),(1736,4161085457),(1738,6510256195),(1740,5030592243528567713122289257185425),(1741,2150190453584401461496005454520324),(1744,9445746397716005183689),(1746,1153061709118496990),(1747,69825498636355),(1748,507957),(1749,75321446023236),(1750,123709958054086),(1755,495452590436966473),(1757,8560302678878136598664),(1762,972895731106570390),(1763,495452590638293065),(1765,972894631594926228),(1766,9408879927867479834831),(1772,14610298739071461736514),(1779,1819512527600959529),(1781,14314894102872073764880),(1783,1130525566757953671),(1784,8302007727800892760212),(1793,1013428677844263047),(1797,14832099388),(1799,34088887328785),(1803,7248511029),(1805,1144032512986611838),(1807,7563957791726800871560),(1810,9150634525732254580777),(1811,1564732),(1813,97867676172351),(1814,1564725),(1817,569519521424225367597751271558),(1820,999919528296767638),(1823,986407080079573087),(1835,4161183773),(1838,9445746397714998100125),(1843,2576128491667288936085707345477676),(1845,119311306784854),(1847,136903760986196),(1848,1116979029250982008),(1849,1144037465621504206),(1850,262463237744553761983627837444),(1857,8781695141205238923414),(1858,454896551270432809),(1860,32038674249289998237229062),(1863,122060287959187),(1867,7933005263191206428817),(1869,9408965508355497230498),(1873,414377898989232157),(1874,46733271146525),(1879,120960574890117),(1885,454892702644117512),(1893,8560194581487600410695),(1906,972895729361354888),(1912,7248502869),(1915,7248240693),(1920,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752893 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27420284a1084d 0x24ec0bd892b1382 0xc9c28c88b70006 0x2a2c2c0845682f7) (w 0x16dc105813f004a 0x1dfc4b088b7045a 0x1efc4b0422d8562 0x22dc214822d0efe)) (q (w 0x27da116c17b0592 0x5ec158822d1516 0x2dbc620897e82f7 0x1aec5448684845b) (w 0x83c10888090e56 0x222c11689591992 0x1dfc4b08519116e 0x2562108c1551256))) (q (q (w 0xc344458cc9045a 0x842121c77f12c2 0xb5c20e421186b6 0x148c12782bb08c6) (w 0x24ac1218211039a 0xd6c0f6862f02aa 0x1ad473a42439276 0x159c15d82d50766)) (q (w 0x3a1448083351382 0x256c485854f03aa 0x109e49d835b03da 0x9a415c8a051491) (w 0xaec1688463083a 0x115e1ad8af1049e 0x20244ac822d1115 0x22dc3588457039a)))) (q (q (q (w 0xd6c0f6877f12c2 0x5ec4ab81551256 0x8b4404895888af 0x8443ed888b0d76) (w 0x24ac22b8523039a 0x109c4ab81550486 0xd6c0bd877f12c2 0xf9c5d542119276)) (q (w 0x1f9c49589591a26 0x208c0aa88090fea 0x7344ab86b108c6 0x3a1456b87430a5e) (w 0x1bf42728af110a2 0x24ec10887010df2 0xd6c0bd895b1216 0x1cb402442118006))) (q (q (w 0x84408083230f56 0x1f9c4ca83b88487 0x328401386b30972 0x7dc6298cbb0572) (w 0x73409b8393071a 0x12463f84230dd2 0x222c19182db02b2 0x7b43bf895b1216)) (q (w 0xee64ab80031276 0x90c108810102f6 0x19fc208892a87cf 0x1894339866d07b6) (w 0xcc01481fd0c7a 0x452014c1d7188e 0x3284115879d09ce 0x4dc1c98a050392))))) (q (q (q (q (w 0x31fc21186e90936 0x222c19182db0fae 0xf9c4ac86cb0052 0x844001824312ae) (w 0x25844ad88b70202 0x2ac2014c17b0efe 0x126c0e4822b1536 0x255c1dc89590d96)) (q (w 0x4fc502883703e6 0x1ba40e681370286 0xb6c0ac80490846 0x1dfc4b088b70646) (w 0xc49d85df02f6 0x754231841c8067 0x32741738adb0182 0xa4019835b05f2))) (q (q (w 0x1d02014c1ed02f6 0xc4412040338dee 0x23e105808f022b 0x16520bdc331102d) (w 0x11341bf41d78aaa 0x2d0c3a889af19fa 0x18ea0f6c7230c4e 0x22620ecc6b503b2)) (q (w 0x13bc45d81470806 0x78c11e41f38be2 0x1b4c10484168423 0x2ce40ce8e8e8457) (w 0x2540b38395004a 0x9dc11741678116 0x1aec16486f4833b 0x13042ed42438916)))) (q (q (q (w 0x122c0c8864e86ff 0x17b44de8e32872b 0xf0c0f985b88773 0x2741fb89cb1b76) (w 0x134c2a18405094a 0xe521e1c1b316d6 0x2f1a1caca070d72 0x2a1415043e78cea)) (q (w 0x3892150c6cb06da 0x130436886f3060a 0x169c2f4861e860b 0x109e2608018882f) (w 0x113626686bd0de1 0x2d5c0d781f90031 0x25401241af8a76 0xa140bb44578116))) (q (q (w 0x7941d2427f84fe 0xb8c22b43118622 0x395c4f58a20898f 0x4fc08c804889cb) (w 0x27dc39484c88a47 0x4a41d244c985b6 0x27dc29180490fba 0x82c043823a874b)) (q (w 0x82c0a58840810f 0xa44a4414b93ee 0x15ce0a383a48aab 0x160663f837701a1) (w 0xcbc2cacda905ae 0x13ec01b45b9910e 0x349c2984037820e 0x1d843b187071bde)))))) (q (q (q (q (q (w 0xd6c2c982f48a63 0x163443645dd800e 0xd0c0ee807b03c6 0x27dc38c89f7005a) (w 0x24bc05a88848bbf 0x6c426140b5800e 0x21242b085d10132 0x141c05a8aa90bbe)) (q (w 0x180c160834b06c2 0x17744fb859306de 0xc29680070e26 0x53c0a684c8816b) (w 0xc9c2eb83a50a46 0x221c63f80d0829b 0x2a2c197838d0526 0xd6c4818941124e))) (q (q (w 0xc9c0a385b704d2 0x3d417a414f915e 0x15ca160c9030866 0x1b720a7c0b5029e) (w 0x7fc47d832108d2 0xf8416b832f122a 0x2aea17ac9031282 0x53416d893d048a)) (q (w 0x53c49c82f513ee 0x2d4493893f0e92 0x1dc05e805c816b 0x1b44ab8c6b07ca) (w 0x5dc42582e90916 0x115c0f284150192 0xb8c0fe802505e6 0xc6418e84eb05a2)))) (q (q (q (w 0x9a44ad890b06e2 0xc9c0a385b70592 0xc4a4838d116e 0x1761f1886b06b6) (w 0x78c43f858d10d5 0x5341a181dd12ae 0x252402e89f7116e 0x24ec49589590006)) (q (w 0xc9c772405d816a 0x27e4fb809e816b 0x6205ec5b10031 0x140c1bf81b3142a) (w 0x3262f6876b0a8e 0xdfc3878b410805 0x151c19381791b5a 0x53e02e85ed0ed6))) (q (q (w 0x1343b0872f079d 0x397471682f58ed6 0x23021d2c1b30ed6 0xf142db824307ae) (w 0x6a426685b10166 0xb43b58327074a 0xc0a783e306fa 0x1e9c43643a580ba)) (q (w 0x8641c68361177e 0x13341f7858308da 0xdc41dc80190e16 0x27dc064853106fe) (w 0xe943b585470a06 0x1e1210cc05d0bda 0x217c4bb86770056 0x73409287b10b1a))))) (q (q (q (q (w 0x96c358837d1bb2 0x323c43f87a71976 0x27c4a583af0c4e 0x253c459876b13ee) (w 0x10c44948003120e 0x17400183a50432 0x174c2ec832080bb 0x24f43138abb0756)) (q (w 0x240c3a482db029a 0x4ec113414d864e 0xc40fe829b071e 0x2bc41798db70cba) (w 0x8b438086fd09ce 0xc9c443814d06b6 0xf8448189410e92 0x249c49f814f1272))) (q (q (w 0x1aec499403180ba 0x45c220819680bb 0x56c0f3831113f2 0x16dc13c84050592) (w 0xc9c0a380b50abe 0xc42a5809d005a 0xfc40f981968277 0x3684252846d07ee)) (q (w 0x134c202876b1b76 0x2742a185ed005a 0xf0a09dc0310276 0x150c26986210bb6) (w 0x5362f6876b1b42 0x53e060841d05cd 0x4ec00185dd1291 0x79e0d9837c82b7)))) (q (q (q (w 0x2741938b5b0985 0x79a0f9c55b0366 0x27425280f107c6 0x1dac20284d30ab6) (w 0x3c609d815b0062 0x1df20adcb1b0b6d 0x1b6463f838d160e 0x35944cb82d71516)) (q (w 0x240c4a08887048a 0x24e449f835b1276 0x3c6078813b03cf 0xa1423786450d7d) (w 0x2f4415886f502ee 0x134c202876b1b76 0x156c19381f306fa 0x3c409d8031013a))) (q (q (w 0x8660f185ba81e3 0x31241d38ecb09b5 0x164c1578c4d0c12 0x27c4a5862718ae) (w 0x3c43a4809d13ee 0x10144a4894f129a 0x89e01880030276 0x2e016819d0015)) (q (w 0xc40a6c02d0299 0x16a41478018833b 0x36842a1802d0b62 0x89a12dc5ed0ed6) (w 0x17445c4419d833a 0x30c215428f86fa 0x1014269876b1b76 0x156c04e809f1296))))))) (q (q (q (q (q (q (w 0x89c0ce894d0006 0x27e07880310006 0x22bc0f181e902b5 0x27cc11d40c393ee) (w 0x10cc301415b862a 0x67649c893b048a 0x1dac2ad82ad0949 0x16340e4819d09a6)) (q (w 0x5dc0a182c5086e 0x27dc10c80c30b6e 0x27c45780f1013a 0xc601884050276) (w 0xe0422b84290941 0xc9c7418317027e 0x1b2c246820d1336 0xc4061c02d013f))) (q (q (w 0x4ee266801881e3 0x369438282a11966 0x67639d876b0bda 0x9f40d482c90899) (w 0x83433687050eba 0x8663b5848d0d96 0xe0450284290421 0xb6c4fb820d062e)) (q (w 0x27a41c64211891a 0x41c15a42278722 0xc7c155821284fb 0x3402037c06f0eca) (w 0x1b448442a18362 0xd4c3938c4480db 0x51c4f883188557 0xe8a156c2db0646)))) (q (q (q (w 0x157c7478cf70252 0xad62a583231a86 0x2e4c5bc870700dd 0x227c10f406f8bda) (w 0xc5c0a181fd10b6 0xb1616d83230c52 0xfa2173c32f01a1 0x9c37c84e7007e)) (q (w 0x2c6c1dd85210a4a 0x1fd2013c941026e 0xc4660a8cd91586 0xdfe49581bf12ad) (w 0xdbc5408365157d 0xe4c1af87cb1b2a 0x14b41b98377071f 0x103413a43a58a32))) (q (q (w 0x88c6088ef10056 0x11f414b85e5043e 0x31241b7860304aa 0x1d246ca8c4d0c12) (w 0x1464296859301e2 0x14b41c7402b874a 0x164c1b983771a96 0x87c0018888843f)) (q (w 0xab44a4402b8056 0xae545802b0006 0x107210fc147114d 0x2fe4607427588be) (w 0x167420e42978b26 0x5e21c7c7430e82 0x1dac2f687610e0e 0xb12015c3710056))))) (q (q (q (q (w 0xdc41c9834b06b6 0xe4401580f10006 0xb1603c836a8057 0xaac2298275181d) (w 0x11ac633427586b6 0xf7c20842ab828e 0xaec2318469043a 0xae458e8c4d0102)) (q (w 0x2061ad87df000e 0xe3c03686f70965 0xae415980810f8e 0x1b61ad8035000e) (w 0xaaa040c59d029d 0x1b4495868b09ae 0x9d44ac884b10d6 0xacc15f862f07c6))) (q (q (w 0xc4411342758572 0xb413a4227800e 0x3c401580030a5a 0x12dc25489ce84eb) (w 0x1f34402836f0c12 0x36542c98c4d0f96 0x20e00180828557 0x7c4435834b0519)) (q (w 0x2814564838d0d76 0xaac425808306e2 0xafc15982b904ea 0xac15880f1005a) (w 0x20e31780030a5a 0x12da13ac353185d 0x312c02a8ca1100a 0x1561558c4d0282)))) (q (q (q (w 0xc29685931b2a 0xa3615c82b3057e 0x250c155c4fb05f1 0x255c1ad887b03aa) (w 0x1f740af821286df 0x51c09283230362 0xdc41c18ac910d6 0xa34425836f043e)) (q (w 0x20c01580f1057e 0xae42c980548107 0x252448382bf0566 0x3c4001852d0106) (w 0xa3407840558056 0x1e40c740838056 0x41c3768411043a 0x1e40408ada80f3))) (q (q (w 0xdfc1ed835b006a 0x18bc33a872b0022 0xae4159895b1216 0x250c1558900806b) (w 0x2cd203cc35b03aa 0xd0c09281b106d2 0x1e42b8408183ba 0x1d24015803512ae)) (q (w 0xc041894900aa 0x16a405e403581e2 0x323c7128c9a80ab 0x2112041c62f0812) (w 0x213a05ec0351152 0xafc05e806d1152 0x2f607880350056 0x96c43686bb0799)))))) (q (q (q (q (q (w 0xb41f182eb017a 0x14b43b5802b0562 0xd400580350006 0x3c403c800a817b) (w 0x5e203cc0bd006a 0x17b43b586cb133a 0x47203cc079006a 0x1c4c041894b00da)) (q (w 0x6a2036c94f0562 0x2724230809b08e6 0xac40db806d1252 0xeb426c876b0006) (w 0x10c401580f1057e 0xc22036c03500f2 0x312c1d789e100ea 0xa3c7788b1d036a))) (q (q (w 0x19d4358828b1296 0x199c1b686f11252 0x1dac158806d0d96 0x241c4a782b90566) (w 0x1e41d684d90006 0xd401580f1057e 0xb5c14982e68057 0xd61c683730726)) (q (w 0x240c4a085b9043d 0x31fc173406d8056 0x9a444382b300f3 0x1b41b88a050722) (w 0x24ec4818941005a 0x19a036c0f10056 0x249c15a807106b6 0xb04016814700da)))) (q (q (q (w 0x19e01580f11276 0x278420e803318ad 0x87c4f0835b15e6 0xce1b2837106ee) (w 0xe34423835b0101 0x250401680331b22 0x31fc01582c11206 0x265c2c180f11972)) (q (w 0x19c2de88870c06 0xce015893f1276 0x9a033c02b03ce 0x24ec1918629048a) (w 0x24e449f837100ce 0x3662036c02b0066 0x4940d88245004e 0x24e449d87130646))) (q (q (w 0x364442380670056 0x24fc49d82c100da 0x9e01580f10066 0x221c019c37301a1) (w 0x31a43a189270b2e 0xacc6418caf0e42 0xb5c1c6839306e2 0xd6c36589031282)) (q (w 0xac078893b004e 0xacc03c892680cf 0xab415a8269110e 0xb449c80670686) (w 0x3c449d89031282 0x75414440678056 0x14244cb841d00db 0x221c1228ad706e6))))) (q (q (q (q (w 0xacc1b88c830e42 0x250416b8a8b071a 0x9c1ad80671206 0x1c601580f11276) (w 0xa0c6c882dd0345 0x7246418e9b06e2 0x49424d858d06d2 0x221c6a585830646)) (q (w 0x3c449d86cb005a 0x19c03882db0056 0xac49d80270582 0x1bbc358833480cf) (w 0x249c0df867f127a 0x13441bb82b105ce 0x6416b838d0726 0x221c2f985f118fe))) (q (q (w 0x9c36589031282 0x24ec1ad8b0f108e 0x14ba038c02b01e2 0x1b440e847b1622) (w 0x31fc2848b5513c2 0xd6c1fc89970c0e 0xe341c982b3110e 0x16f4481894105ae)) (q (w 0x24e401580f106b6 0xac033893b00e2 0xab40408a3480e3 0x3c4015802d1272) (w 0x178c1d48d9880f3 0xda446388470362 0xc8c00d81250936 0x2504016871318fe)))) (q (q (q (w 0x1e428c82db1206 0x32e4443802b1276 0x181c4cb85830b0e 0x19c2de80710c06) (w 0x9c49d80f10582 0x22a4423401b8056 0x3c400d802b161e 0x2ac4116402786b6)) (q (w 0x2e9c6aa89c10b06 0x6c3b585fd036e 0xac0788b0f108e 0x5ac534831c80cf) (w 0x387c0c683c501c2 0x13640c380b3015e 0x6940174071836e 0x24f2017c99503c2))) (q (q (w 0xbc493806d0cf2 0xdc4174807110ce 0xb5c545838d0562 0x2c3c4238941005a) (w 0x17a41e7845506b6 0x1dac03385bd0bde 0x24e41ad80f10036 0x24fc01388870056)) (q (w 0x6c00580278056 0x6cc72e82f4805f 0x2c3c6c880f506e2 0x3c400d876b0056) (w 0xc1472e83ce80e3 0x355423080f50b52 0x3c438981b700ce 0x24e449f801b0ed6)))))))) (q (q (q (q (q (q (q (w 0x1c442382cb0056 0x1ddc01788870056 0xac016801b0ed6 0xc8c1c38628805f) (w 0x294407a83710166 0xb415f8b0f1b22 0x614153836880cf 0x49443082a1067a)) (q (w 0x29a468d40718b62 0xac431483171636 0x3d4564839306e2 0xc8c0db807110ce) (w 0x19c42382db005a 0x17a41e78067899a 0x9c01785ef0bda 0x9e078801b0056))) (q (q (w 0xb2c3908a5d0de1 0xbe36587771b4a 0xba42b38e570f2d 0x1f41d9870105aa) (w 0x3a144a182150d6a 0x75419a806d1202 0x24e422a83e7127a 0x16f42f785ed0032)) (q (w 0x2c3c42384d9005e 0x3c43b5894106b6 0x221c39d86cb0ca2 0xac016801b004e) (w 0x13640628400805f 0xe4442380f50562 0x1d8c1b88d91071a 0x9c36580f10ed6)))) (q (q (q (w 0x62038c02b0036 0xbc03885ef00ce 0x6c01580270e76 0x1f9c5d5401b81e2) (w 0x150419384f2804f 0x14d445589ca8057 0xc9c0a3809d0676 0xe2017c53d09d2)) (q (w 0x19e432803986c2 0x9c44e589ff032d 0xb4452853d0a26 0x9242348ef680e3) (w 0x20644e801a80f3 0x20e016848d0339 0x21b205ec54f1259 0x5541df40c58a9e))) (q (q (w 0x1fa2068c92b0a7a 0xddc17f40e18f3e 0x1fd465083930722 0xd9463f8ac3087e) (w 0x4ac01240f1865e 0xb5c1bb8c3881eb 0x16541c6839318fe 0x12a43e8410786b6)) (q (w 0xb5c30386d90526 0x22041ad838d0726 0x17cc2f8801908aa 0x16f469785190a5a) (w 0x34bc083415f8102 0x16f40af801908aa 0x14b404085f30be2 0x14542c541078a32))))) (q (q (q (q (w 0x6c27b85190a82 0x41e08380810bda 0x13a42a0812d1b95 0x72409a802482bf) (w 0x1d5c314822b0292 0x84431688130eb6 0x13a41ca89f70296 0x2042f985f10032)) (q (w 0x41e016801b020e 0x2074063835b1bcd 0x11544bd87d30fea 0x1c2f985f10032) (w 0x180c2c386070952 0x57c04085bd020e 0x2042f985f10032 0x4046e5416b8036))) (q (q (w 0xddc15c845d029e 0x13a41ad838d0726 0x57c2a0888b08aa 0x6c2f985f10032) (w 0x2042f6816b020e 0x5ae5aa8dea820f 0x5e6202809d1479 0x6c1c683710055)) (q (w 0x5e4016835b013e 0x17cc2f880190a82 0x2f204fc01b0102 0x219205ec1270796) (w 0x642de80bd1786 0x41c04085f30be2 0x31205ec01b0a82 0x185c0aa85bd1786)))) (q (q (q (w 0x17c400c8541017a 0x27c00d80810be6 0x17c400c801b02be 0x5e204fc0810be6) (w 0x41c04f892b0a7a 0x17cc2f880190bda 0x34205ec01b0102 0x17b404f801b020e)) (q (w 0xb7a05ec0bd0102 0x24ac29e80bd0a52 0x17b42f98107013e 0x21da040c01b0102) (w 0x251a04fc94711c6 0x48c41640bd8406 0xc3c58c40c5822e 0x107c780838d0722))) (q (q (w 0x29ec3808a2081a3 0x196c0e688a2820f 0x12840628973010e 0x178c70d832702da) (w 0xa5414880990362 0x34141c888550562 0x1b5c21c834b06ee 0x57e04089790fea)) (q (w 0x160c2c88c6f006e 0x61604089790c12 0x8341d089e708ad 0x17340c2418d891a) (w 0x20444b86090aca 0x63e193816c830b 0x1fe4087804f018a 0x386c44b89790b86)))))) (q (q (q (q (q (w 0x6c416680e50156 0x12a42ff88550132 0x2040c284a7096a 0x4040c7418599b2) (w 0x2ac70d889702be 0x2640d882cd01ca 0x12a42c1858510aa 0x181c30184a7096a)) (q (w 0x2044a38cd9030a 0x1bec15240ab800e 0xebc1c882b700e6 0x3c041a684390762) (w 0x34420f86d71386 0x3364609843f006e 0x1ec43f680378c12 0x1c28c8cd519a6))) (q (q (w 0x1ce33085cb19b2 0x1de420f81df1521 0xc9c0a3816c81a3 0x20ea0afc51d01cb) (w 0x344080815f0132 0x1ec425a85cf030e 0x336466a810f0002 0x1c03985ff0b96)) (q (w 0x1e2a039c0ab0cc2 0x1bec37f86c707ca 0x1427d826b05e2 0x1ef41ab841f0726) (w 0x1fd4417843f0c06 0x336460986070952 0x1cc0afcb5d000b 0xf6405580070102)))) (q (q (q (w 0xf72039c0070156 0x24dc49880ab91fe 0x27a039c0730102 0x1ed401b41858102) (w 0x1fb42e085cb0fea 0xde66c800719aa 0x1474080809901c9 0x173c47180d11072)) (q (w 0x42e087f50f6a 0x172c66c8cd5021e 0xdc25a85ff000e 0x14b403981850a32) (w 0x1c0c2815f0a32 0x251a01bc0730102 0x1cc01b808114e6 0x21943f28106806f))) (q (q (w 0xde0398037124e 0x2782039c7fb126d 0x104c2b58483053a 0x35c177834d06ae) (w 0x1fc25a8d2f19b2 0xafc5878d9115be 0x328421c839281a3 0x89c188837706e6)) (q (w 0x20428c852d112e 0x31ba06bc037000e 0x39600285cb068e 0x41e2e084af0835) (w 0x43e20782c50825 0x35c05480d11075 0xdc28c852d000e 0x39629680e481a3))))) (q (q (q (q (w 0xe8c11081cd0121 0xdac205804f00b6 0xbf426e84fd074e 0x41c08783db0a72) (w 0xb40a385bd0b82 0x39413e89d1000a 0x14b401b800701a2 0x24da002c0d70a32)) (q (w 0x14b400280810156 0x2a442b40058a32 0x14b400388e300b7 0x204002809f0a32) (w 0x2144742841c800b 0x1f9c1de84848123 0x3a1441181d308d2 0x3bdc1a980c70576))) (q (q (w 0x165c391824905a6 0x7ac6bd409f8b0e 0xb40c640ab88fe 0x14640938ae681a3) (w 0x166c4a284e910ea 0x225206bc5830b26 0x2cec6b840e590e2 0x14f45e7897d00e2)) (q (w 0x1c629e8131112a 0x41e19881eb1655 0x251c087c1eb02f5 0x4c606b8593020e) (w 0x4c44388107110d 0x36a206bc59301ae 0xd6c34f81078b02 0x2472098c91f12ea)))) (q (q (q (w 0x225207cc5f701f2 0x21d403889350262 0x21ba038c35b128a 0x49c4364131824e) (w 0x6544388b6c82bf 0x4c4535815f101a 0xec21d8cdb074e 0x165c0388e6f05da)) (q (w 0x160c28c85930b36 0x2bac429407181ae 0x4c60d88e9681af 0x51c2a6832b09f1) (w 0x1a241958b2a82bf 0x6362a6871a830b 0x63e3b683ff01a5 0x1db441081958276))) (q (q (w 0x29ac4b5419d8046 0x212c1ad8b0e834b 0x123a0afc15f0362 0x1c40af81b58662) (w 0x57c2c1819c82bf 0x6762d0886a82bf 0x17b430c80d90329 0x255a06cc5450ed2)) (q (w 0xec4ac8a6b030a 0x24ec21d85b5074e 0xdec5518886830b 0x6141ad876d071a) (w 0xe9c50381a4832b 0x184c21d85eb0bce 0xec0ca894712e6 0x3b4016818501b2))))))) (q (q (q (q (q (q (w 0x2f3c21a4185830a 0xd6c26685a10c46 0x8c3b6818f0032 0x8e0ce854d0b06) (w 0x36401185a110ed 0x57c0c28583033a 0x394011c0710b06 0x17b45e7897c81b3)) (q (w 0x25f20afc35b112a 0x186c3b584d901ae 0x6cc44a815f0c3a 0x1cec34740d78a8e) (w 0x2fac26984cd0032 0x151c06c897d07de 0x160c038802312be 0x1c62c989468047))) (q (q (w 0x3662f385eb0bf5 0x6164be80231831 0x62071c02301c5 0x63e2a189ab017e) (w 0x2a220cac02d04cd 0xb41b4419d805a 0x6fe0168be0834b 0x1cfa0e9c02d0745)) (q (w 0xb40cb41df805a 0x79e0168842832f 0x1632101c02d1d35 0xb45bd4211805a) (w 0x3ce01680f28427 0x27ca10ac02d133d 0xb43bb421d805a 0x89e01687888443)))) (q (q (q (w 0x11aa115c02d058d 0xb413b4245805a 0x81e01682068493 0x272a11bc02d046d) (w 0xb41e24267805a 0x72601681c884d7 0x5a138c02d070d 0xb41a14017805a)) (q (w 0x56e016815a84ef 0x16da10cc02d0431 0xb43df427d805a 0xb6016802e8507) (w 0x28c2017c9a912f9 0xd644d442898046 0xa3616580de8517 0x115a079c0f30049))) (q (q (w 0x404649428f8236 0x4ae09584188523 0x3ca14ac5f3089d 0x39ac13280f90256) (w 0x19f2079c4e90a32 0x28ac4be868f0522 0x21d428c84e91cd6 0x43407140f992be)) (q (w 0x38e43a80f9128a 0xbe0118663005d 0x38c068c32701a1 0x4364a1896881f3) (w 0x21d41ac802301e6 0x2512071c0f901c6 0x21d407180f987c6 0x21d41ac802e81c7))))) (q (q (q (q (w 0x21d407c814701c6 0x1abc04b81f4805f 0x25ba071c68b0782 0x257c43a80f90046) (w 0x15e4385819281f3 0xfd42a5814703b6 0x1c2c65f81c68257 0x64e692848719fe)) (q (w 0x21d4011828b12f9 0xdc4387806e838f 0xafc1c481471176 0x22a40a6885306b6) (w 0x742a581c70bda 0x248200ec02f01f2 0x745868905066e 0xbc2a580f909a6))) (q (q (w 0x5c408b8456803b 0x13c4103402f82ea 0x125c48e406f8732 0x1ac0568e1f1132) (w 0x2aa442980990362 0x51c193827d0592 0x61449a801d0046 0x93c0e7829680d7)) (q (w 0x2254188835b1046 0x15044a2806b0892 0x25d448f80230a32 0x6c4037406b926a) (w 0x2aa40808853028e 0x8c49a806b0d06 0x1292035c95f003a 0x3e62a584bd07e2)))) (q (q (q (w 0x25a20a6c4950039 0x109434583a714d6 0x152c25e83f10856 0x214c04d82450af2) (w 0x25f40a3889515d6 0x1ac0a6854b003a 0xf04086418592e2 0x2c3c429410d86b6)) (q (w 0x152c011810d0136 0x9e448e410d86b6 0x4340a381c7852a 0x10242a5814d030a) (w 0x151c701406b80d6 0x25f444e80c8821b 0x74035815f0512 0x536144897c8193))) (q (q (w 0x7403580c904b6 0x25f46e6844480d7 0x150427480f310e2 0x2254035801d024e) (w 0x19d419489448193 0x3244a2843d12d2 0x532064c95f00d6 0x20e064806b0106)) (q (w 0x20c06b8a930665 0x76035801d0192 0x20e00e812b00d5 0x19fc1fa854b0325) (w 0x24142bd89208193 0x19fc06480830afe 0x742a58b0d07ea 0xc3c111401d80d6)))))) (q (q (q (q (q (w 0x674101406b8402 0x3262d680188107 0x35e44e85eb01b2 0x334206cc2450a69) (w 0x39cc11840f39b8a 0x22746e280131372 0x153401d84e903a2 0x17f40a6c90f028e)) (q (w 0x51c195851e82bf 0x2aa408087c910aa 0x28c449b89470d06 0x3ca0afc54d02be) (w 0x6bc088815302ba 0x153406987170eda 0x1ca069c14d09d2 0x28c44a389610e2e))) (q (q (w 0xec0af81b501a6 0x34e3b3818c80e7 0x1a5458a407380e6 0x76011801d00e6) (w 0xe4c25782b9020d 0x8e1ad88951aca 0x1c8c4d48d670e81 0x3ce397891c80e7)) (q (w 0x24397830d0ec1 0xff4142827f123a 0xb241218d810a1a 0x1dac11084d3080a) (w 0x41e12589528013 0x452088c3270375 0x1234106831b098e 0x46c07a414d864e)))) (q (q (q (w 0x254c520889481eb 0x34bc49a4153803a 0x744a988950b92 0x264562816c82bb) (w 0x17240ae88530362 0xc9c4b8889507c2 0x254c49a84b10186 0x54c43a8127003a)) (q (w 0x24d44ba891f0046 0x2512011c01d12a6 0x254c0118153876e 0x23c07a4023803a) (w 0x128c5dc815d82e6 0x2740618327080a 0x8c2ab84b1003a 0x2842958b1e82bf))) (q (q (w 0x155c75783c70126 0x11744b4409389ae 0x155c1ad815f02aa 0x744a981530046) (w 0x9642bb85108047 0x115a050c97d04fa 0xbc24f8153827e 0x73417b415f8366)) (q (w 0xc6c16482d10476 0x3d410584b104fa 0x21d41ac81730202 0x154c193849f0366) (w 0x1d820c2c02312be 0x8ec18a804d01e6 0x1b3c11082c903ca 0x8d45d0897d0ed6))))) (q (q (q (q (w 0x744a981851772 0x8c4af8895064e 0x6cc5d080a081e7 0x4fc17180ff02e2) (w 0x3cc22b811b09da 0x744a98553112a 0x286193802312be 0x45411d848b0f25)) (q (w 0x6cc0b68e710416 0x9f41648b2910ea 0x5344b880e512fa 0x2514193802312be) (w 0x744a989350142 0x25f4061835c81e7 0x3cc09b88951742 0x254c49a80a1128a))) (q (q (w 0x119c02e40f3803a 0xccc05b891c80bb 0x33c02e83d707fa 0x8a459488751ce2) (w 0x9f4119831b0592 0xb8c072897d0ed6 0x115c0458095027e 0x254c050894501e6)) (q (w 0xc9c011895f003a 0xc7459981fa80bb 0x55407a820b073e 0x21d44be8b97128a) (w 0xc9c68b817303e6 0x257c04e855b1b76 0x22e02e84050046 0x9f404782c90f29)))) (q (q (q (w 0x740a6808b0ed6 0x134c2528405064e 0x8c4af805d0ab6 0x25f402684068117) (w 0x9045cb820d062a 0x50c1e3804b128a 0x129443a808b1772 0x27420281f31b76)) (q (w 0xc9c02e855b09a6 0x12e011895f003a 0x1bcc33a8a8d12d1 0x744a984df0d9a) (w 0x17c065405d860a 0x97c13d80ad15b2 0x12a023c1a3008e 0x2512045c875049a))) (q (q (w 0x1b3c5d3408f9652 0x6dc3b5855303f2 0x254c0458853011e 0x296443a802312be) (w 0x81c288408b803a 0x112c00a8271023e 0x154c27b81b3030e 0x25c200ac1270342)) (q (w 0x129c48e873b0d0e 0x4f43b5861f1cba 0x25a446287b2811f 0x154c4a284df1d76) (w 0x16f436784cd0c46 0x254c03f82bf011e 0x1dac00e89350096 0x22c0d984b1027a))))))))) (q (q (q (q (q (q (q (q (w 0xa0a047c02312be 0x374165822b14d2 0x39c40b2816300be 0xfb448e80af008e) (w 0x23c42984d91142 0x12c43b581b3027a 0x23e011895f0116 0xdc41ad8e0f0095)) (q (w 0x23c19984b1009a 0x286011895f0116 0x28442982cb00b9 0x251436784c10442) (w 0x160c2d785b10666 0x22c258876b011e 0x12c011895f126a 0x29fc1da84608097))) (q (q (w 0x1dac045805d8366 0x8c4af804b0962 0x12e55180408047 0x127a006c00d12d5) (w 0x2232045c1b70132 0x171c4ca408f82aa 0x28626880188133 0x1f6a056c1091219)) (q (w 0x2de02686d1150a 0x8c02085b50045 0x7404c800e81cb 0x3ce438888e8133) (w 0x149a07fc0230076 0x4dc42b851d0656 0x156443880991786 0x171c02080ff1a5e)))) (q (q (q (w 0x26600e800f0046 0x25aa07fc5ff1789 0xd6c57e868908ba 0x39404c89470ab2) (w 0x171419040998046 0x1d9c025411b8b7e 0x24b204cc0230132 0x117457e86890d2a)) (q (w 0x2644d9802306b6 0x266011804101ca 0x1554011876d0095 0x258a025c01d0132) (w 0x8c01d87d90652 0x3c2c984df151a 0x2c1204cc04b003a 0x12c26f809907c2))) (q (q (w 0x8a072c01d001e 0x2c0c44680e51172 0x164c546809907c2 0x74007804b09be) (w 0x2084532813a8133 0x14ba072c55d0eda 0x155209bc723193a 0x8c00e80990626)) (q (w 0x18742f480e48133 0x1540d9855d0eda 0x24b202ac1b30272 0x24da072cb591ad6) (w 0x26401189a9001a 0x36025859306b6 0x8c006832b01c9 0x7400780290132))))) (q (q (q (q (w 0x3c02580290282 0x2642c4400d803a 0x246200ec01d001e 0x1db400e80e58656) (w 0x15200ec023001a 0x24b202ac55d0eda 0xd6c07680990fee 0x1542ae880d0096)) (q (w 0x394011800d003a 0x36011800d0eda 0x760068005128d 0x8e32c80a30cb5) (w 0x37c2025c209062d 0x2eda02ac53b09d2 0x9cc5a189e1053e 0xf8401e8b5109ea))) (q (q (w 0x144aa40998182 0x3400d894712c2 0x396483825c8147 0x4ee4b980811299) (w 0x4f6351885912b5 0x225a0a0cda71215 0x25820b1c8890102 0x109a0b2c9490102)) (q (w 0x31dc4f04185899a 0x6363918a0b0b0e 0x1ca0c9c62703b1 0x1fd40c68f0113ea) (w 0x2d444d482630132 0xc1f0803d09ea 0x29c07f407386b6 0xf844ca8b6f1562)))) (q (q (q (w 0x3fc16740998006 0xf8456d82f301ff 0x3fc127418d8006 0xc1f08379100e) (w 0x1c04c818d01d2 0x165c0d5840e833b 0x3bc52241a3895e 0x27c13a40ef8e46)) (q (w 0x19d426080b6813f 0x1f2a0d5c76b118a 0x27e0018475013e 0x1e403f806b13c1) (w 0x7b2035c4f50042 0x27c03581d50576 0x2d4401e84f50fea 0x5a2035c3e10006))) (q (q (w 0xc20e8bab0eea 0x1e63e687e907c2 0x11a44118b07004d 0x3bdc0538d4f018e) (w 0x9e1f0800304ea 0x8fc077807f0041 0xf427a806b0326 0x861f0800316a2)) (q (w 0xf6159829f0715 0x20c43a186c917b9 0x1e43e6842f014e 0x8601083e1004e) (w 0x2e7c74283b31b35 0x252a010c02114d6 0x203a013c96b0102 0x1ae21c89e119a6)))))) (q (q (q (q (q (w 0x1fe4948081126d 0x27e43b808110d1 0x341a053c01b128d 0x2c1c30340c78b2e) (w 0xcb468c40ef8b8a 0xff42d380c882d3 0x32620281550d3a 0x53a056c35b0159)) (q (w 0x1174013414f883e 0x250c231806c804f 0x2a2036c35b066a 0x2b340d34193800e) (w 0x253c003821912aa 0x3442aa835b129a 0x34079813a81a3 0x25451940d181a2))) (q (q (w 0xbe193802f0b3e 0x3ce0038acd0389 0x53453e814309fd 0xdc42c18327041a) (w 0x1c1ad81c51352 0x6be06880290aa6 0x25444389230941 0x6bc193814d1636)) (q (w 0x9020d7c0d10006 0x534022813f08ae 0x1234193820d0186 0x34400181af029b) (w 0x5c41478174835f 0x2dc5e4840682e3 0x5e43b580c90856 0x2742a984d3080a)))) (q (q (q (w 0x10c44478ba112e6 0x34428c81af0052 0x29425c81e0816f 0x21ba052c00713de) (w 0xb5c17480a502be 0x36a46828bcf18fe 0xc9c045884f111e 0xa4218855312da)) (q (w 0x2dc497851906b6 0x2960d7896301a2 0x14bc37d84d515e1 0xba45aa87b1103a) (w 0x25b44478da905ae 0x6bc052862f06b6 0x2de29680e4814b 0xc9c0a385ab02e5))) (q (q (w 0x1504274826501ea 0x13dc0a640b7816e 0x194405280b70193 0x3462e38110816f) (w 0x2dc32880a50192 0xbc41bc82f2816f 0x194406880a48193 0x6c097894681a3)) (q (w 0x3405b8651014a 0x194407980d10223 0x11c401b40d18222 0x194405280b701a2) (w 0x54c0b840b7801a 0x36ac11d40d1893e 0xbc408081cd0436 0x1dc20840f385e6))))) (q (q (q (q (w 0x234c08183a7100e 0x223a03bc00705e6 0x25b4052892f006a 0x40e1ad80b7000e) (w 0x446003811b1329 0x313c06482d31d11 0x2e7c1d5829b0222 0x44631381d91b8e)) (q (w 0x265c36c80ef05f5 0x44444285c918fe 0xd6c27b862703b2 0x44a088c0070072) (w 0x4028805701c2 0x3fc0b4400181d2 0x634000819d0192 0x1c1f080990346))) (q (q (w 0x2a2c077825080a3 0x359463f89970db2 0x44402888850b92 0x1c01c835b09ee) (w 0x1fc2028c10312f6 0xdc4079831d0e02 0xc9c545838d0562 0x154c1ad8b9f03fa)) (q (w 0x168c03c405787c2 0x31fc1498ab105ae 0x1c5e88e57045a 0x1b2428d407986b6) (w 0x3261ad822d0bb2 0x20ec12a833900ed 0x2d9c064888d10ae 0x7fc27087b91052)))) (q (q (q (w 0x3440d982d7071a 0xf8402b83270116 0x15e4bd855306b6 0x1d7c25580f51345) (w 0x1bdc313852e80ef 0x1dc011c6c10046 0x1dac026881d0fc2 0xe4c1b882bd16aa)) (q (w 0x22146828c7f071a 0x24dc193808b108a 0x154c1ad897b00ae 0x14608180510aaa) (w 0x3abc36b81010425 0x1c0be85830b2e 0x147202bc35b0aae 0x171430384ad02d6))) (q (q (w 0xb5c4bd829300ae 0xe46c28a8b071a 0x3441ad809d000e 0x57202bc3270aae) (w 0x2742ab84a3037e 0x144064c405064e 0xd44444051816e 0x14403f894f000e)) (q (w 0x1da01ac35b001a 0x8c2a987630c16 0xaf45aa876b103a 0x31fc1c6839306e2) (w 0x34442488891a0a 0xd44a485530116 0xc9c4a7895506b6 0x3405b80510276))))))) (q (q (q (q (q (q (w 0xfaa011c0b70192 0xd61938007124a 0x221441d82bd00e5 0x1c5d083931122) (w 0xc9c2a9835b0116 0x8c08180350aaa 0x163c73387fc806b 0xadc15e83750d66)) (q (w 0xe4c1c681bd1352 0x20ec4468723000e 0xd6c5d0889110ae 0x2942aa81f30116) (w 0xd42ab815500ae 0x8a01ac3270046 0xc02011c0350902 0x3405b80230062))) (q (q (w 0xd40118302806b 0x8c018850a806b 0x8e00680b7006a 0x8c28c852d0325) (w 0x10b471f81968063 0x221c0dc85790ee6 0xc9c006808101f2 0x27405a802d028e)) (q (w 0x215c2fe80230a96 0x99c248402d8062 0x5cc08b81230472 0x51c193854b013a) (w 0x21c427284348063 0x5cc0808031005a 0xc9c2a5809d016a 0x21a016c023028e)))) (q (q (q (w 0xf540dc82c30c86 0x26e42878127070a 0x39cc109811505c2 0x37140b3820b1682) (w 0xac44e8d7108a2 0x1504274817103a2 0x20405b85fd006e 0x8c0a38327001a)) (q (w 0x2dc35284568057 0x222a01ac023028e 0x4044f640378a8e 0x8c0a3832702e6) (w 0xb4015888a80a3 0xd64028405790e2 0x15c01a80b5086a 0x21c4016802b0046))) (q (q (w 0xb40158871006e 0x6cc017402d8046 0xc401581650a8e 0xae0118519001a) (w 0x115c4a3854100a1 0x20416882e315de 0x1c0c1ac800d0046 0xb4015809f06b2)) (q (w 0x51c193800d0a32 0xd641b140238046 0x8c003852d15f6 0x3abc69182668057) (w 0x22742fc8e730afa 0x20465880f5005b 0x13a46e28d71001a 0xac02d402f828e))))) (q (q (q (q (w 0x39cc17285110202 0x20428c80070bf2 0x14c02784e9001a 0x13a46e285190a5a) (w 0xae017889d028e 0xac38f80f51419 0x371444e800d0102 0x10aa015c14709d2)) (q (w 0x15e424981570316 0x33dc1fb802f9372 0x340408013011a 0xd5c0354013828e) (w 0x20ec58789970063 0x8c57d80070326 0x221c471851c806b 0xd401bc0cd0326))) (q (q (w 0x348c11c809702de 0x17e463085630afa 0x2046a18dc50b7a 0x3428c852d028e) (w 0x223201ac02b0026 0xdd41e480310216 0x20ec6098d91161e 0x1c0c98887111e)) (q (w 0x5bc01b802315f6 0x13bc278821503a6 0x51c009803509ba 0x4e01585190a5a) (w 0xe9c0c98501110d 0x14d42bc84dd02ae 0x45c09182670472 0x1464296800d0102)))) (q (q (q (w 0x238c42b40318202 0x4c0188193110e 0xac28c852d028e 0x34040812a8027) (w 0x141e940138026 0x1c0158013000b 0x4e00685190a5a 0x137449d8ac102ad)) (q (w 0x40409386570af2 0x212c098824501b2 0x222c1bd85051b22 0x3401181470102) (w 0xfec00c402b8026 0x8e44dc8b39019e 0x5bc037808503ce 0x51c082800d0102))) (q (q (w 0x13c05640318362 0x195c0118007193a 0x364442580310202 0x14b4445837b0a0a) (w 0x4c01580230a32 0x8c1598be48027 0xb4078807e8057 0x1c2748d711b8a)) (q (w 0x58c29681470046 0x3404089610a32 0x181c4cb88c6805b 0x11540cb4031800e) (w 0x173429b8e390fea 0x10e460a80310b7a 0xe4c1bb837306ae 0x4c442a82bf0722)))))) (q (q (q (q (q (w 0x1c016801d128e 0x58c29681470046 0x3404089610a32 0x22746e28a0c805b) (w 0x34040814709d2 0x251c05e8ea28063 0xb404f83590062 0x3404089610a32)) (q (w 0x2340178cf6805b 0x45c091801d04ce 0x25840a380c5024e 0x76016800d0102) (w 0x13c1c6837706c5 0x14b4011800701ea 0xbe1ac81010a32 0xbc4a380bd1485))) (q (q (w 0x40400e809f06b2 0x258428c8163005a 0x4e009800d0102 0x28c29680070009) (w 0x4c28c85410a96 0x21c40514005801a 0x4c2a0854b0a32 0x35e2002c0051116)) (q (w 0x5fc011873501c6 0x8e458682e309e2 0x2040c7808d0b32 0x6cc2a3816f017e) (w 0x4e0028147001a 0x207417c81d5026d 0x14b464e802b0ef6 0x7601180c10a32)))) (q (q (q (w 0x10441cd86ab0fe9 0x6f44d4846309f6 0x21c444288870fbe 0x1d428c852d000e) (w 0x4c011835b003a 0x151c0a3816f00aa 0x11a00ec0050366 0x8e400c8653015e)) (q (w 0x41403780851526 0x4c58788551322 0x34040802306b6 0x151c0a3816f017e) (w 0x4e00e80050366 0x1c64e852d0159 0x13c08085190046 0x4c08b8123004a))) (q (q (w 0xae5878022803b 0x8ac6ab82e11c55 0x37402f8a690562 0xac42a8991015e) (w 0x3400e808106b6 0x7c0d984e302c2 0x4342a38145017e 0x45c0918025000a)) (q (w 0x2fc06b40138026 0x160c50c888d028e 0x215c1f189a9110e 0x142a3835b10e2) (w 0x8a00ec0230026 0x35c013401f849a 0x20401183e3128e 0x2fc0068519013e))))) (q (q (q (q (w 0x27c1ac8547028e 0x1400e800d0a32 0x202c06340058026 0x268452286ad00b2) (w 0xdd4048870105aa 0x171c4d481bd007e 0x2a423a87230c62 0x4e1ad8023000e)) (q (w 0xb541d985670f2d 0x3a1448082f90e02 0x221200ec02303aa 0x5544b54027811e) (w 0xd6c015402d926e 0x1c07889288057 0xbe002894f0046 0xc61e384bf0a25))) (q (q (w 0x155c04d816f0b3e 0x222201ac1b1024e 0xac4248035005e 0x2552017c00510d2) (w 0xbc00d893915ea 0x142aa8005001a 0x1ccc0318c50805f 0x20cc103857517d6)) (q (w 0x47c2cf870f0302 0x6cc2b683d10a22 0x16bc0d08127000a 0x153c01140358aa6) (w 0xdc01a894a806f 0x1401788690aa6 0x6c2408348805f 0xbe002800d005e)))) (q (q (q (w 0xbc01ac0070071 0x11e0028480806f 0x2e9c0d481b703f1 0x212402389550ed6) (w 0x15542a9802f003e 0x24e201bc005006e 0xbc1b380371d4a 0x16bc00a402f800a)) (q (w 0x554036884c802b 0xd6c58780030812 0x20ea01bc023005e 0x1c01b88450a12) (w 0x142aa835b161e 0xde011802f12f6 0x11e458388c5125d 0x352c22c8d851876))) (q (q (w 0x2c3c00280071aca 0xbc009893706b6 0x18bc4bd80270046 0x41ce404782aa) (w 0x840a782b918c6 0xf8404c803d0346 0x1c1ad85090006 0x20a000c023005e)) (q (w 0x83c24c849d14a6 0x2314664872b098a 0x1444b888f0d96 0x142400081550362) (w 0xd6c003862f008e 0x25ec00285550026 0x601b8023005e 0x4fc0a18031103d)))))))) (q (q (q (q (q (w 0x24b42ab809b02de 0xbc001802300da 0x2232009c1b1024e 0x4009801d0a12) (w 0x15541ad8003000e 0x8c017897b000a 0x142442b4001806e 0xd6c003815510ca)) (q (w 0x25ec00285550002 0x1b2009c023005e 0xbc0018023003a 0x4c436401d86b6) (w 0x213a000c01d0002 0xacc42280210cd2 0xc7c1b8838b057e 0x1ccc032806304d2))) (q (q (w 0x9400a870f0aea 0xf44503851104d6 0x6842d7811f033e 0x25ec00381270366) (w 0x154c1ad802f0046 0x62009c1550002 0x1dac09c81f9082e 0x21dc4388856802b)) (q (w 0x1aa441c84d9002a 0x42a980130056 0xd6c587884c8027 0x8c2a9854f0026) (w 0x5407e401d8002 0x21b40d9801d09b2 0x42a9854f0026 0xd4000c023005e)))) (q (q (q (w 0x25ca009c0050aaa 0x107200ec96b1012 0x4242d1834f18ee 0xd9c011833f1352) (w 0x98414c892e8043 0x85c2f486c10032 0x244c3b0875f0202 0x1bec3908a2105e2)) (q (w 0x1dec026881d0a5e 0xdcc1b883770572 0x1dac0138ac917a2 0x1174010802d12f6) (w 0x41b380130aa6 0x168c23240198046 0x1ac43e38e1700fa 0x741bb82b91942))) (q (q (w 0x1e45648bd106e6 0x154c22e8019000e 0x41b38c290026 0xbc00180450046) (w 0x154c22e8021112e 0x401183670026 0x20ec03c884e803b 0x4c2a9845d0032)) (q (w 0x7c01183671852 0x52010c001005e 0x9e2a981b709b2 0x9c42681ab0041) (w 0x1024002801f003a 0x4c2a9845d0032 0x6011800106ce 0xc000801b0a65))))) (q (q (q (w 0x16ca000c00d005e 0x9bc2214005828e 0x4e22d8468801b 0x66000819102b1) (w 0x161c3e08b670885 0x245423a813d018e 0x171c42c803f0c06 0x47200ec7230bfa)) (q (w 0x4191401f8002 0x409680048043 0x8e00f8081000b 0xb478087a502f9) (w 0x32e407783f9071a 0x24bc0f883250696 0x1e8c0c483231262 0x18bc0aa81590f56))) (w 0x1c00082db0022 0x278032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,712789),(2,17047412949),(3,67),(4,631424381738394790004005994536),(5,140202833797172),(6,2453371917008279248033926866581505841476157486),(7,14362280022),(8,15504023604),(9,32946918338681888840368172),(10,9408852906269581377696),(11,120960776314932),(12,15369674792),(13,17114497145),(14,4685909891719736344616),(15,15369683030),(16,185),(17,125908376559702),(18,9798992004),(19,1031441419166474312),(20,15033172055),(25,2150175601326982523296668090466335),(28,6510100509),(29,2040039),(31,67076719624269),(32,16711843924),(34,139649050722388),(36,101165137297460),(37,855785096216961064),(46,77380661411830275188695160),(51,900805693891215426),(56,1144030862041161821),(61,125906698272808),(68,4685950429614276362257),(73,554661822990418030512663740549),(74,9195003944),(78,13490004008),(79,702630819223224348),(80,119860794867857),(83,116556689252436),(84,572015433302425631),(85,136903627710504),(89,123708816728197),(92,136904567431352),(93,2576168109073461088146499926605868),(97,17114652712),(105,17114800343),(106,554660008236449403129098764424),(114,963840146359984214),(115,57430765635211376213024841),(117,74961887070548030472773705),(118,16711950376),(120,3911146632926883815455),(123,1144037459110846549),(125,125352849211479),(131,139654621479032),(135,17114800168),(140,10000425012),(144,117107988783156),(146,10537312308),(148,10000310324),(150,14295408692),(151,1144031961552789589),(153,117108525670452),(154,117107988668468),(158,123153826013271),(160,123153825849411),(165,118206560108584),(168,959349742952816692),(172,14295531572),(173,57733181584610906826932264),(178,1008875593884500054),(187,8560118009300698333224),(189,140204444155944),(194,15101280465),(196,14295728180),(200,125905154768936),(202,12483674284),(205,67077122334797),(210,103915527053364),(211,4685950432362250092604),(214,101166076813364),(224,9371972926721147764796),(225,950360687451996212),(227,631424381406321873130049437768),(228,1130504673217904692),(229,614083246664772770600571568180),(235,136903493492776),(238,14429839412),(239,7859141735599918260276),(241,95118829191208),(244,90718635196456),(245,16711622696),(247,828757449729155124),(248,125905692565556),(251,1026915284114505769),(258,1013427577661497477),(261,11208286248),(264,828757999954927668),(270,12819341489),(271,14429962292),(272,140754602934444),(274,4685950431813769379871),(275,896317492863058052),(279,14429618228),(283,123709353820317),(286,8560118009300832780328),(288,8560118003803140194344),(291,9408956496203473682484),(292,13355884596),(297,1116978478018658389),(302,7895778478980990681154),(310,9408969982263881269300),(315,140202162356276),(318,1148519071593185320),(326,7674624737122832187528),(330,77078171553880899230564424),(337,8302007711853611884596),(343,6788856736019498172468),(364,53332153114655),(365,1466420),(387,828760198978109492),(389,846777896022474804),(393,2040033),(401,1515572),(402,1148519071996018838),(403,1515560),(407,6510190665),(418,2150175605558665667850484832387116),(426,4095636603756207259692),(446,117661972529180),(455,36875927229899889306877996),(459,1117003218305491064),(470,117661972430864),(491,1026937276696404100),(505,104465953792135),(529,101167015821373),(537,116558702321757),(547,68912572197726342016024649),(570,69825498636335),(571,1148519071593185332),(581,15638241320),(589,1148544910921973935),(605,10134634628),(615,9445881510652964102334),(643,846777893941313576),(651,8486475168534363537449),(654,88512699531280),(657,12349235252),(662,876630),(671,56826302378620841930293300),(680,1237124),(682,15034138720),(687,9408812373322373726356),(692,69521425955105633276846121),(695,569519521424225362647801192489),(719,10134519894),(722,8117540287062052216884),(752,2576128491969631116495301265309726),(788,104465953898548),(790,15436906723),(794,103366442385460),(871,9408956494009484279928),(879,136900204724276),(884,828760199582089268),(908,6788856736019498213428),(916,7969822200041235849268),(931,7969898764533436031028),(938,118207835955252),(940,116556756082772),(951,7748326147773932134452),(959,123153825923159),(973,7969961814928219332660),(981,15369019444),(1005,17114325164),(1006,11141300276),(1009,5704810525),(1054,123709756710964),(1056,101166211055668),(1068,69826371133527),(1081,8188108845),(1100,1148538315932745878),(1120,8117504253867792375965),(1159,16711983319),(1170,6788973832909150150729),(1203,9150233644881137860649),(1219,8523595838),(1236,8523579452),(1241,119305065365576),(1242,119305065463880),(1248,119303454752840),(1262,16711983317),(1264,262470492037476332793191841836),(1275,12415565864),(1278,119305065381960),(1284,17114800341),(1307,17114800344),(1315,69825498677335),(1322,8523218975),(1327,17114800353),(1332,13825794191),(1340,8523710556),(1344,6510329941),(1350,454914145604223049),(1358,1040453574143320214),(1369,50583239688252),(1380,507933),(1384,8302007727800624390277),(1391,40134926172177),(1393,137454121820307),(1405,8523210793),(1431,136904298913976),(1443,55531444805705),(1446,972878685790273671),(1452,140204444295352),(1453,7969898764533436227717),(1455,12818833502),(1473,139650796069038),(1487,463926292795432998),(1488,8523538463),(1491,1153045214564909201),(1499,8523726910),(1500,136349576364152),(1501,2751701009),(1519,9371972920119111884869),(1533,14831853662),(1545,69825498669141),(1556,876604),(1560,69827176046639),(1565,262470492148165809933201719312),(1573,6778691661),(1592,1564861),(1593,69827176439887),(1595,1040443),(1628,368681),(1657,136903694819512),(1670,454914145738465353),(1686,14966317118),(1701,53332488675359),(1736,4161085457),(1746,1153061709118496990),(1750,123709958054086),(1797,14832099388),(1811,1564732),(1879,120960574890117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752893 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xfc2c185870019 0x11d42e389251352 0xc8c096872310b2 0x3600081890696) (w 0x11419285230975 0x1eac19181f1001a 0x416d84f702b2 0x14640038555004e)) (q (w 0x8dc28b400d8046 0x3400083230aa6 0x3600080190022 0x8f4120821d07e5) (w 0x122c000820b13ee 0x6647f80668023 0x4b41238005020d 0x364ee8001001a))) (q (q (w 0x8e2a58409038d 0x180c30485c10025 0x4183401398e6 0xae00081ee804f) (w 0xc2a016c0010c51 0x4099402f8002 0xd600081188063 0x4a201bc0010241)) (q (w 0x409a403d8002 0x13600082da808f 0x18d2027c00103e1 0x40d240518002) (w 0x15600086de80a7 0x1ca202bc0010dd1 0x429f40598002 0x17e000826c80b7)))) (q (q (q (w 0x1d1a032c00103bd 0x43aa40678002 0x1b6000876e80d7 0x1eaa037c0010f35) (w 0x438c40738002 0x1de00087dc80eb 0x91a03cc0010421 0x4024407d8002)) (q (w 0x1fe000812c8093 0x70a040c0011081 0x412440838002 0x21e0008158810b) (w 0x20f2045c00102a1 0x4157408d8002 0x2460008124811f 0xa8a04bc0010b49))) (q (q (w 0x411740998002 0x28e00081908137 0x722052c0010395 0x40f440ad8002) (w 0x5e0008016815f 0x9da05ac00108ed 0x40f140b78002 0x2fe00081dc817b)) (q (w 0x1ea060c0010359 0x40c4407b8002 0x31e0008506818b 0x145a064c0010a45) (w 0x40a540cd8002 0x2e000800a819f 0x172000c001043d 0xcac05c405d8ed6))))) (q (q (q (q (w 0xd441af83548173 0x3460d38987176e 0x257a053c0a71289 0x6c4aa40d782ca) (w 0xa406b40d992a6 0x1cc06080248053 0x28c00883270146 0x108c713401180f6)) (q (w 0x1ee02680210002 0x1c8c2c9801314f1 0x8404880488027 0x51c009886b0147) (w 0x1c8c317838f06c2 0x1ec57d8c771972 0x36b2009c0070022 0x1340398021044e))) (q (q (w 0x406483711a5a 0x27a009c0130042 0xdc4048838d06c2 0x842cf80010092) (w 0x4e28c801300e6 0x2ee4024809104a5 0x4c03d80730042 0x37c26280a080f7)) (q (w 0xd8410e828712ce 0x1a4031887500a2 0x94048804f1132 0x1f405b822700ee) (w 0x845dc80010192 0x25f4008804d00e6 0x2008c01300f6 0x46487801106e2)))) (q (q (q (w 0x4e0088ba1003d 0x340098a81014d 0x4400f85550b92 0x4c54080408027) (w 0x7c00685550b92 0x2e8405340138022 0xc008801f001a 0x4c05c8011003e)) (q (w 0x4c00888888027 0x3400988868023 0x12006c0110006 0x240c05440118e92) (w 0x462968011110e 0x4e02380af004d 0x46296801101c9 0x9401b81490091))) (q (q (w 0x13419380cf0026 0x24ec0028948803f 0x2522002c7490022 0x312c2f0401184ba) (w 0xd2c02d4037968e 0x13e0a380a2808f 0x1340a38b5f0631 0xd401e802480b7)) (q (w 0x51c2a5809d02e6 0x652031c0cf064e 0x1ac0178341017a 0x1a60638025006a) (w 0x1a41a584330381 0x13c00080bf00c6 0x13dc3a48327019e 0x8402d406b801a)))))) (q (q (q (q (q (w 0x2a742b7808080b7 0x1ce01080bf0a96 0x16e0a3805b0b7a 0x32e40e083510689) (w 0x172c00684f70b26 0x2bec00387491502 0x14b4035805b1826 0x894445405b800a)) (q (w 0x14b4006890b12ae 0x1a2002c00500b6 0x253c008405b9706 0x2aca002c005120e) (w 0x2fc02d4011808e 0x152467940478002 0x2242c38c3a80b7 0x31cc5238607003a))) (q (q (w 0x171c01f8141027a 0x3aba00ec723000a 0x66404b406b97f6 0x32e405d407b96b6) (w 0x171c391803f08ea 0x740028141027a 0xfe02b81f6803b 0x16002801d0efd)) (q (w 0x21b200ec32b165d 0x41b88ac9009e 0x3ec006894b001a 0x108c705404f801a) (w 0x1342a98021002e 0x9203ec00509ee 0x21404d4089969a 0xdec4c385bd1b5a)))) (q (q (q (w 0xdc401b4085800a 0x1340318319110a 0x17f40428147110e 0x14b40028327000e) (w 0x278201bc07d009e 0x12242ea80d10336 0x29545db89871862 0x1c8c4398c7706f6)) (q (w 0x253c027c889009e 0x15a201bc007006e 0x261c06885bd0ca2 0x405f831b06e2) (w 0x1340a3802115f6 0x14b400380050a8e 0x1c296804f006e 0xde0678046800b))) (q (q (w 0x14001807d0eb1 0x3401f8026800b 0x25542cf827c804f 0x7c03f801300ae) (w 0x7e0028327009a 0x7c00d803701b1 0x2b8a00fc005064e 0xde03f802500be)) (q (w 0x4c03f85510091 0x29a01fc327009a 0x1400f803f0006 0x1341c1804a803f) (w 0x56c028403f864e 0xc5c03087db017a 0x19401b820b0636 0xfc193804d0026))))) (q (q (q (q (w 0x463880688027 0x25f401f8327019e 0x4c06c8005003e 0x1944316801f12fa) (w 0x35201bc00d000a 0x5b40bb855b0842 0x24d2023c09d02e6 0x112c0658047173e)) (q (w 0x1b413d82870306 0x1e401a802f0106 0x7f410580bd004a 0xb403b80b50702) (w 0xfc4b483271772 0x96006800512fa 0x25f400482050d9d 0x352c0148005012a))) (q (q (w 0x21d42d088950a32 0xc9c01280c700a6 0x4c0538037007e 0x1944316801f12fa) (w 0x24d2004c00d000a 0x21d42d08009151a 0xc9c01280c700a6 0xdc26f803f12d2)) (q (w 0x7c4be8013014e 0x3400286510c5a 0x25f406189708013 0x260028009003e) (w 0x24da009c0ab025d 0x14004894703ae 0x7e00481eb02f6 0x2400f8013126d)))) (q (q (q (w 0x240f5817b000a 0x11403f80548027 0x5ec0028009128e 0x23a00fc00903d6) (w 0x7c2048bdf03d6 0x14009896b0012 0x4e004810f001a 0x4c4b080ed0011)) (q (w 0x26004810f000a 0x251c009c045010d 0xcac5ac401f800a 0x140538927004b) (w 0x66404981b8805f 0x24a42ab80671d5e 0x1240138143028e 0x13403f8021018a))) (q (q (w 0x155c03d40378012 0x21140d880da807f 0x9c03282a9007e 0x1aa01fc00900fe) (w 0xfc42b80190b92 0xe4c01c82b1057e 0x9c02180c50696 0x21c026807f0042)) (q (w 0xdc01480070012 0xc5c02480270116 0xbc03f80570fb6 0x24010804d003e) (w 0x26cc51b4019800a 0x6600f80190e26 0x52009c0050025 0xde04681b3030a))))))) (q (q (q (q (q (w 0x1f6c0668615099d 0x9c02b8ad100b2 0x1340108087002e 0x17f44e0803700fe) (w 0x6600480190026 0x1400c802f128d 0xbe6a588848033 0xaa441d851d01b5)) (q (w 0xe4c18b80f10562 0x1f6c04580431852 0x9c032842315be 0x3140e682810092) (w 0x61c02680870042 0xa400380090062 0x215a013c0050e26 0x30a401c832f0066))) (q (q (w 0xe4c1c682b90566 0x2400380c50696 0x143898029004e 0x126c0298874800f) (w 0x39c30189710b36 0x1f6c05b800f0b92 0xa0444a802912d2 0x21c01080c51412)) (q (w 0x1c002800d009a 0x29a003c0130032 0x1e00280070082 0x4e0028a5f014d) (w 0x5c110860b0029 0x154c0108057030a 0x1dac026807f011a 0x1e003801f0026)))) (q (q (q (w 0x1c4301401389ee 0x4c0a380730b7a 0x23a00ac009000a 0x35c00a8bdf0042) (w 0x1c4b5800301b2 0x5600680050026 0x6dc04c806f0111 0x2041b88d9110aa)) (q (w 0x151c01081470002 0x1400a800301b2 0x600380130012 0x6e405884cb0519) (w 0xd453480a5072e 0x8c14a8091007a 0x51c05b855f0102 0x24d44a989fd0042))) (q (q (w 0xe00980010036 0xc44a82d9000d 0x4c000801b12be 0x257c03a89688007) (w 0x4c003801b0042 0xe0008003001a 0x2e001800b0001 0x56009801b00b9)) (q (w 0x1dac5d38bbb0759 0x2c49a801506fa 0x2400180010036 0x389c01640098026) (w 0x2436782051772 0x541be83610042 0x6c0058003126a 0x17f44da80130002))))) (q (q (q (q (w 0x4c000801b0006 0x369407580768013 0x95c01580ad1772 0x8400d89690442) (w 0x56009800d0122 0xf5c5dc88c10649 0x1b3c26680b30b62 0x102400d8021002a)) (q (w 0x34009876b009a 0xc002801301b2 0xe004800b0002 0x2c00187e306f9) (w 0x6c4b48009075e 0x3400980070002 0x16c5ef80108003 0x144b5832b00e2))) (q (q (w 0xe009800d000e 0x14001801d12c1 0x34c00040038002 0x3dc4aa40038006) (w 0x9400280070006 0x111c49640058002 0x26003800d09be 0x164c0048d0d005d)) (q (w 0xc389800f0aaa 0xe00380050002 0x24bc4b1832b00e9 0xec002800312b2) (w 0xe00680070002 0x183130001 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h76 h79 h91 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,Z1813,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z162 u12 12),(R Z3967 u79 79),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1107 85),(R u37 Z1962 37),(R u120 Z2680 120)⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,Z1328,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z651,(R u91 Z1592 91),Z2325,Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1861,Z2486⟩,⟨⟨Z247,Z3989,Z247,Z247⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z495,Z4098,Z495,Z495⟩,(R u91 Z1422 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨Z722,(R u101 (R u65 Z1698 65) 101),(R u62 Z2348 62),Z3424⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3901,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1039,(R u101 Z1889 101),Z2571⟩,⟨⟨Z309,Z4005,Z309,Z309⟩,(R Z1205 u56 56),(R u120 Z2045 120),Z2806⟩,⟨⟨(R u76 Z542 76),Z4118,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1487 85),(R u76 Z2253 76),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1750,Z2385,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3947,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u37 Z1912 37),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2070 57),(R u120 Z2891 120)⟩,⟨⟨(R u76 Z605 76),Z4140,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u62 (R u32 Z1516 32) 62),Z2270,(R Z3260 u123 123)⟩,⟨Z908,Z1773,Z2404,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z967 91),Z1818,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176)⟩,⟨⟨Z174,(R Z3971 u79 79),Z174,Z174⟩,(R u85 Z1111 85),(R u37 Z1972 37),(R u120 Z2684 120)⟩,⟨⟨Z476,Z4084,Z476,Z476⟩,(R Z1339 u122 122),Z2150,(R u121 Z2941 121)⟩,⟨Z677,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2333,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,Z1868,Z2511⟩,⟨⟨(R Z272 u5 5),Z3993,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1167 85),Z2016,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z499 76),Z4104,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u91 Z1429 91),Z2203,(R u57 Z3117 57)⟩,⟨Z743,Z1723,Z2359,Z3430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1046 21),(R u101 Z1894 101),(R Z2589 u122 122)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4012,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u120 Z1221 120),(R u120 Z2049 120),(R Z2830 u56 56)⟩,⟨⟨(R u91 Z554 91),Z4124,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1496,Z2257,Z3211⟩,⟨(R u85 (R u65 Z873 65) 85),Z1754,Z2389,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u101 Z1933 101),Z2639⟩,⟨⟨(R u1 Z408 1),Z4037,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1293,(R u121 Z2093 121),(R u120 Z2904 120)⟩,⟨⟨(R u76 Z610 76),Z4145,(R u76 Z610 76),(R u76 Z610 76)⟩,Z1532,(R u37 Z2285 37),Z3296⟩,⟨Z923,Z1785,Z2411,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u91 Z982 91),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2471⟩,⟨⟨(R u76 Z178 76),(R Z3975 u79 79),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z2688⟩,⟨⟨(R Z480 u12 12),Z4088,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u91 Z1375 91),(R Z2166 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R Z692 u16 16) u142 142),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2340,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,(R u37 Z1874 37),Z2547⟩,⟨⟨Z289,Z3997,Z289,Z289⟩,Z1182,Z2024,Z2753⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,(R u76 Z1440 76),(R Z2217 u123 123),(R u121 Z3144 121)⟩,⟨(R u76 Z814 76),Z1727,Z2370,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3913,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),(R u101 Z1901 101),Z2594⟩,⟨⟨Z372,Z4020,Z372,Z372⟩,Z1235,(R u120 Z2053 120),(R u120 Z2840 120)⟩,⟨⟨(R u76 Z596 76),Z4128,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u62 (R u32 Z1504 32) 62),Z2261,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z896,Z1758,Z2394,Z3551⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u120 Z2909 120)⟩,⟨⟨(R u76 Z614 76),Z4151,(R u76 Z614 76),(R u76 Z614 76)⟩,Z1553,(R u101 Z2304 101),Z3317⟩,⟨Z927,Z1796,Z2420,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,Z1848,Z2482⟩,⟨⟨(R u76 Z184 76),Z3981,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R u120 Z2692 120)⟩,⟨⟨(R u76 Z488 76),Z4092,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R u91 Z1390 91) u123 123),Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨Z713,(R u37 (R u1 Z1672 1) 37),Z2344,Z3415⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3896,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1032,(R u37 Z1879 37),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1193 32),(R Z2035 u56 56),(R u120 Z2791 120)⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,(R u21 Z1458 21),(R Z2222 u123 123),(R u62 Z3167 62)⟩,⟨(R (R Z827 u79 79) u96 96),Z1734,(R Z2380 u126 126),Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z392,Z4024,Z392,Z392⟩,(R Z1256 u27 27),(R u120 Z2057 120),Z2850⟩,⟨⟨(R u76 Z600 76),Z4134,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u32 Z1512 32),(R u76 Z2265 76),Z3247⟩,⟨Z901,Z1763,Z2400,Z3606⟩⟩,⟨⟨⟨Z151,(R Z3961 u79 79),Z151,Z151⟩,(R u85 Z1103 85),Z1958,Z2676⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2124,(R u57 Z2924 57)⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,(R u32 Z1562 32),(R u101 Z2313 101),Z3322⟩,⟨Z933,Z1801,(R Z2432 u79 79),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,Z1814,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176)⟩,⟨⟨(R Z163 u12 12),(R Z3968 u79 79),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2681⟩,⟨⟨Z465,Z4081,Z465,Z465⟩,(R Z1336 u122 122),(R (R Z2142 u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z668 u69 69) u79 79),(R u91 Z1597 91),Z2329,Z3328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1865,Z2487⟩,⟨⟨Z258,Z3990,Z258,Z258⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z496 76),Z4101,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u91 (R u76 Z1423 76) 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z723,(R u101 (R u65 Z1703 65) 101),(R u62 Z2349 62),Z3425⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3904,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,(R u101 Z1890 101),Z2583⟩,⟨⟨(R Z323 u5 5),Z4006,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1214,Z2046,Z2823⟩,⟨⟨(R u91 (R u76 Z546 76) 91),Z4119,(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,(R u85 Z1488 85),Z2254,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1751,Z2386,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3948,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u37 Z1913 37),Z2626⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2074 57),(R u120 Z2893 120)⟩,⟨⟨(R u76 Z606 76),Z4141,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1517,Z2276,(R Z3262 u123 123)⟩,⟨Z920,Z1774,Z2406,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3753,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z970 91),Z1822,Z2465⟩,⟨⟨(R u76 Z175 76),(R Z3972 u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1112 85),(R u37 Z1973 37),(R u120 Z2685 120)⟩,⟨⟨Z477,Z4085,Z477,Z477⟩,(R Z1340 u122 122),Z2152,(R u121 Z2942 121)⟩,⟨Z678,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u62 Z2335 62),Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3822,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,Z1869,(R u121 Z2516 121)⟩,⟨⟨Z284,Z3994,Z284,Z284⟩,(R u85 Z1168 85),Z2018,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z500 76),Z4105,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u91 (R u76 Z1430 76) 91),Z2205,(R u57 Z3118 57)⟩,⟨(R (R Z745 u16 16) u143 143),Z1724,Z2362,Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1048 21),(R u101 Z1895 101),(R Z2591 u122 122)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4015,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1224 120),Z2050,(R u120 Z2837 120)⟩,⟨⟨(R u91 Z558 91),Z4125,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1500,(R u76 Z2258 76),Z3226⟩,⟨(R u85 (R u65 Z875 65) 85),Z1755,Z2390,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z414 1),Z4038,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1294,(R u121 Z2096 121),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z611 76),Z4147,(R u76 Z611 76),(R u76 Z611 76)⟩,Z1543,(R u37 Z2287 37),(R u120 Z3298 120)⟩,⟨Z924,Z1787,Z2413,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2472⟩,⟨⟨Z180,(R Z3976 u79 79),Z180,Z180⟩,(R u21 Z1131 21),(R u101 Z1986 101),Z2689⟩,⟨⟨(R Z481 u12 12),Z4089,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u91 Z1378 91),(R Z2167 u122 122),Z3052⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u62 Z2341 62),Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1025,(R u37 Z1875 37),Z2548⟩,⟨⟨Z291,Z3998,Z291,Z291⟩,(R u32 Z1187 32),Z2026,(R u62 Z2770 62)⟩,⟨⟨Z504,Z4109,Z504,Z504⟩,(R u21 Z1449 21),(R Z2219 u123 123),(R u121 Z3150 121)⟩,⟨(R u76 Z816 76),Z1728,Z2373,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),Z2606⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4021,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,(R u57 Z1242 57),(R u120 Z2054 120),(R u120 Z2841 120)⟩,⟨⟨(R u76 Z597 76),Z4130,(R u76 Z597 76),(R u76 Z597 76)⟩,(R u62 Z1507 62),(R u76 Z2262 76),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z897,Z1760,Z2395,Z3557⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,(R u21 Z1083 21),(R u101 Z1940 101),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u120 Z2910 120)⟩,⟨⟨(R u76 Z615 76),Z4153,(R u76 Z615 76),(R u76 Z615 76)⟩,(R u32 Z1556 32),(R u101 Z2307 101),Z3318⟩,⟨Z929,Z1797,Z2425,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,Z1853,Z2483⟩,⟨⟨(R u76 Z185 76),Z3982,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z2693⟩,⟨⟨(R u76 Z489 76),Z4093,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R u91 Z1391 91) u123 123),Z2181,(R (R Z3101 u122 122) u123 123)⟩,⟨Z715,(R u37 (R u1 Z1677 1) 37),(R u62 Z2345 62),Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3897 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u37 Z1880 37),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z298 u69 69),Z4002,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1194,Z2042,(R u120 Z2792 120)⟩,⟨⟨Z530,Z4115,Z530,Z530⟩,(R u85 Z1475 85),Z2250,(R u62 Z3168 62)⟩,⟨Z830,Z1735,(R Z2381 u126 126),Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,(R u121 (R u91 Z1265 91) 121),Z2059,Z2858⟩,⟨⟨(R u76 Z602 76),Z4135,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u62 (R u32 Z1513 32) 62),(R u76 Z2267 76),Z3253⟩,⟨Z903,Z1765,Z2401,Z3610⟩⟩,⟨⟨⟨Z154,(R Z3962 u79 79),Z154,Z154⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2677⟩,⟨⟨(R u65 Z447 65),Z4047,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1319,Z2135,(R u57 Z2925 57)⟩,⟨⟨Z622,Z4161,Z622,Z622⟩,(R u32 Z1563 32),(R u101 Z2316 101),Z3323⟩,⟨Z934,Z1808,(R Z2433 u79 79),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z957 u27 27),Z1815,(R (R (R Z2459 u16 16) u64 64) u176 176)⟩,⟨⟨(R u76 Z172 76),(R Z3969 u79 79),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2682⟩,⟨⟨Z466,Z4082,Z466,Z466⟩,(R Z1337 u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1603 u79 79) u96 96),Z2330,Z3351⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1866,Z2488⟩,⟨⟨Z262,Z3991,Z262,Z262⟩,(R u85 Z1158 85),Z2009,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z497 76),Z4102,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u91 Z1424 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z736,(R u101 (R u65 Z1704 65) 101),Z2351,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3906,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,(R u101 Z1891 101),Z2586⟩,⟨⟨Z333,Z4007,Z333,Z333⟩,(R u120 Z1215 120),(R u120 Z2047 120),Z2824⟩,⟨⟨(R u76 Z547 76),Z4121,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1490 85),Z2255,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1752,Z2387,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R Z1931 u166 166),Z2627⟩,⟨⟨Z405,Z4033,Z405,Z405⟩,(R u121 Z1280 121),(R u57 Z2076 57),(R u120 Z2894 120)⟩,⟨⟨(R u76 Z607 76),Z4142,(R u76 Z607 76),(R u76 Z607 76)⟩,(R u62 Z1518 62),(R u37 Z2278 37),(R Z3263 u123 123)⟩,⟨Z921,Z1775,Z2408,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z971 91),Z1831,Z2468⟩,⟨⟨(R u76 Z176 76),(R Z3973 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1128,(R u37 Z1974 37),(R u120 Z2686 120)⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,(R u91 Z1372 91),Z2158,(R u121 Z2943 121)⟩,⟨Z689,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2336,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,Z1870,Z2537⟩,⟨⟨Z287,Z3995,Z287,Z287⟩,(R u85 Z1169 85),Z2020,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z501 76),Z4106,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u76 Z1434 76),Z2211,(R u57 Z3124 57)⟩,⟨(R (R Z748 u16 16) u143 143),Z1725,Z2366,Z3488⟩⟩,⟨⟨⟨Z87,Z3910,Z87,Z87⟩,(R u21 Z1049 21),(R u101 Z1896 101),(R Z2592 u122 122)⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,(R u120 Z1227 120),(R u120 Z2051 120),(R u120 Z2838 120)⟩,⟨⟨(R u76 Z592 76),Z4126,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u32 Z1501 32),(R u76 Z2259 76),Z3231⟩,⟨Z883,Z1756,Z2391,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z415 1),Z4039,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1296,(R u121 Z2100 121),(R u120 Z2907 120)⟩,⟨⟨(R u76 Z612 76),Z4148,(R u76 Z612 76),(R u76 Z612 76)⟩,(R (R Z1548 u96 96) u126 126),(R u37 Z2290 37),(R u120 Z3307 120)⟩,⟨Z925,Z1788,Z2414,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2477⟩,⟨⟨(R u76 Z181 76),(R Z3978 u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R u120 Z2690 120)⟩,⟨⟨(R Z483 u12 12),Z4090,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u91 Z1384 91),(R Z2168 u122 122),Z3097⟩,⟨Z705,Z1659,Z2342,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R u37 Z1876 37),Z2551⟩,⟨⟨Z292,Z3999,Z292,Z292⟩,Z1188,Z2029,(R u62 Z2771 62)⟩,⟨⟨Z505,Z4111,Z505,Z505⟩,(R u21 Z1452 21),(R Z2220 u123 123),(R Z3155 u126 126)⟩,⟨Z818,Z1729,(R Z2378 u126 126),Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3917,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2610⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4022,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R u57 Z1245 57),Z2055,(R u120 Z2842 120)⟩,⟨⟨(R u76 Z598 76),Z4132,(R u76 Z598 76),(R u76 Z598 76)⟩,(R u62 Z1510 62),Z2263,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z898,Z1761,Z2398,Z3559⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R u120 Z2674 120)⟩,⟨⟨(R u65 Z441 65),Z4043,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2112,(R u120 Z2911 120)⟩,⟨⟨(R u76 Z616 76),Z4156,(R u76 Z616 76),(R u76 Z616 76)⟩,(R u32 Z1557 32),(R u101 Z2310 101),Z3319⟩,⟨Z930,Z1799,(R Z2430 u79 79),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,Z1854,Z2484⟩,⟨⟨(R u76 Z187 76),Z3983,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1143 21),(R u101 Z1997 101),Z2697⟩,⟨⟨Z491,Z4094,Z491,Z491⟩,(R (R u91 Z1392 91) u123 123),Z2188,(R (R Z3102 u122 122) u123 123)⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),(R u62 Z2346 62),Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,(R u37 Z1882 37),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z305,Z4003,Z305,Z305⟩,(R u32 Z1196 32),(R u120 Z2043 120),(R u120 Z2795 120)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4116,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,(R u85 Z1481 85),Z2251,(R u62 Z3178 62)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1737,Z2382,Z3503⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3943,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1065 85),(R u37 Z1910 37),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,(R u121 Z1268 121),Z2064,(R u120 Z2887 120)⟩,⟨⟨(R u76 Z603 76),Z4136,(R u76 Z603 76),(R u76 Z603 76)⟩,(R u32 Z1514 32),(R u76 Z2268 76),(R Z3258 u123 123)⟩,⟨Z904,Z1770,Z2402,Z3612⟩⟩,⟨⟨⟨Z157,(R Z3963 u79 79),Z157,Z157⟩,(R u85 Z1105 85),(R u37 Z1960 37),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1322,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨(R Z643 u5 5),Z4166,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1569,(R u101 Z2317 101),Z3325⟩,⟨Z936,Z1809,Z2435,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3742,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z962 u27 27),Z1817,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176)⟩,⟨⟨Z173,(R Z3970 u79 79),Z173,Z173⟩,(R u85 Z1110 85),(R u37 Z1971 37),Z2683⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R Z1338 u122 122),Z2147,(R u121 Z2940 121)⟩,⟨Z671,(R u32 Z1608 32),(R u62 Z2332 62),Z3352⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,Z1016,Z1867,(R u57 Z2490 57)⟩,⟨⟨(R Z270 u5 5),Z3992,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),Z2011,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z498 76),Z4103,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u91 (R u76 Z1428 76) 91),Z2201,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z740,Z1712,Z2356,Z3428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R u101 Z1892 101),(R Z2588 u122 122)⟩,⟨⟨Z336,Z4008,Z336,Z336⟩,(R u120 Z1218 120),Z2048,(R Z2829 u56 56)⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z4123,(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,(R u85 Z1493 85),(R u76 Z2256 76),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1753,Z2388,Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3950,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),Z2630⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,Z1288,(R u57 Z2080 57),(R u120 Z2903 120)⟩,⟨⟨(R u76 Z609 76),Z4143,(R u76 Z609 76),(R u76 Z609 76)⟩,(R u62 Z1519 62),(R u37 Z2284 37),(R u120 Z3295 120)⟩,⟨Z922,Z1782,Z2409,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3755,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u91 Z980 91),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2470⟩,⟨⟨Z177,(R Z3974 u79 79),Z177,Z177⟩,Z1129,(R Z1983 u167 167),Z2687⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,(R u91 Z1373 91),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨Z690,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u62 Z2339 62),Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1021,(R u37 Z1873 37),Z2541⟩,⟨⟨Z288,Z3996,Z288,Z288⟩,(R u85 Z1170 85),Z2022,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z502,Z4107,Z502,Z502⟩,(R u76 Z1436 76),Z2214,(R u121 Z3143 121)⟩,⟨(R (R Z749 u16 16) u143 143),Z1726,Z2368,Z3489⟩⟩,⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u21 Z1050 21),(R u101 Z1898 101),(R Z2593 u122 122)⟩,⟨⟨Z369,Z4017,Z369,Z369⟩,(R Z1229 u96 96),Z2052,(R u120 Z2839 120)⟩,⟨⟨(R u76 Z595 76),Z4127,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u32 Z1503 32),Z2260,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z894,Z1757,Z2392,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z420 1),Z4040,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1305,(R u121 Z2102 121),(R u120 Z2908 120)⟩,⟨⟨(R u76 Z613 76),Z4149,(R u76 Z613 76),(R u76 Z613 76)⟩,(R (R Z1550 u96 96) u126 126),(R Z2299 u173 173),(R (R Z3313 u96 96) u126 126)⟩,⟨Z926,Z1791,Z2416,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,Z1846,Z2480⟩,⟨⟨(R u76 Z182 76),(R Z3980 u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1140 21),(R u101 Z1988 101),(R u120 Z2691 120)⟩,⟨⟨(R u76 Z486 76),Z4091,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R u91 Z1389 91) u123 123),(R Z2169 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨Z708,(R u37 (R u1 Z1666 1) 37),(R u62 Z2343 62),Z3412⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3868,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1029,(R u37 Z1878 37),Z2560⟩,⟨⟨Z293,Z4000,Z293,Z293⟩,(R u32 Z1190 32),(R Z2034 u56 56),(R Z2776 u56 56)⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,(R u21 Z1455 21),(R Z2221 u123 123),(R u62 Z3166 62)⟩,⟨(R u76 Z821 76),Z1732,(R Z2379 u126 126),Z3496⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3940 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2613⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4023,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u57 Z1254 57),(R u120 Z2056 120),Z2849⟩,⟨⟨(R u76 Z599 76),Z4133,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u32 Z1511 32),(R u76 Z2264 76),Z3240⟩,⟨Z899,Z1762,Z2399,Z3560⟩⟩,⟨⟨⟨Z148,Z3960,Z148,Z148⟩,(R Z1102 u150 150),Z1957,Z2675⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1313 u58 58) u154 154),Z2117,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z617 76),Z4157,(R u76 Z617 76),(R u76 Z617 76)⟩,(R u32 Z1561 32),(R u101 Z2311 101),Z3321⟩,⟨Z932,Z1800,(R Z2431 u79 79),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1859,Z2485⟩,⟨⟨Z190,Z3984,Z190,Z190⟩,(R u21 Z1144 21),(R u101 Z1998 101),Z2700⟩,⟨⟨Z492,Z4097,Z492,Z492⟩,(R (R u91 Z1393 91) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3104 u122 122)⟩,⟨Z719,(R u101 (R u65 Z1692 65) 101),Z2347,Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z308,Z4004,Z308,Z308⟩,(R u32 Z1199 32),Z2044,(R Z2804 u126 126)⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z4117,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,(R u85 Z1482 85),Z2252,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1749,Z2383,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3944,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,(R u121 Z1271 121),(R u57 Z2067 57),(R u120 Z2888 120)⟩,⟨⟨(R u76 Z604 76),Z4138,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u62 (R u32 Z1515 32) 62),(R u76 Z2269 76),(R Z3259 u123 123)⟩,⟨Z906,Z1771,Z2403,Z3613⟩⟩,⟨⟨⟨Z160,(R Z3964 u79 79),Z160,Z160⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R u120 Z2679 120)⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,Z1325,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z650,(R Z1579 u27 27),(R u101 Z2320 101),Z3326⟩,⟨Z942,Z1811,Z2437,Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
