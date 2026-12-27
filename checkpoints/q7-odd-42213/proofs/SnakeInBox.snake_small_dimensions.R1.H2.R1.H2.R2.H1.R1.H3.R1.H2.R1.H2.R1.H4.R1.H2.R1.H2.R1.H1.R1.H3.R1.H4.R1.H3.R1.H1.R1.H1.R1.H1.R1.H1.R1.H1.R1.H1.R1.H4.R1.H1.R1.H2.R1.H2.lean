import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2751910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 114912455614601) (lf 1657385143260282928)) (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 1925295) (lf 53331750363153) (lf 3547567)) (node (node (lf 29138736029715) (lf 16643981419) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 14698569883) (lf 3326269)) (node (lf 88520954929301) (lf 1614019) (lf 1062977070778040484) (lf 3359079))) (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 12175328519692063703106) (lf 16712130791)) (node (node (lf 110511187370117) (lf 136351522422836) (lf 110511187370117) (lf 110511187370117)) (lf 15906218125) (lf 5704933395) (lf 3277077)) (node (lf 86321931657363) (lf 170427658059798) (lf 53332689936415) (lf 3342663)) (node (lf 120409073868947) (lf 125907840344261) (lf 8781695141208057757862) (lf 3408241))) (node (node (node (lf 13221666949) (lf 15301640222) (lf 13221666949) (lf 13221666949)) (lf 783718705347707014) (lf 15906513101) (lf 136905708339384)) (node (node (lf 9961593105864873607183) (lf 16644595832) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 16040452239) (lf 117112149942421) (lf 3309861)) (node (lf 6641530511650192507012) (lf 12685107379) (lf 1585320401457348688) (lf 3490133)) (node (lf 10478164998020038606860) (lf 56630687899719) (lf 1049465172316979368) (lf 3187075))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 6789194545579406164104) (lf 14027448463) (lf 2105593)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 135804653068439) (lf 3326251)) (node (lf 5838725143) (lf 12685058221) (lf 1876069) (lf 3318163)) (node (lf 1288081172555022350) (lf 127007486173319) (lf 15906480301) (lf 109960827043856)))) (node (node (node (node (lf 548871) (lf 126454038577176) (lf 548871) (lf 548871)) (lf 55528088969221) (lf 8560226109437932765320) (lf 811091)) (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703013) (lf 114912858284177) (lf 3211529)) (node (lf 15944596496389) (lf 103916265447589) (lf 51133398294557) (lf 3440961)) (node (lf 6789122479188201341064) (lf 1613893) (lf 1892455) (lf 3506535))) (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 3154452519) (lf 1695939) (lf 16577781975)) (node (node (lf 110512261177481) (lf 14228676692) (lf 110512261177481) (lf 110512261177481)) (lf 3288719375) (lf 14698586323) (lf 3473689)) (node (lf 117108525670547) (lf 136901614280873) (lf 12913148743045081579550) (lf 3457353)) (node (lf 981886983818403986) (lf 125907571875973) (lf 136904835916005) (lf 3506545))) (node (node (node (lf 1006706695) (lf 16643981342) (lf 1006706695) (lf 1006706695)) (lf 26940786663433) (lf 1062963875027648652) (lf 2097388)) (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (lf 401455) (lf 117112082825364) (lf 3326247)) (node (lf 1677910035) (lf 1548349) (lf 193520556802128) (lf 3424599)) (node (lf 103914386186381) (lf 56630687883271) (lf 876643) (lf 3342715))) (node (node (node (lf 13356032135) (lf 15301640227) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 16040714383) (lf 3162371)) (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 483379) (lf 1108003719927611542) (lf 3473717)) (node (lf 83573018345606) (lf 12819316910) (lf 59930162274341) (lf 3440993)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 7449927727) (lf 126453501706256)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 647245) (lf 2023651)) (node (node (lf 110510650499207) (lf 13087703092) (lf 110510650499207) (lf 110510650499207)) (lf 7315234853) (lf 123709085556881) (lf 3211535)) (node (lf 46730922074117) (lf 846777897163571364) (lf 51132995575837) (lf 3547567)) (node (lf 828750302635278472) (lf 46734143692805) (lf 1612349146651181094) (lf 3309933))) (node (node (node (lf 4630683653) (lf 11274616862) (lf 4630683653) (lf 4630683653)) (lf 56627600613383) (lf 1679437) (lf 3080313)) (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 14698569875) (lf 3326235)) (node (lf 117108525703317) (lf 136351858458792) (lf 15101321431) (lf 3195211)) (node (lf 51129237069845) (lf 125908377182341) (lf 136904835915945) (lf 3252619))) (node (node (node (lf 2617368583) (lf 12080930868) (lf 2617368583) (lf 2617368583)) (lf 1333091880732491784) (lf 7449747535) (lf 17181802684)) (node (node (lf 10035389090457605750792) (lf 117661971955796) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288670225) (lf 52232641372183) (lf 3457321)) (node (lf 47830836387863) (lf 4094074909) (lf 1153045214564843680) (lf 3244381)) (node (lf 846764701413228684) (lf 118211393167559) (lf 1925347) (lf 85771570872336))) (node (node (node (lf 22541666164743) (lf 1335403) (lf 22541666164743) (lf 22541666164743)) (lf 876589) (lf 5436465225) (lf 3252619)) (node (node (lf 10403094675) (lf 15772418144) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 6376104027) (lf 3408183)) (node (lf 1253401) (lf 21475328048) (lf 13134568224772871192612) (lf 3539297)) (node (lf 319523) (lf 44535120453641) (lf 16040714415) (lf 10200793112)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 745551) (lf 1859763)) (node (node (lf 84122371432581) (lf 123157382692916) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 1008921229322190992) (lf 3522833)) (node (lf 46732801122309) (lf 846777897163456660) (lf 53332690034775) (lf 3293509)) (node (lf 32437673631771) (lf 97926090784102505085681668) (lf 131407277777095) (lf 3285391))) (node (node (node (lf 13221568645) (lf 13422362654) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 6241755205) (lf 141303956185273)) (node (node (lf 918828891648401540) (lf 15436636262) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 1531274456545771588) (lf 3490079)) (node (lf 99516339626117) (lf 4094124083) (lf 1008928926708973774) (lf 3342667)) (node (lf 51131384569877) (lf 1630279) (lf 128108474212521) (lf 3449251))) (node (node (node (lf 79187223900077411688054791) (lf 13422362659) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 101716168319113) (lf 7449862223) (lf 140753999085758)) (node (node (lf 6493974569610265067656) (lf 14227955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 1540282755446259734) (lf 3195179)) (node (lf 2080563219) (lf 103916399665309) (lf 6913040483) (lf 3211615)) (node (lf 1288046537603203086) (lf 118210990497927) (lf 13429720636300764741676) (lf 92368640737296))) (node (node (node (lf 40133852209157) (lf 98967321215016) (lf 40133852209157) (lf 40133852209157)) (lf 1417379) (lf 44535388905489) (lf 3350935)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 29140480991253) (lf 6376087635) (lf 3522871)) (node (lf 153933305790484) (lf 565315) (lf 130307766132901) (lf 3391845)) (node (lf 1368227) (lf 1477224663142154248) (lf 7449747505) (lf 98966247473176))))) (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 128106595147913) (lf 202317522141232)) (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 1532067) (lf 5436416017) (lf 3383707)) (node (node (lf 46730922074131) (lf 16644923512) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136010772) (lf 122060489244826) (lf 3350935)) (node (lf 101715094462613) (lf 1630403) (lf 1044961022799544484) (lf 3408231))) (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 1695949) (lf 16712130775)) (node (node (lf 110512261111941) (lf 13422362691) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488437388) (lf 6107619411) (lf 3375385)) (node (lf 99516071190675) (lf 20804059158) (lf 52232909938719) (lf 3375433)) (node (lf 102265051635858) (lf 112713432342661) (lf 9076843046387410583718) (lf 3441009))) (node (node (node (lf 13221798021) (lf 15435874334) (lf 13221798021) (lf 13221798021)) (lf 1035923583015338118) (lf 15906480325) (lf 140754200363192)) (node (node (lf 96216999387271) (lf 116561655005256) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 14295908548) (lf 3326245)) (node (lf 7822122132367603810436) (lf 12685107355) (lf 193520556818524) (lf 3539285)) (node (lf 88521223397525) (lf 47833655336967) (lf 1117020815994978472) (lf 3219847))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123428) (lf 14966972615) (lf 2105569)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 434227) (lf 1108007568553951430) (lf 3375413)) (node (lf 5838659591) (lf 12685058205) (lf 59930162520133) (lf 3342687)) (node (lf 88521223381137) (lf 127008023044231) (lf 1067481769849749676) (lf 116557896908816)))) (node (node (node (node (lf 548883) (lf 10201423896) (lf 548883) (lf 548883)) (lf 55528894341157) (lf 1044945627757707400) (lf 811059)) (node (node (lf 79791760605869320014209028) (lf 11275165736) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 4094042157) (lf 123709085573265) (lf 3293449)) (node (lf 29139004497941) (lf 103916265447573) (lf 53332555767885) (lf 3473729)) (node (lf 720660063086346376) (lf 46734412161093) (lf 61029808365607) (lf 3539303))) (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 1794255) (lf 2039929)) (node (node (lf 110512261243017) (lf 14362001475) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 14295916691) (lf 3490073)) (node (lf 117110136283283) (lf 136901614280857) (lf 123710025195735) (lf 3490121)) (node (lf 119859250946194) (lf 125908377247941) (lf 128108608659657) (lf 3539313))) (node (node (node (lf 1543577607) (lf 11274616867) (lf 1543577607) (lf 1543577607)) (lf 1333091880732508196) (lf 1695823) (lf 17181802684)) (node (node (lf 26939175854089) (lf 126457259802696) (lf 26939175854089) (lf 26939175854089)) (lf 3288703017) (lf 14295793812) (lf 3375401)) (node (lf 47830433718291) (lf 4094124085) (lf 140752589668560) (lf 3473751)) (node (lf 103914654638229) (lf 98530627489893313900199942) (lf 1007723) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 15302156388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034107016) (lf 8781650092566125265038) (lf 3187075)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (lf 417811) (lf 1108007568553853078) (lf 3506485)) (node (lf 117657945956498) (lf 21475328048) (lf 1603340847750594628) (lf 3473761)) (node (lf 88521156264080) (lf 1646665) (lf 13503516619794991923246) (lf 9664552976)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 88255274414894044026257412) (lf 745549) (lf 2023635)) (node (node (lf 92919001325703) (lf 109963242962996) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 123709085524113) (lf 3293455)) (node (lf 46732801155093) (lf 846777897163571348) (lf 12839366271999406604316) (lf 3178821)) (node (lf 828750302635262088) (lf 55530236715013) (lf 1612345298024710182) (lf 3342701))) (node (node (node (lf 4630814725) (lf 12080021534) (lf 4630814725) (lf 4630814725)) (lf 6912598055) (lf 5436448837) (lf 3080313)) (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 8043744303020015894674) (lf 3522845)) (node (lf 99516071190661) (lf 136351858458776) (lf 15101321423) (lf 3244363)) (node (lf 51131384569883) (lf 7822338331541218279556) (lf 128108608430249) (lf 3375481))) (node (node (node (lf 2617434119) (lf 548899) (lf 2617434119) (lf 2617434119)) (lf 101716168335525) (lf 5436465167) (lf 17249001711)) (node (node (lf 10035389090457605734408) (lf 123159530176596) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 401449) (lf 1540282755446358086) (lf 3506473)) (node (lf 1677910023) (lf 4094009373) (lf 1153045214564843680) (lf 3277149)) (node (lf 846763051944411276) (lf 127007486189767) (lf 1941613) (lf 9663922192))) (node (node (node (lf 40133852209159) (lf 1925283) (lf 40133852209159) (lf 40133852209159)) (lf 876603) (lf 6510223439) (lf 3260675)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 6241869907) (lf 3424567)) (node (lf 13745439023113) (lf 2621488) (lf 1603340847750348836) (lf 3309923)) (node (lf 417827) (lf 1477224663142154308) (lf 1076488969238724782) (lf 10200834072)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 876623) (lf 1728691)) (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 1728595) (lf 3490067)) (node (lf 83417800140907063963435012) (lf 3422871575) (lf 53332690034719) (lf 3342661)) (node (lf 10404369013426366930962) (lf 97926681079912863791333380) (lf 128108608413863) (lf 3309935))) (node (node (node (lf 11074117765) (lf 14227767326) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 7315497029) (lf 140754200477928)) (node (node (lf 918828892453707908) (lf 876611) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 1531274456545771540) (lf 3522847)) (node (lf 117108525670533) (lf 4094124059) (lf 1843297) (lf 3375445)) (node (lf 51131384569869) (lf 47834058006599) (lf 136904835670185) (lf 3473785))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 10134560903) (lf 10134560903)) (lf 128105521160357) (lf 14027448519) (lf 140753998954686)) (node (node (lf 7674566190327676371080) (lf 15772319828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 12617996332616565440534) (lf 3244331)) (node (lf 47830836371475) (lf 12685107381) (lf 106993846205060452603936802) (lf 3244383)) (node (lf 10551960965571011592206) (lf 127007083520135) (lf 15906676941) (lf 98965710602256))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 1532077) (lf 6510223437) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 15435915366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661720085) (lf 8255168603) (lf 3195197)) (node (lf 1261021641035644936) (lf 581699) (lf 128108474179749) (lf 3457381)) (node (lf 1466531) (lf 1477224663142137864) (lf 7315529777) (lf 10201096216))))) (node (node (node (node (node (lf 548869) (lf 123155503644696) (lf 548869) (lf 548869)) (lf 29139809902597) (lf 1044949476249747652) (lf 202317387923504)) (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1925307) (lf 6510223377) (lf 3457287)) (node (lf 46731190509587) (lf 103916265447603) (lf 53332555817045) (lf 3375425)) (node (lf 101715631349911) (lf 1728707) (lf 1062975421309026468) (lf 3424615))) (node (node (node (lf 872488965) (lf 125354795368476) (lf 872488965) (lf 872488965)) (lf 8412490009117514285188) (lf 1679555) (lf 2023655)) (node (node (lf 92919001391241) (lf 13423370312) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 5839151123) (lf 3408153)) (node (lf 117108257235091) (lf 170427658059798) (lf 52232641437727) (lf 3408201)) (node (lf 119857237680274) (lf 125908377215173) (lf 9076870068535266164902) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 876574) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 13758931085) (lf 1702428286225432634)) (node (node (lf 113811198713999) (lf 117661166649416) (lf 113811198713999) (lf 113811198713999)) (lf 3288719401) (lf 14295908500) (lf 3211559)) (node (lf 1237015) (lf 12819325083) (lf 1585320401457348688) (lf 3359063)) (node (lf 88521223397517) (lf 56629748359175) (lf 893035) (lf 3277179))) (node (node (node (lf 11208417415) (lf 15033172003) (lf 11208417415) (lf 11208417415)) (lf 8560081976655523119240) (lf 16040714439) (lf 17249018081)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 999917328870719638) (lf 3391797)) (node (lf 118207768879251) (lf 12684992669) (lf 59930162520101) (lf 3375457)) (node (lf 123705863938201) (lf 7896134315035445444742) (lf 1957999) (lf 117657408552976)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 1044949476249747592) (lf 679987)) (node (node (lf 84122371432583) (lf 136350717116456) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 123709085556937) (lf 3326217)) (node (lf 46731190542357) (lf 101716973625493) (lf 53332555767837) (lf 3506497)) (node (lf 828750302635278484) (lf 55530505183301) (lf 61029808136231) (lf 3178861))) (node (node (node (lf 4630618117) (lf 286750) (lf 4630618117) (lf 4630618117)) (lf 2751782919) (lf 1794243) (lf 3080313)) (node (node (lf 7379454313395251101828) (lf 14362894422) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154436111) (lf 14698602707) (lf 3522841)) (node (lf 86321931657349) (lf 136901614182553) (lf 15101321435) (lf 3539273)) (node (lf 1286173) (lf 117111747289221) (lf 128108608659625) (lf 3359091))) (node (node (node (lf 2617319431) (lf 11275624488) (lf 2617319431) (lf 2617319431)) (lf 1333088032240467976) (lf 5436465223) (lf 2097340)) (node (node (lf 44533509398543) (lf 13422649416) (lf 44533509398543) (lf 44533509398543)) (lf 3288702993) (lf 1761367) (lf 3408169)) (node (lf 17044108140551) (lf 4094124061) (lf 123709957996704) (lf 3490135)) (node (lf 720662262378037388) (lf 98531217785703672605851654) (lf 1941739) (lf 3383707))) (node (node (node (lf 1122313) (lf 15435874339) (lf 1122313) (lf 1122313)) (lf 385069) (lf 1712209) (lf 3195139)) (node (node (lf 82814444134824463330082835) (lf 126458870415456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 9076798001593970114710) (lf 3522869)) (node (lf 117657945956486) (lf 21475328048) (lf 1603340847750594596) (lf 3490145)) (node (lf 123156108116112) (lf 44535120453701) (lf 16040911055) (lf 136349106503696)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 876621) (lf 2023603)) (node (node (lf 110511187370119) (lf 116560312827956) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 1008921229322191048) (lf 3326223)) (node (lf 46731190509573) (lf 828761849185206420) (lf 12839352759550854397980) (lf 3195205)) (node (lf 1269787) (lf 55531042086981) (lf 1612349146650951718) (lf 3211631))) (node (node (node (lf 10000343173) (lf 548894) (lf 10000343173) (lf 10000343173)) (lf 6912532487) (lf 6241787981) (lf 3080313)) (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 1744981) (lf 3359007)) (node (lf 117108257235077) (lf 136351858360472) (lf 14967070935) (lf 3260747)) (node (lf 33537050976269) (lf 8412634141899923931268) (lf 136904835899593) (lf 3408249))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 128104447402149) (lf 6375989319) (lf 17248936159)) (node (node (lf 114909770817679) (lf 125358553464916) (lf 114909770817679) (lf 114909770817679)) (lf 3288670225) (lf 1540282755446358038) (lf 3522857)) (node (lf 47830433718279) (lf 33538661785629) (lf 140752589553824) (lf 3293533)) (node (lf 846764701413179532) (lf 113812943986823) (lf 7315693645) (lf 9663963152))) (node (node (node (lf 40134925950983) (lf 16643981347) (lf 40134925950983) (lf 40134925950983)) (lf 10994736881380318609442) (lf 53331750395977) (lf 3293443)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 8255152219) (lf 3473719)) (node (lf 1261021641035644936) (lf 21475328048) (lf 130307766132963) (lf 3342691)) (node (lf 811043) (lf 12101424440460528091144) (lf 7449976913) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 109961632350236) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 745539) (lf 135255098540210)) (node (node (lf 110510650499205) (lf 126455917625396) (lf 110510650499205) (lf 110510650499205)) (lf 12684992653) (lf 5839167571) (lf 3178773)) (node (lf 83418980732527781374738436) (lf 20804157478) (lf 53332690001999) (lf 3211591)) (node (lf 120407060603027) (lf 97926681115943859833552900) (lf 9076870068535266394310) (lf 3342703))) (node (node (node (lf 13221601413) (lf 14362001438) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 7315628109) (lf 1153058410315186360)) (node (node (lf 1171471) (lf 1925187) (lf 1171471) (lf 1171471)) (lf 12819226767) (lf 1531270608053633044) (lf 3178789)) (node (lf 117110136348821) (lf 8254890043) (lf 53332690051153) (lf 3391829)) (node (lf 10478020865789331144716) (lf 56630151028807) (lf 1117020816129425608) (lf 3506553))) (node (node (node (lf 11208302727) (lf 14227767331) (lf 11208302727) (lf 11208302727)) (lf 128104447385737) (lf 14966989007) (lf 140753462083774)) (node (node (lf 7674638247921714299016) (lf 136353669906516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409704) (lf 122609976631495) (lf 3260715)) (node (lf 5838659603) (lf 12685107357) (lf 15504023779) (lf 3277151)) (node (lf 1288081172555055126) (lf 127008023109831) (lf 15906676909) (lf 9664225296))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 1433763) (lf 53331750395921) (lf 3449251)) (node (node (lf 1220629) (lf 15772467302) (lf 1220629) (lf 1220629)) (lf 1387141674136125476) (lf 6376087579) (lf 3277117)) (node (lf 153933305790472) (lf 680003) (lf 130307497435301) (lf 3506533)) (node (lf 1859747) (lf 114912455614661) (lf 202317522370640) (lf 13087473688))))) (node (node (node (node (node (lf 155655) (lf 125354526933016) (lf 155655) (lf 155655)) (lf 55528894308389) (lf 936859236700815496) (lf 1007715)) (node (node (lf 79791760533807327459983364) (lf 125355600674856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053944579064430754) (lf 123709085573321) (lf 3178761)) (node (lf 46732801122323) (lf 101716973740181) (lf 53332555816989) (lf 3408193)) (node (lf 101715631349909) (lf 1859779) (lf 1062977070777794724) (lf 3457383))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 1794253) (lf 2023639)) (node (node (lf 110511187435657) (lf 14227767363) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 14430150867) (lf 3424537)) (node (lf 99516339626131) (lf 101716973658265) (lf 12913153249393756454942) (lf 3424585)) (node (lf 119859250954395) (lf 117111478853765) (lf 9076870067985174806694) (lf 3482023))) (node (node (node (lf 1105927) (lf 1925150) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 15906480269) (lf 17248919741)) (node (node (lf 113261375774854) (lf 123158724870216) (lf 113261375774854) (lf 113261375774854)) (lf 3288719377) (lf 117112082825364) (lf 3309863)) (node (lf 17044108140563) (lf 12550824091) (lf 193520556818512) (lf 3408215)) (node (lf 103914654638235) (lf 56630687948871) (lf 909419) (lf 3309947))) (node (node (node (lf 13355901063) (lf 15033720928) (lf 13355901063) (lf 13355901063)) (lf 8560118005452542083208) (lf 16040845519) (lf 17249018081)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 1108007568553951382) (lf 3424565)) (node (lf 118207768879239) (lf 851282596235411612) (lf 55531981545509) (lf 3408225)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 7449927759) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 10469228572) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 1044949476249731208) (lf 1666398938913718322)) (node (node (lf 92918464454791) (lf 12080144436) (lf 92918464454791) (lf 92918464454791)) (lf 4094009381) (lf 114912724066449) (lf 3293453)) (node (lf 29138736029701) (lf 103915996881045) (lf 53332555702301) (lf 3522881)) (node (lf 828746454143238280) (lf 55531042054213) (lf 1612349146651181126) (lf 3244397))) (node (node (node (lf 2483200005) (lf 1335326) (lf 2483200005) (lf 2483200005)) (lf 6912548903) (lf 1053962173398220994) (lf 3080313)) (node (node (lf 9887797121270329483268) (lf 15033172035) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 14430134419) (lf 3293467)) (node (lf 99516339658901) (lf 101716906541208) (lf 123710025162959) (lf 3162443)) (node (lf 33537051025429) (lf 125907840311429) (lf 136904835915977) (lf 3391859))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 1333091880732508168) (lf 6376005711) (lf 1933500)) (node (node (lf 10035389090457605750796) (lf 136352864600136) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 401453) (lf 52232641470535) (lf 3424553)) (node (lf 2080579607) (lf 4094074925) (lf 140752589668512) (lf 3539287)) (node (lf 846764701413228692) (lf 98531217821735768159698950) (lf 1958123) (lf 83572547584016))) (node (node (node (lf 40133315338247) (lf 15436374118) (lf 40133315338247) (lf 40133315338247)) (lf 483373) (lf 53331750412361) (lf 3227907)) (node (node (lf 10134659219) (lf 15033262176) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 1794139) (lf 3359031)) (node (lf 117657878806662) (lf 2621500) (lf 1603336999258325028) (lf 3514795)) (node (lf 303139) (lf 40136939708425) (lf 16040911023) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 647235) (lf 1859795)) (node (node (lf 110512261111943) (lf 117659824472116) (lf 110512261111943) (lf 110512261111943)) (lf 12684992677) (lf 941365585509941392) (lf 3457297)) (node (lf 46732801187861) (lf 846776247694688404) (lf 1826911) (lf 3227973)) (node (lf 17044376608787) (lf 55531042021381) (lf 135805726957799) (lf 3260783))) (node (node (node (lf 11074084997) (lf 1597470) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 7315529805) (lf 141303956299961)) (node (node (lf 112710479093893) (lf 15435874371) (lf 112710479093893) (lf 112710479093893)) (lf 12819226791) (lf 51132995510293) (lf 3440927)) (node (lf 117110136316053) (lf 1531963) (lf 14967038159) (lf 3293515)) (node (lf 51129237020685) (lf 8412670172895966150788) (lf 136904835899561) (lf 3424633))) (node (node (node (lf 4765048839) (lf 1597603) (lf 4765048839) (lf 4765048839)) (lf 101716705222821) (lf 7449731143) (lf 140753999085790)) (node (node (lf 114910844690577) (lf 126458065109076) (lf 114910844690577) (lf 114910844690577)) (lf 401425) (lf 1540278906820018198) (lf 3162411)) (node (lf 5838675991) (lf 11658617006051033448476) (lf 1859683) (lf 3342685)) (node (lf 52228882882575) (lf 127008023060679) (lf 7315693613) (lf 10939924496))) (node (node (node (lf 22541666164741) (lf 16644333688) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 5436448841) (lf 3326211)) (node (node (lf 12013756563) (lf 15301697636) (lf 12013756563) (lf 12013756563)) (lf 33538661834773) (lf 6241869851) (lf 3506487)) (node (lf 1261021641035644936) (lf 1597507) (lf 130307766132933) (lf 3375461)) (node (lf 1351843) (lf 1477220814650114056) (lf 7449976881) (lf 92369177608216)))) (node (node (node (node (lf 1597587) (lf 116558702215196) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 876635) (lf 2040055)) (node (node (lf 92919001325701) (lf 12080472116) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 6107603027) (lf 3227925)) (node (lf 83418980840616371454885892) (lf 20804157462) (lf 53332690001951) (lf 3227975)) (node (lf 120409073885339) (lf 117111747322053) (lf 9076870068535266394278) (lf 3375473))) (node (node (node (lf 11074183301) (lf 15033171998) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 14027432133) (lf 140754200477880)) (node (node (lf 9961593105863934074886) (lf 16643981379) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040583343) (lf 1531274456545656852) (lf 3195173)) (node (lf 117110136283269) (lf 12819341499) (lf 1585320401457348688) (lf 3473749)) (node (lf 10478164980977407000588) (lf 43435608825863) (lf 1117020816129425576) (lf 3539321))) (node (node (node (lf 13355786375) (lf 14228414548) (lf 13355786375) (lf 13355786375)) (lf 128105521225897) (lf 16040730831) (lf 135255903944894)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409680) (lf 122609976533143) (lf 3309867)) (node (lf 2080563207) (lf 103915996946589) (lf 8634112179769926238370) (lf 3293535)) (node (lf 1288081172555055118) (lf 118211393151111) (lf 130307497500845) (lf 13087408144))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 1532079) (lf 6510223433) (lf 3514795)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125460) (lf 14967070875) (lf 3309885)) (node (lf 153933305774088) (lf 811075) (lf 1062977070778040516) (lf 3539301)) (node (lf 1351717) (lf 128107132035271) (lf 202317522370608) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x134a322c5cb0c89 0x1ee43b449058782 0x86418c49078d4e 0x127426a49098272) (w 0x24362d984089217 0x1362487c7cb0ef1 0x244635186830e8a 0x147c26c491382fa)) (q (w 0x245e08982fe922b 0x14dc271491985c6 0x1f343a2491b8c4e 0x1bba48fc723123b) (w 0x248e35189218f9a 0x24961718179063e 0x55c0bc49278226 0x86c10a85e29253))) (q (q (w 0x186c2608443062e 0x24b630986569257 0x70e0e180f10345 0x754497c3430355) (w 0x24743514931839a 0x24d630684d49267 0x58449bc2e3063d 0x24ee31384e69273)) (q (w 0x96618b82590625 0x127449ec16109ad 0x139430984ea927f 0x13ae29783d109cb) (w 0x250609f83a7098d 0x18341a8810b05fd 0x24560a889149287 0x19224a2c2b70485)))) (q (q (q (w 0x252645089478cc2 0x163a4a5c3290c81 0x4dc262494d8ab2 0x25462dd8642929f) (w 0x1f3439d4953865a 0x1f2c38349558e8a 0x25663e1873092af 0x183a4adc7cd0ec9)) (q (w 0x22323d6c6830f5a 0x19324aec3270656 0x18ea4afc66306c2 0x1ee437349618cc2) (w 0x258e1ec806a8dcf 0x25963c387a70e95 0x15ba4b3c9210dc5 0x1f2c39e49698c12))) (q (q (w 0x20324b6c76712d7 0x25be3ff88070b6a 0x1d124b8c5b90afd 0x15062a0897392b6) (w 0x1db24bac3d70b45 0x25e638689778ede 0x1b924bdc3710a8e 0x13a24abc36b12ae)) (q (w 0xe7c261497d87ae 0x21e419688a092ff 0xf64272495d92ba 0x260e19489509303) (w 0x19324c2c5311301 0x248438249878cc6 0x1c2437383029313 0xe7c26546e786d6))))) (q (q (q (q (w 0x2636377831c9317 0x193a4c7c2e30601 0x4dc43c49918ba6 0x1f343cf49939102) (w 0x4dc46e49958f02 0x26241b949979142 0x266e09b818e9333 0x1db4318867f0f79)) (q (w 0x267e3b28546933b 0x108436f87610e6d 0x188c31f49a184ea 0x269646788c51347) (w 0x4ac4d3c2ef0625 0x26ae1ec80209353 0x1b8613a86790dc1 0x26b637287cb0f69))) (q (q (w 0x26c64c789af8c62 0x15ba4d9c4a70989 0xd8c32649b58c16 0x26e64bc8372936f) (w 0x10fc20649bb8a8e 0x1f2c37249bd8816 0x21dc4608020937f 0x27063b786ea9183)) (q (w 0x12f418089c38e82 0x1dec3d3873e938b 0x27262b784bd138f 0x12fc4e5c96d0a91) (w 0x1d063b78740939b 0x273e30f86610c79 0x20fa4d5c3831355 0x7e413349d183ca)))) (q (q (q (w 0x174c32849d383ee 0x1c243dc87b693ab 0xdcc4ecc62f13af 0x27764b587b493b7) (w 0x26024efc631097a 0x1f343c049e18a56 0x279630684bc93c7 0x18fa36fc6df04e9)) (q (w 0x67428149e78c3e 0x277431649e98962 0x20bc41b802093d7 0x27b64c4836e906f) (w 0x27be34186ef0641 0x1b9a4c6c6831319 0xdba373c20705a6 0x27c6372867b0e0e))) (q (q (w 0xd4417189f385fe 0x62a4fbc10b13eb 0xb4c1ba49f9814e 0x2004195889493f7) (w 0x1b943e586cc93fb 0x81c16982fd0496 0x280616b837493ff 0x1c22501c12d0325)) (q (w 0x1d3a502c6cf0f72 0x281e37c84db0d02 0xbfa504c3a50b05 0x147c3f84a0b8c1a) (w 0x10844ac8794941b 0x28461a88374941f 0x1da4509c7b90e4d 0x285e2a383f9142b)))))) (q (q (q (q (q (w 0x1fc2379c7b90de5 0x1ec43374a1982c2 0x287600686db1437 0x1b3a50fc361050d) (w 0xd6c50f4a218f72 0x3450d8732943f 0x25dc2a34a1b8842 0x151c4ad86ee9447)) (q (w 0xbf24adc51f064a 0x1ec43994a2585c6 0x28a62ed857e944f 0xdca515c34906e1) (w 0x19f633e8a2d8e12 0x176c2c04a2f8e4e 0xbc6178861c9463 0xc72519c3490625))) (q (q (w 0xd941434a3585c6 0xae40634a3786ba 0x28e6103856e8573 0x15aa33bc6790ced) (w 0x1cf43bc84b90c12 0x1dbc3a646798cf6 0x150a39ec6f70cf7 0x1d1426947798eca)) (q (w 0x49c4d34a3b8d06 0x28f6103824a934f 0x1de63a286830ef1 0x28fe28681170975) (w 0x166c520c6210c75 0x290e4bc836e8b37 0x12742694a458a86 0x292623f8548948f)))) (q (q (q (w 0xdca525c73d09b1 0xb4c1274a4d85a6 0xfe4395867f0da6 0x1cf4190467f88fe) (w 0x29462fa8546949f 0x1b4c529c76f0e55 0x295e12783f914ab 0x5f2356c6810d59)) (q (w 0x12142a34a59828a 0x2976383837294b7 0x205a52fc38f0971 0x11b42a44a61821a) (w 0x19c4337800c94c7 0x19c6041817e8cdf 0x226a532c08307ed 0xdca533c893071e))) (q (q (w 0x20c40e4a698586 0x3f425f4a6b902a 0x1b5634086d494db 0xfe237cc6810df1) (w 0x29c60418a6f88fe 0x1bb2539c113131d 0x287413a46ed8d02 0x29d650a8548943b)) (q (w 0x273253bc47f07e5 0x1b6c13a4a7988fe 0x1cce39984208db7 0xd7e1af8359050d) (w 0x1dac3d2c7a70f49 0x29f62a4860514f7 0x19f6127867d0d9d 0x1b3e2a48a1507e5))))) (q (q (q (q (w 0xfca53fc47f071e 0x9ec1b44a81871e 0x29e62868a789507 0x1b9637287cb0d49) (w 0x2072542c2d31479 0x1a043d54a87821a 0xc4a340c70f0c0a 0x44c1804a89852e)) (q (w 0x2a360a789269517 0x1aa4394c7a70e51 0x29860898a60951f 0x5fa548c0f705e5) (w 0x31c06e4a93951e 0x11fc24287e0952b 0x2a6605881d4952f 0x2a6e041807f0fb1))) (q (q (w 0x29be0418a9314dd 0x2a4e0bf89070a91 0xc8a54ec5dd0b01 0x1a0c3778a9f829e) (w 0x2a861b986838e0a 0x12e2551c96b0d49 0x19a40064aa58a16 0x1c1c1ba46698cd6)) (q (w 0x2a9e28684ba8cd7 0x1aa4554c7a70da1 0x24a449984d69557 0x2abe24e8aad82ae) (w 0x135a558c50d0a85 0x147c4194ab3949e 0x12ec5518178956b 0x2ae60a9817c956f)))) (q (q (q (w 0x1c24353c7b90d4d 0xdcc55ec1791577 0xdcc2fc8548957f 0x2b0e30683209583) (w 0x55c562c14f1079 0x2b2603c817e958f 0x166a565c70506e9 0x2454418459b8cc2)) (q (w 0x2b3e0fc8240959b 0x2b0c26b4ad180d2 0x2b4e1d885829587 0x5f256ac60d09ad) (w 0x2b661ba8ad79576 0x43c0bf4adb8106 0x1aac4e082fe95bb 0x25cc2a349c182f2))) (q (q (w 0x2a3c0be4adf89b2 0x2b860808178951f 0x132a571c1511071 0x20c4184ae58762) (w 0x1c341b74ae79072 0x11fc521854895d3 0x38405a849495d7 0x1522576c1e301b2)) (q (w 0x2bbe1b9897992f2 0x2052578c47f15bd 0x1bd451a4af38a1a 0x2bd654286d10f4e) (w 0x1bbc57bc7cd0d95 0x256e0b0895a8ddf 0x127428689cb147d 0x2be619686409397))))))) (q (q (q (q (q (q (w 0xbf257dc32d0c85 0x1de426c49f193e2 0x2bf625384e68ef3 0xdd257fc3470c39) (w 0x25643ac45fb8bf6 0x64a4acc5290842 0x1c341ba4b018156 0x15243b6876f1607)) (q (w 0x290e52185468edb 0xcac3204b058a2e 0x2c264b382fe960f 0x2c2e1b989890645) (w 0x248e191892302f1 0x1b443d386a902fd 0x116c2a64b0d849e 0x2c460868aae961f))) (q (q (w 0x5f2589c5d30b01 0x1b4636887a70d52 0x2af41ba4b15849e 0x2c5e25384c6957b) (w 0x15b258cc161107d 0x2c761808b1b8c16 0x93a586c0831619 0x18242c74b1f8106)) (q (w 0x130a591c4d71643 0x192a592c63f0c26 0x15742d14b27852a 0xa1a594c6210b52) (w 0x14ac2714b2b8bde 0x25a425e4b2d895a 0x255425d4b2f871e 0x1dbc3c44b319216)))) (q (q (q (w 0x5de35681769667 0x190238ac7c30e29 0x2ccc3954b358b6a 0xbb411283108e57) (w 0x7fc18c4b3384f6 0x2ce63048592966f 0x1e8a59dc5af0c81 0x1e142ff8b3d8f72)) (q (w 0x1e242c947858b22 0x2acc3a6860b0ede 0x12342aa474d89ae 0x271e4e3856a967f) (w 0x12f23c3c7a70f0d 0x2d061f5849d14ce 0x1e025a1c52b0a9d 0x284501478195ee))) (q (q (w 0x2bde1dc85a69407 0x2d1e1138b458bca 0x1dea5a4c5e50cad 0x16a4320477b8f4e) (w 0x4bc18c4b4b8c42 0x181459e8726969b 0x2d3e59c84d68e4f 0x13545a8c91d0f65)) (q (w 0x101a5a9c49d0c5a 0x3f459b4b558712 0x18b44ee84ba966f 0xadc032824093bb) (w 0x2d5e02f85a28483 0xc425acc137098d 0x18942d14b5b8c32 0x2d7e1c483fa96bb))))) (q (q (q (q (w 0xc525b0c48307f5 0x11042aa4b638c32 0x19de33b800c96cb 0x13925b3c52b09c9) (w 0x2041fd4b698a62 0x2db61e0874c96d7 0x12f425c81b103b9 0x1f343dc873b0d6e)) (q (w 0xe3c26a87450e92 0x15642c846b7893a 0x1d261ed840c8e8b 0x1eda3dcca890629) (w 0x14c449d47b7967a 0x44007816e9513 0x1c3e388870e82df 0x15642c94b3d86e2))) (q (q (w 0x5aa5b8c3c116df 0x2cc20b5c16d002e 0x1c4435d416d893a 0x2cc62bb86488d77) (w 0xe6c2108a270e2d 0x2dce3878372944f 0xae25bac1611085 0x7e4120406180c2)) (q (w 0xae60fd82f28483 0x17ca179c38307d1 0xe0c1f343e98b9e 0x157e1c3855e87cf) (w 0x12ca1f2c38307c9 0xe041db44b3870a 0xece1c083b2876f 0x90a1dac3810769)))) (q (q (q (w 0x17342f1424383f2 0x8960fb82248bc7 0x2512111c1f70445 0x188c31d45f383f2) (w 0x2a461a38a90928b 0x8da2ecc5c50bb1 0xde41ce423783e2 0xe6e1bc839a873b)) (q (w 0xf3a1e5c37b0795 0xdec1e643cf86f6 0x83e0f7820e879b 0x17aa1ccc3790731) (w 0x17242ad45eb8b8e 0x8460f782108ab7 0x2cea109c1ef0425 0x5841914b3b8c42))) (q (q (w 0x2c963338b2496ef 0x2cca593c361164d 0x17344954b338506 0x19d633a800c9257) (w 0x32336c66d0019 0x1a1402c400d8ce6 0x3b634d80ec80b3 0x9d2339c6d704e9)) (q (w 0x1b7413a46858db2 0x1a6e397842084eb 0x108236bc7310841 0x1cdc21046d98e6a) (w 0x108639c84208dbb 0x156a397c7750ab5 0x1ebc307455b8ee6 0x1cc63e286448c1f)))))) (q (q (q (q (q (w 0x191239ac7c90c89 0x1f3435a46458f8e 0x183e3e5860e8d6b 0x16234bc7a70d2d) (w 0x1dbc35540598f4e 0x1ae63b786b88d57 0x1aca076c76f01d9 0x1c4434c46b38e22)) (q (w 0x19ce3e086728d33 0x1afa34dc7c10d35 0x1f0c37d46bf8f86 0x19b63e1866c8df7) (w 0x1b5a342c7c30d09 0x1ec434f46d78f86 0x1c463d887168d3f 0x1e5a38bc7b10e3d))) (q (q (w 0x1e64006471f8f32 0x9d63cc8274801b 0x1a2a36cc7990db1 0x1d84347468b8ec2) (w 0x1a4e3b086928d1f 0x1c62357c7610d5d 0x1d843aa47198ec2 0x1ce63b0875e8e6f)) (q (w 0x1b7233ac7610ce9 0x1c0c34a46dd8ec2 0x1b0e38186c28d2b 0x1b22358c7030d61) (w 0x1c0c34646c98e06 0x1c0638187008d1b 0x82214c4290041 0xe040104385870a)))) (q (q (q (w 0xdde1bb80208703 0x821c1c3830041 0x10940104387870e 0x10b62168020884b) (w 0x82381c87d0041 0x22940104755916a 0x1d8645480208ebf 0x823b7c8ad0041)) (q (w 0x1ff401047739172 0x1e5e45880208eeb 0x823ccc8910041 0x206c01047a78fbe) (w 0x7e00f842e8043 0x10ba3d7c857085d 0x6c2174015802a 0x10be43987ae8037))) (q (q (w 0x2a422afc1fd0abd 0x21541bb47af83f6 0xe1e0fe838686ef 0x156a397c1f50e5d) (w 0x2134381455b83ea 0x1d5643587548e07 0x1d823afc85b0ebd 0x218c3b7476190be)) (q (w 0x1dce43787728edf 0x1e5a3bac7f50ee9 0x21443cc479790ce 0x1e9e3eb87a68f33) (w 0x2c72010c8130041 0x174c2c247b1840e 0x1f0e4ec83748f83 0x1f1649c898906d5))))) (q (q (q (q (w 0xbf23e3c2070ae5 0xe123e4c207136a 0x131426584ab074e 0xb9c1728a1c8f97) (w 0xc0c17f82050f9b 0x1ee401b82248faf 0x243c3e447df862a 0x7c46047c9937e)) (q (w 0x1ff648180150036 0xc7a40dc161063d 0x14cc00d48578df2 0xa7c32648738a5a) (w 0x110c448c5e310fb 0x22a632484cb114b 0xb8c31789ad05fd 0x22c64eb836e915b))) (q (q (w 0x45c4ef48b58c62 0x49409a87029173 0x275e1a888b4936b 0x1714146843b1341) (w 0x2272548c56d0ade 0xda258ec8930782 0x2de632b865b057e 0x136425283c30cdd)) (q (w 0xb5c4ed4b7b89aa 0x2246448864896fb 0x229632488a50985 0x24e23e2c3510f89) (w 0x1812584c2e31612 0xd441b74b7f8f6e 0x2e0e0a788489703 0x92a5c2c95705f9)))) (q (q (q (w 0xaf406c4a05940a 0x127c50d4b878566 0x43425f4a1b8942 0x2e2e2868a489713) (w 0x27325c6c47f07f5 0x12fa5c7c50d021a 0x2e4e0bf8b919546 0xfea5cac50d021a)) (q (w 0x11ec53e4a7594ea 0x1a9c5164b978baa 0x2e6614d85e2945b 0x13b25cdc0711435) (w 0x279417f4b9d8a2e 0x28725cfc9bf12d6 0x38a115c22b0462 0x5243374a1d80da))) (q (q (w 0x2e8e3878a4c9743 0x23745d2c6350f7e 0x11cc23d8420974f 0x2eae2ea85fc9753) (w 0x1d125d6c10902fd 0x26443024baf845e 0x2ece28d85429763 0x2ed62f285170cad)) (q (w 0x2ede2e285c70bfd 0x2ee60f881ef0495 0x5fc25d80771735 0x17625cdc50d021a) (w 0x19da3c8c6dd0f22 0x5f4088810302a6 0x40c0bc4bbb82fe 0x1c433b4bbd8292)))))))) (q (q (q (q (q (q (q (w 0x2ef45dd8bbf80ee 0xba40a4831e9777 0x8b411486e10cee 0x94412782090406) (w 0x2f06175831e977b 0x2efc5de4bc38292 0x2aa43dd4bbd9786 0x2efe43a8bb90c6a)) (q (w 0x24045db87b70c69 0x2f1628284b88f6f 0x15aa5e3c6270cb5 0xde41bf88b313aa) (w 0xc6c2b3860e9793 0x2f2e0be8251049e 0x5e25d9c5051765 0x19dc5e6c103028e))) (q (q (w 0x2f4629a87fc979f 0x12ec5e9c60d063d 0x1a94351896b1242 0x15ba5eac14f02f2) (w 0xdfc45984bd166e 0xc7a59bc37d06f2 0x2f2c189817305c2 0x13ec07e81110736)) (q (w 0x127c2a184bb0972 0x2eec38d8ba90a0a 0x9140b88335166e 0x1efc36a86ad0df2) (w 0x25dc3da890f12d6 0x11ec23f86350f7a 0x1e943db8bbf1762 0x1ede5d386350f76)))) (q (q (q (w 0x2eec5d48bb31091 0x1c2438686a712ee 0x22fc480887506e6 0x1c2c3d28bb0966f) (w 0x2cde59b8bbf86e6 0x1bf61ab82750df9 0x2ea25cbc50b172d 0x2cda5e5cbb3179e)) (q (w 0x1a823dbcba70f6e 0x4f4262400d801a 0x2cde11785928d43 0x2e9e095813f06ed) (w 0x26aa5e7c3d11235 0x131427180f1027e 0x25fc3fe85350a06 0x189c2538877179e))) (q (q (w 0x233c23f8bbe97af 0x4fc2624bbf97ae 0x276c5df88e897b3 0x3fc33a47b78f6e) (w 0x2f6e2398548977f 0x2e6e5cb850d1736 0x2f7612885690c09 0x2f7e041847f07f6)) (q (w 0x1f0a59ecb3d0f7d 0x2f8e3db8be18692 0x233c5cd8bd711b9 0x22fc480887517be) (w 0x284c3d2897711f2 0x1c344b586a71442 0xdd438387090e16 0xd8c5f188e91056))))) (q (q (q (q (w 0xfea3dbc7b70692 0x15225f1c083071e 0x171c2fe4be588f6 0x2e825f4c5c517cf) (w 0x53c18f4ba182a6 0x2fb635d81dc97d7 0x151a3dbc2d30f6d 0x2ea4210860308b2)) (q (w 0xba43074bef976e 0x2fce313865e97e3 0x1a825fac3350631 0xde425c4bf7894e) (w 0x2ecc41c4bf986fa 0x18a41eb84e297f7 0xdec1bc8a6497fb 0x30062e4856c97ff))) (q (q (w 0x7e42e782bb143d 0x301615383229807 0x164a006c00d023d 0xa9c3a2411f80aa) (w 0x4440bf4c078556 0x1dec3dd4c0980ee 0x1564319856d1817 0x12fc1ca8a1a981b)) (q (w 0x163a607cbf90976 0x47a608c45508b2 0x1ab43df411f80a6 0x3056319817d1827) (w 0x15aa60bc60b063d 0x3fc28a4c198ab2 0x1b6433787530206 0x182c2b54c1b8e66)))) (q (q (q (w 0x307e15481e0983b 0x18d2610c43d0ad5 0xf5c2ce4c239826 0x309e2ac811e984b) (w 0xdba614c363101d 0x174c3244c2b8692 0x30062e28c00985b 0x2ae2617c0430701)) (q (w 0x1dc1284ab980e2 0x129c4be4c318412 0x1aa4554824e9867 0x5fc5558250986b) (w 0x30de52987bc9557 0x30e6253813d0991 0x1392617c1f7185d 0x7fc2b94c3b828a))) (q (q (w 0x10cc21b8678987b 0x30fe1148684886f 0x31062e285c90ad5 0x310e31987870f75) (w 0x5f2622c01f0705 0x8242b74c47920e 0xb1416586de9893 0x5400d876e8597)) (q (w 0xfea473c8e7003e 0xc8a50ac547142a 0xdba625c14f0df2 0x129c2764c4d8e1e) (w 0x314624f84b8989f 0x314e353870906dd 0x152262acabb02fd 0x1e041274c5792ee)))))) (q (q (q (q (q (w 0x1aa439483fa98b3 0x31761c983f698b7 0x164a3c0c7810499 0x8bc2ac8baf08ae) (w 0x2ff62538bfc98bf 0x164c630c7210795 0x1ab44f18bbb18be 0x8bc2ac87710eca)) (q (w 0x318e3568ab898bf 0x131262fc77118be 0x19c0b48c658256 0x188c25384e709c6) (w 0x138c033816898cf 0x5c46334c6989ce 0x31ae37c878a98cf 0x2f12636c4f10a51))) (q (q (w 0x26343654bc5893e 0x31c63948a6498df 0x15641178c590b25 0x31d6330864a98e7) (w 0x31de169847f1375 0x32573c24515cd 0x5e42a181b101d2 0x1ad4353897703ba)) (q (w 0xdcc38287090e1a 0x319c28b8ae7029e 0x1c403b82f51186 0x20c16988a310b2) (w 0x174c1b18c748363 0x8bc11485eb0bfe 0x141460781730646 0x1e745f78a6b0832)))) (q (q (q (w 0x1e944bb8bbb1736 0x1c34490896b0d4e 0x1c1438387090e16 0x1c403b824506e6) (w 0x20c45188cd10b2 0x23240d882d3172e 0x53c56b41b18106 0xb4c41c837314d7)) (q (w 0x1e945ef4ad78362 0x1c243858a211426 0xb4c46a8ae786e6 0x2b9e1698ae6972f) (w 0x5fc1fd84b71491 0x1c343538a1312ee 0x2e5c1b9847f0e12 0x6c43db8c6705a6))) (q (q (w 0x26ea0d8c7b715ae 0x145c63b49bb85a6 0x6c63db8ad70362 0xc4256bc10d17a9) (w 0x2b5a5cbc1fb03ee 0xee42764ad78a1a 0x241c2a34b9b828a 0xf646224bbb82fe)) (q (w 0x248418f4bdf87a2 0x4ac1c14bef8e0a 0x25062538940988b 0x102a633c22f1615) (w 0x2b3a63bc9bd076e 0x31e62d1859d0576 0x157a63dc55f0c39 0xe420245d18ba2))))) (q (q (q (q (w 0x12144dd4039881a 0x31fe09584c698fb 0x12ea640c22f0cf9 0x1eda4b6c54312da) (w 0x25fc4484c838cc2 0x321e0a78c66990b 0x3212644c84111ea 0xafc1f44c8b894e)) (q (w 0x323e5e38657191b 0x18fc30e83050c99 0x178c63a4c918c46 0x2de4211827b06b6) (w 0x20ea649c623191e 0x2f2a643c8d7190e 0x1a9c4bb897b1812 0x1934384870d0692))) (q (q (w 0x21b43b9804706e6 0xb4c42188b711f6 0x19342868c289797 0x20d44168c5f0a86) (w 0xb4c5e5822f1542 0xe8c24784069797 0x30a600a8c09813a 0x1f4a47ec8fd0fd2)) (q (w 0x8bc55088471852 0xfac63e8bcb11fa 0x13746438c8905a6 0x12bc64985170a6e) (w 0x16bc2e88c91095a 0x322c16986230c76 0x6c664187b70362 0xe12423c34913a9)))) (q (q (q (w 0x2b9c46248fd895e 0x25824eac1b111c2 0x2b9e3db8aa18c3e 0x1c3c5e5ca2b18e9) (w 0x2ebc3c2878b0ba6 0x1e16117855905a6 0x28842c98bbd18c1 0x1c24038892113c6)) (q (w 0x179c1b9867d0e0a 0x8bc2ac82d30f0a 0xfac57385af11c6 0x22ac43087b713aa) (w 0x6c60d888e111ca 0x197a3dbc721079d 0x11542a349d586d2 0x5f2573c46f07e6))) (q (q (w 0xb1c1b94bbd80e6 0x30a64ce8542858f 0x11b44cec99d0a91 0x301e603837298bf) (w 0x138a630cbf9114d 0x110c1da4c7d8772 0x304660885469907 0x782643c0570795)) (q (w 0x8cc18e4c89829e 0x324611a83209917 0x1b7c36d86751742 0x1144226858e9927) (w 0xfca608cc1108a3 0xe3c41c4c958772 0x32660ff8314992f 0xdec1bc83f31145))))))) (q (q (q (q (q (q (w 0x327629085469937 0x83a64fc53509c5 0x27ac5fc4ca18522 0xe5c08884be9947) (w 0x16742cd859e994b 0xf9a653c61f0b37 0x1ef2654c59908ca 0x12042a34cab92ee)) (q (w 0x32be2438552995b 0x187c658c3e90cb1 0x32d6333863e9967 0x277265bc66513cd) (w 0x25438149dd893a 0x28409981929973 0x32f6259861c9977 0x195a65fc5771121))) (q (q (w 0xe3c1fb4ca99952 0x17602e8b569983 0x150c4b9c97309a9 0x330e2e9856a96af) (w 0x11fc3168cab0a8d 0x331e04c8192998b 0xe12664c4850c09 0x147c5ab4ccb812a)) (q (w 0x139c23183e6999b 0x333e31184af09d2 0x163a668c0990e05 0x892669c5e7077a) (w 0x64a2bdc0430af6 0x163a66ac18d00b6 0x335e1e08905176a 0x336633487130735)))) (q (q (q (w 0x165266dc5dd0c9d 0x2ce44824cdd932a 0x2bce57985489673 0x1c0a66fc6210c79) (w 0x151a670c121025a 0x1ecc3164ce38a3e 0x339e25384e899cb 0x18125c4c38f1711)) (q (w 0x15742cd4ce988fe 0x164a2cdc6210b52 0x129c2614ceb92ca 0x33be30f865a99db) (w 0x15ea531ca630811 0xe94261457b8f72 0x33ce03f8b6099e3 0x2c8e48e89e31645))) (q (q (w 0x77215ac2b50cb9 0x271c25e4cf58366 0x33e62ac856c99ef 0x12ea67dc4a316ad) (w 0xc7227cc4f109f2 0x135a67ec1f103e6 0x1fc3ee4cff82ae 0x66a680c1e702fa)) (q (w 0xb340ec86df0d5e 0x5f43ee83730196 0x32e40c885303ce 0x33fc681cb510c61) (w 0x341e1be837b1a0b 0x277a684cc0b0c59 0x342e1bc837d0226 0x18c4686c9210f65))))) (q (q (q (q (w 0xb8c688c31f1a1f 0x34562ae861c9a27 0xc8c1fb824906e5 0x1df438786f914a6) (w 0x34544598a390efe 0xcb4271887b07ce 0xdec68988bf0c46 0x926451837f06f2)) (q (w 0x1bd443d8787166d 0xdec0b4831f065a 0xbfa68bc14506fe 0x3cc68b4d1985c6) (w 0x138c1eb88b709ce 0xb8c27f85010c46 0x13fc0b484e69a2f 0x92268dc6230a02))) (q (q (w 0x345c31184e7028a 0x13fc280842b1a36 0x139c07982f50f5e 0x92631184ff0a02) (w 0x13fc28080f309cd 0x1042624d178c46 0x345c68d4d1d8986 0x926124888f0656)) (q (w 0x5e2638cc710d51 0x2e46086850d1722 0x18fa68bc96b0971 0x9243118d1b8cc2) (w 0x347e35681788493 0x34861a48919111d 0xca40be808310f5 0x34965d384c49a47)))) (q (q (q (w 0x86418a82e117d5 0x20640ce883506ee 0x20c43d8179021a 0x349e2808d25114e) (w 0x34a61bc837b07ed 0x34a469380fd155d 0x140469288a71a46 0x1d3c35686f902ae)) (q (w 0xdf467f874b0e52 0x13144534d2586f6 0x5e407e81131a4f 0x1d3c3568d25111e) (w 0xdf41bd88a319fe 0x349645581570a02 0x33fc5b9cb730e9d 0x34a61be837b05ae))) (q (q (w 0x124c695c6650a95 0x34a627f8d290fba 0x34b6086850d097d 0x1314697c0f106ed) (w 0x3482698c5011a3a 0x2064330864d136e 0x25ac69888a71a5a 0x33fc3a787470dda)) (q (w 0xdec6928d29115e 0x3486455837906fa 0x34961bc837b14ed 0x34c63a58d298e52) (w 0x34ce26b81611069 0x31ea69ac37d06f6 0xcac2d785b50f5e 0x31ee280863f0c76)))))) (q (q (q (q (q (w 0x31ec4518d311a65 0x1fec1be88bd06f6 0x31ee12488ab1a42 0x20643ee82d10f89) (w 0x21ec0f281e9106a 0xcac196854f111e 0x13fc63d863f115e 0x92469087fb1156)) (q (w 0xdec67f42498cc2 0x2fb43a74c7b86fa 0x922698c4db1a43 0x4d469742498c3e) (w 0x34ce0b08ccc9a5f 0x50269bc7ad19c9 0x131426180f10082 0x341c4554d398a02))) (q (q (w 0x4ec1d384ca9a77 0x34fe0a788349a7b 0x342c5f582e90df9 0x2c40ea81e30ff6) (w 0xb2416b83490fba 0xddc1b9836f0516 0x3f440c819d106a 0x25ac63084bd0a1a)) (q (w 0x1efc3da870f0df2 0x214c1be88a70c62 0x34e20cec3791176 0x2e9c69783770276) (w 0x14040ce84c501e2 0x34e61a88818833b 0x2e026a0c2750e61 0x302c2b54d438e1e)))) (q (q (q (w 0x35161bf83790c5e 0xc5c0a781330ff5 0x87405f888f03b2 0x20d41bb869106a2) (w 0x67c0d086851032 0x214c20b8337068e 0x67e0ca80091176 0x3c407b821b062d)) (q (w 0x6b41a881a3111e 0x351e615864e8343 0x352623684931935 0x15340f381a11031) (w 0x21ec0cf87dd1a92 0xa2c16982c905ae 0x22cc61589db06de 0x294c6a385d31a8a))) (q (q (w 0x1efc3de870f0d76 0x67445784ff0c62 0x24f20cec249117e 0x34d20cfc37d06f6) (w 0x68631887b3123a 0x340c26b42499156 0x17b41e9859c927b 0x2b944594d038c4a)) (q (w 0x12ac1c285d31a8a 0xd2442a84c50c9e 0x34bc3df870f06de 0xc9c10d83189a5f) (w 0x147c0b08d209a8f 0x352e0ca8835033e 0x1a140e2834d1031 0x29434880dd01c2))))) (q (q (q (q (w 0x11b406687dd017e 0x18c43de89770a8e 0x2445d8853082e 0x2f41b7828b0586) (w 0x65435d81df0552 0x34da066c70f06e6 0x1a44342833d05d2 0x33443d82d1017e)) (q (w 0xdcc0ef828b0552 0x105c38786bb06de 0x2445d885306fa 0x18c2066c19506fe) (w 0x351c45941c58f7e 0x174c1698d4510f6 0xa9c6a042a98c9e 0xb8c51a834b0c1e))) (q (q (w 0x12f407e82a9111e 0xd241458d2f114e 0x1c3c37c896b06de 0x18c44ed87bf0f6a) (w 0xde445d885306fa 0x2fc2697c41d06fe 0x2fc61bf837d067a 0x24c2587c52f161d)) (q (w 0x7940d24d41816e 0x35365be87dc834b 0x277a61bcc370c61 0x121c2a64d4f81fa) (w 0x18a46124d518a5e 0x355616889da9aa7 0x135a6abc1e91a99 0xdba6acc37d06f6)))) (q (q (q (w 0x328c4534d5b8372 0x67c4aa8bf89947 0x7c00a83769abb 0x18c468b87b49abf) (w 0x358608b82fe9a2f 0x302e3198c0b0add 0x28e26b1c62909d1 0x88a6b2c37f06f2)) (q (w 0x2ac0c74d678536 0x25f6314897c9ad3 0x35ae1bf837b166d 0x31e2263c3a5098d) (w 0x34144554d6d8b56 0x35c65f588349adf 0x302a6b9c7bf0df2 0x86c459837f06f2))) (q (q (w 0xc4c18b833503fe 0x3c431583631817 0x215c3a74d7581ee 0x69c1a18c0a9aef) (w 0x35d407b80f10c56 0x18c207bcd2f033a 0x3dc44782e31ae6 0x34ea07bcd2f0ff6)) (q (w 0xddc68e8c0b894e 0xc5c10c83349a77 0xbb40d54d738626 0x43440c83631ae6) (w 0x1ed44b584bd01fa 0xdf46858631111e 0x1fec453862b06f2 0x34bc3fd819d1a76))))))))) (q (q (q (q (q (q (q (q (w 0x1bf207bc0f706ee 0x34ee5f88d2f8516 0x26da605cc0b0989 0x243c2b84d738cc2) (w 0x3dc33088be8ae3 0x35d60ce892f0c9a 0x26da6bcc6670c99 0x122c2a94d7b8cce)) (q (w 0x35fe376877e9afb 0x3606273846309d1 0x19326c1c62309cd 0xb8c5f54d858cc2) (w 0x36263308cee9b0f 0x67a6c5c5af1481 0xb8c40d86f70cf6 0x20d40d38363111e))) (q (q (w 0x1b34128419f8686 0x22cc3e4820705a6 0xde42018ccf0b52 0xcb443d896100da) (w 0x71c447818d0316 0x13a4078834906c6 0x69c07980f90c46 0x36141a1819f1156)) (q (w 0x77435c86ea833f 0x20d4447814f1232 0x26cc45381a706c6 0x3c40ca84e70a2e) (w 0xd0c1a480f301f2 0x2c4440c41a78c46 0x1bb448c888f06c6 0xd241bd8c7b0e9e)))) (q (q (q (w 0x69c4558d270807 0x67c3fd80f901e2 0x22fc0ce8d751b0a 0x352c45540f781ee) (w 0x1ba43bd856e81f3 0x22dc6b5887a833b 0x25ac3b38a48833f 0x2fbe5f7836e834f)) (q (w 0x28d2693c2d106e5 0xd1432d4d4b845e 0x58450389389aeb 0xdec29888351156) (w 0x223a503c51706fa 0x16a45204d8d9a46 0x36460ab84da9b1f 0x36426c9ca4d10f5))) (q (q (w 0x18ea6c8c37d06f6 0x365e3328d958c3e 0xdec4f18b490b1d 0x8bc62c4b4986fe) (w 0x16a445b82d31ad6 0x1be454f883498b3 0x36666b5822f0f16 0x19e271806709cd)) (q (w 0x366e2af8aff0355 0x13fc00b85b50b5e 0x2bfa6cec62300ce 0x130c0d483ab0abe) (w 0xf7c00d89b30262 0x5c0b384e907c6 0x188c253806709fe 0x13fc00b8d9a8abf))))) (q (q (q (q (w 0x3dc253862300ce 0x20c62c4aff917a 0x228c57f85b710f6 0x157c3fd84a71b3a) (w 0x178a2afc8bd01ee 0x193c2618aff8886 0x16a40d5827b0686 0x129c03384ff0abe)) (q (w 0x157e31180f7002e 0x359407e8317111d 0x1c94356890f02f6 0x20c62cc3f70e5a) (w 0xdec0a281670ff6 0x53c62c4d9b86f2 0x31661bc837b0106 0x77a599c32b1665))) (q (q (w 0x8a43488081017e 0xb4c51a8c3f04a2 0x22ec4298417069e 0x1aec37682fd0012) (w 0x81c3bf86f90daa 0x2ccc44782e31472 0xd0c1128c590ff6 0x6ac13d8337068e)) (q (w 0x6541bf8379106a 0x21ec07b800f002e 0x22cc2d788a30b62 0x8921a3c5170b52) (w 0x186c6cd81ab04f6 0x3c00b806709ca 0xd1c49788b310f6 0x3dc1f18623002e)))) (q (q (q (w 0x16a42d885af1146 0x140427f8066868f 0xd1e31180f7068e 0x1e2a20bc3df09c9) (w 0x21ec6b585019746 0x223c6b988188d23 0xdf425e8113021a 0x346a497c73f06f2)) (q (w 0x24bc3fd8b33865a 0x14c4457492f8c46 0x228c49787291a4a 0x243c5e4492f8b76) (w 0x6a42c783650f06 0xafc21585e5050e 0x2f1c6ba8c8f0cae 0x22f442a837b0cc2))) (q (q (w 0x24bc45b862306fe 0xd1c45b86910b6e 0x3dc00b855f114e 0xd1e31189608353) (w 0x157e31184a700cd 0x774348c6b90ded 0xd1a497c14f17d6 0x19427441a98352)) (q (w 0x196c2f7836892c3 0x19943108d750cae 0x20d40b08d309747 0x6541be837b0a2e) (w 0x6a44558ba3178f 0x22bc0d480f89747 0x247c67f40f99746 0x2f2604183f71747)))))) (q (q (q (q (q (w 0xca4195887b0ff6 0x30fe1bc837d06f6 0x12f262cc5af0c75 0x34c61bc837d0226) (w 0x34a6694874b1a69 0x184c326830b0989 0x18ea6bac63b0c86 0x192426586130aee)) (q (w 0x9fc1a28cb29b37 0x155427f845d0356 0x152a1a2c0170a9e 0x10ac21384ff092e) (w 0xfca0d2c1a503d2 0x1ca45e3854b08da 0x6943fd8cff0e96 0xdec1f58667068a))) (q (q (w 0x22bc00b837906fa 0x323432d41a59156 0x13fe30f83458cae 0x22bc5e3854b090e) (w 0x199c45581a51146 0x3e40d480f7115e 0x1be41178b76834b 0xdf428f84db0e9e)) (q (w 0x223a5e3c16106f6 0x21ec4a883291272 0x136c3a786f9178e 0xdec41a81610a3e) (w 0x22dc0d488ab06fa 0x228a07cc1a501f2 0x6a445580f91a52 0x349207cc661034a)))) (q (q (q (w 0xd4417f41a5986e 0x22fa4a8c2e30353 0x2f1e07c81a18342 0x34ba61bcbcf0035) (w 0xba41b9836f055a 0x214c54f8beb03b2 0x1aec37c870f1176 0xdbc6028d3a855b)) (q (w 0x1c3c45d885306e6 0xab441a4cb38df2 0x26cc4538b911a62 0xde431887b512d6) (w 0x3f45e388ab032a 0x3e445f86ad02f2 0x3e445f81c50ff6 0xab6253897e838b))) (q (q (w 0x7163fd8d3f0389 0x129c5c8c1310989 0x34be1718d369a53 0x20d2698c37f06fa) (w 0xf642728517019a 0x18c43df81a51146 0x2f1c45581c502ce 0x33607c88bf01ee)) (q (w 0x5c0d18343130d 0x71633188ae81f3 0x153c69bc1c70c99 0x33445780f9038a) (w 0x334457853101ee 0xc7a066cbc71156 0x153a07bc1dd0d22 0xd4445640f98cc6))))) (q (q (q (q (w 0x2f1e171860e838b 0x356269dcd0f1271 0x101a5a8c63116a2 0x34026acc48d0742) (w 0x86c18a4d019a7e 0x36761d284ca9a7f 0x2fc40654d9f826e 0x1f740a7836f058e)) (q (w 0x43440c81e7106a 0x1ab435d896b097a 0xdf43df87b50e1e 0x10741bc800b1176) (w 0x1efc0a78d1e8017 0x35aa065c633106a 0x2fc645b887b1886 0x48c17784af01f5))) (q (q (w 0x278400d40fb82ca 0x12ac26249e189d6 0x22f400d8d5e9887 0x105e0b384169a3f) (w 0x59c1ec8d5913c1 0x16e45f849e1812a 0x27841244bf18b56 0x2fc420749e1917a)) (q (w 0x140a6afc4871ab3 0x368e2568da18a56 0x36966af8d1f019a 0xbbc25886250c39) (w 0x15742c1822106ee 0x2fc42058da505e6 0xbce4f08d5f1a3e 0xbce179848d1ab1)))) (q (q (q (w 0x3ee1bb80fb0491 0x278406682f30752 0xbce25584c68493 0x278412480a101f5) (w 0xd240e740fb819a 0x12f4086881906de 0x1ed4005870f12d6 0xde41be86310f7e)) (q (w 0x15742c14249819a 0x3ec12487fa8963 0x9261bc837d1a9e 0x3f46768aad1155) (w 0x132c4f0c37d06f6 0x1fec12488a7074a 0x198c45440fb81f6 0x22ac6d08c368493))) (q (q (w 0x27841cf84c11a0e 0x92409b8ba70ff6 0x130607d80cd117a 0x22f61bc837d13bd) (w 0x278607e84c1114e 0x2fc60c983271b25 0xb541778be1062d 0x28443d87dd06ee)) (q (w 0x2fc405580a7012a 0x1c3c487856f03fe 0xde431787bf0f6a 0x3ec4598d5706fe) (w 0xd8c0e740fb93c2 0x18cc086800b1032 0x3ec3fd800b917a 0x33426088a713c2))))))) (q (q (q (q (q (q (w 0x2e066800a81f7 0x229c26284a71add 0x2e1be837b0016 0x1f740f486630aa9) (w 0x294c64d846d0906 0x3ec451862d0f7a 0x62a005c00b0ff6 0x1fea07dc14500da)) (q (w 0x32e07e81370196 0x3f406589df114d 0x2e1bc837d0016 0x229c1bc837d1a9d) (w 0xdde50087dc8197 0x1306295852f1a3d 0x153428b84d31156 0xdf41bd83771a92))) (q (q (w 0x22f405a8376917b 0x7940e681cf0692 0x294c25e81171032 0x1fec387896b123a) (w 0x1efc3da87b30f7a 0xde41be86311a16 0x32c453888f019a 0xdf445c40cb8016)) (q (w 0x111445e437786f2 0x132c0e781cd0692 0x1efc38780cd0262 0x1ef452987b3123a) (w 0x1fea065c0cb0c62 0x1be417180cb1ae2 0x2c44786310f7e 0x32c0f38d4c8197)))) (q (q (q (w 0x73629685028197 0x197622e845f0cb9 0x1c3c0658b811031 0x2c44786310f7e) (w 0x32e1a4864e8017 0x110432448b9915a 0x347c2548502917b 0xcac65b49df917a)) (q (w 0x2784503888e93c3 0x281c2a54be19a56 0x2fc600588bf0cce 0x1f744c1807d10f5) (w 0x206468081e71146 0x55c1bd8b111226 0x228c691863e9227 0x132c262839f0c26))) (q (q (w 0x244c453817901fa 0x55c3a786ad0aaa 0x244e5f087fb1b22 0x145c48985311155) (w 0x199c45f49138cce 0x223c489854b0016 0x244e00588bf17e2 0x30fc45584c10a95)) (q (w 0x35ac45b85af1146 0x79419744c193c6 0x1bb417e8d390aaa 0xb8c51c82070efe) (w 0x16a445984c1111e 0xde41228d6b116e 0x244c00588bf06fe 0x281c5a444c193c6))))) (q (q (q (q (w 0xca42d8888f116e 0x22fc31f84c110f6 0x2c45f861f0016 0x281e0ab89368983) (w 0x2c45f84c11b29 0x2c6ca88be8983 0x1fec6cc887a9693 0x223a5f0c32b0652)) (q (w 0x35ac3c586f9146a 0x22fc65b8be1045e 0x16dc4484be18016 0x244c5f0887b17e3) (w 0x244e00588bf1692 0x2f8616b84830c05 0x18fc1958bff0ff5 0x22cc43d8a39111e))) (q (q (w 0x16bc2d485b11146 0x2d2448988b70c42 0xde426087230eee 0x130600588bf06fe) (w 0x1302489c01102d1 0x130600588bf0cce 0x22425a4c4ad00cd 0x35ac11388b71652)) (q (w 0x1c8c36a89e3049e 0xb5404083f50e5a 0x122c22d88a30fba 0xde41bd8d1f090e) (w 0x125a1fac66708da 0x16d43fd8b2983d2 0xa7c45585e30806 0x193432484ad114e)))) (q (q (q (w 0xfd4215850313be 0x1304066863b0a9e 0x187c00588bf0cce 0x347a1fac00b117e) (w 0x13041fa845d0a5a 0x22fc5f8863a87eb 0xfd61fa887b0016 0xfd2201c5b10c81)) (q (w 0xfd600588bf0cce 0x1e244efca531935 0x22fc30f83f497e3 0x199c26088bd0016) (w 0x22ba005c00b117e 0xfd6394800b1a4a 0x228c2dd85af033d 0x6c20cfc78707ea))) (q (q (w 0x22bc19587fb18f6 0x223c4f383f58016 0x35ac3c1890f1aca 0x16d443d88b71166) (w 0x67c3a585bb0b5e 0xfd4310863e8983 0x13040cf874b0b82 0x2fc46b543f5848a)) (q (w 0xfd42d488b713cf 0x22bc26088a308fe 0x11fc4f343f58016 0x2c45784c11146) (w 0x28e44ef877c93cf 0x279c45b85a91166 0xdfc1bc83f5111e 0x22bc26088a308fe)))))) (q (q (q (q (q (w 0xcb44d143f58016 0x361c6c689a293bf 0x277c3fd8835029e 0x228c0cf86a90dea) (w 0x277e1fa887b0982 0x1c8c30f89e319ad 0x22dc4ef88ab1936 0x11fc1fa887b0b62)) (q (w 0x67c3a584c11146 0x2c457837f06fa 0xb4c301419f9b2a 0x241448f8c9a87eb) (w 0x13061be88a308fe 0x15aa4bec4af12f9 0x145c2a349df8bee 0x67e330819e93cf))) (q (q (w 0x22c25f8c145063d 0x32ca458c6310692 0x342c6968835029e 0x25ac3df8379114e) (w 0x2c45786310f6a 0x33b25ffc19f117e 0x22ac5ff8c37874a 0x22bc0d288a31a0e)) (q (w 0x2ffe0cf88bf0016 0x224272848513cd 0x5e40bf868b028a 0x2e9c10783d90d82) (w 0x22e4453888f0362 0x141be80fd097a 0x174c0d288a30012 0x341c4558d450bae)))) (q (q (q (w 0x25dc4b587bf0d5a 0x1ed4487856f0f7a 0xdfc00588af0c62 0x22fc5ff88b306f2) (w 0x302c45f4005833e 0x193a002c005033e 0x34b4447881906c6 0x174c00288a71a16)) (q (w 0x18c43da896b1a8a 0x22cc1bc800b115e 0x160cf88bf17fe 0x682004c3d30819) (w 0x147c2a141a1833e 0x2e9e1f384e29173 0x229c25e82fb06dd 0x15bc6a188191a52))) (q (q (w 0x1ed4387896b121e 0xde41be862f0f7e 0x22ac00287fb06fe 0x2ffe0cf88bf0342) (w 0xd8c09782a913b5 0x2ffc44780050ff6 0x328a154c19f117e 0x2c45784b50a1a)) (q (w 0x26ca605c19f117e 0x27ac45f4c3f826e 0x20642868c61033e 0x223c61f88a70552) (w 0x2c45788b317fe 0x68445580050ff6 0x67c45888be8553 0x1cc416382749167))))) (q (q (q (q (w 0x78c1a5834f0fba 0x214c45981cf06de 0x34c4066841d1176 0x1efc38783771032) (w 0x1ed44b584bd01fa 0x30dc45383790c62 0x69445180050ff6 0x67c45f800b115e)) (q (w 0xdf40d088ab0552 0x73c0f18d4c84eb 0x302c40c8363025e 0x229c0668275111e) (w 0x228c00287fb186e 0x22fc00588af034a 0x68445582a9033e 0x2e25684e6800b))) (q (q (w 0x185c2c18d670afd 0x67e09282f2819b 0x15aa0d0c0950321 0x198c32441cf985a) (w 0xaa609b831484eb 0xdde31a82d71679 0x107610d81230629 0xc5a14cc2990445)) (q (w 0x24d4190473186c6 0x5400f87608fbb 0x1d823fdc8db0036 0x23f240cc1230266) (w 0x18a427284e707c6 0x22ce24e893c90a7 0x108246dc6250b39 0x30ca47ec43d09e2)))) (q (q (q (w 0x10c111493d8c52 0x27ae2c0857f052e 0x2cf608381190ced 0x2ffe243848d0035) (w 0x24840ab8935063d 0xcfc1434c0b923a 0x30ce3268649053e 0x327a3e6c7cd05fd)) (q (w 0x1612630c627095a 0x15c26b45df8bbe 0x1ecc37c891d0642 0xf3263dc1630f7e) (w 0x2a7c4164c9b889a 0xb4c5dc86cb1242 0x242a64fc7f303e2 0x584651c6f70cf6))) (q (q (w 0x26e452d4cb39272 0x26645bb49b985ae 0x3406611817899af 0x5e25dcc2d31771) (w 0x5146804c5398a6 0x342e1c7856e9a0f 0x5fa68fc10d1a01 0x1b4609c6311826)) (q (w 0x349603e817e9a47 0x7c4695cd0f0639 0x199c4d14d3183e6 0x351669888751a73) (w 0xcac6a4cd3110e9 0x21d26a2cd451a9b 0x186c18a4d2b9a56 0x20b60b0882c9a9f)))))))) (q (q (q (q (q (q (q (w 0x20b43198d0d0641 0x351443081f303e2 0x20b66a68cb710ea 0x7cc0f886671a55) (w 0x7c4637824c9a57 0xca442581ef03e6 0x34c443a8d2b0c86 0x2184588881098df)) (q (w 0x217431183b91af6 0x124c6ba863b081a 0x20c03e88590faa 0xca44258c6f00da) (w 0x34ac41687f30c86 0x327a3eacd3110ea 0xe245924811905a 0x33fc24e856f10ba))) (q (q (w 0x1e0c3c4890f0cf6 0x21b44308b710782 0x16c44d1885910d2 0x212c19485bb0b6e) (w 0x34c443a87d51022 0x7c441687f31a56 0xc920fac1f503de 0x21b45b8878b0df2)) (q (w 0x7c430f863d0b62 0x16dc321432583e6 0xca40ab832510d2 0x1f544d188608fab) (w 0x260c42c47d58652 0x1b44cd47d58faa 0x294c54083f910ba 0xf0423f81450f12)))) (q (q (q (w 0x21a4436832516e2 0x16ec2db85b110b2 0x21840fa886503e2 0xca43ea87f31346) (w 0x2ee20fac3290c86 0x7d442586f51552 0x91419a41f599fa 0x1f5625384c6864b)) (q (w 0x151a0fac1f51a91 0x174c06547f388da 0xb5c24286050f86 0x7d43308d489023) (w 0x20b62ae8c2483eb 0x2e72425c4430765 0x18fa42cc1450772 0x12042a4485d8656))) (q (q (w 0x167c23283e490c3 0x8f41ed85a290cb 0x111c15085e290d3 0x21d638e83cc90db) (w 0x19324c1c50b17c9 0x26fc17e899b8692 0x7cc0f8831d0de2 0x19840fa884f03de)) (q (w 0x7c6055818a83df 0x14520f9c45d0aa9 0x145c3f941f5886a 0x2c961dc840a909f) (w 0x2e7655486e905f9 0x28d24bec16512f9 0x1b41fd4bb99a1e 0x7be0f78d4897cb))))) (q (q (q (q (w 0x1cba2adc37f0ab5 0x129c6c1437f86fe 0x206609b88188e5f 0x23f2612c61f1a35) (w 0xc9c20e48fd8b8a 0x31be00b8cce883b 0x1e4264fc6631149 0x189c64747918b8a)) (q (w 0x168430885a4991f 0x1076177841c8b43 0x10da2d2c4ab18c9 0x2a43f64437886a) (w 0x25c4604c65911a 0x81c4d84ccf911a 0x1414285842099fb 0x28e62ac8a389a1f))) (q (q (w 0x2efe0f78109177d 0x194468dc86d03a9 0x8bc37c8a349a57 0x1dfc2fb856c9a63) (w 0x8bc1258baf1a62 0x175c36d4d458ab2 0xc026a4c1ef0b8e 0x7bc66c4d4d841a)) (q (w 0x355e331865699b3 0x18545ac857b0551 0xcac09b863f0c26 0x248448e87dc8553) (w 0x1f764998cfe8af7 0x297c25e8b3d1a1d 0x6741804d5983de 0x5e4499890a833b)))) (q (q (q (w 0x357e19c831c9267 0x15646b2c3c10b1d 0x35ae0ab817a9acf 0x178a6b7c14b09a9) (w 0x1d642934d718882 0x135a6bac6d70eb3 0x17542b54d838782 0x3646304838d1b1b)) (q (w 0x13b2622c13f1889 0xc826c9c627095a 0x17aa6ccc15d05d6 0x1a7408d4da1855e) (w 0x6326d2c1ef0cd2 0x113c1fc4da7864e 0x84a6d4c3bb148e 0x4cc6634dab8512))) (q (q (w 0x594091818c998f 0x18bc2bd87b29b5b 0x194c30e457b82ae 0x169c2e78b2a8ca7) (w 0x7cc2a74b2b8c4a 0x36be330865683e7 0x55c0ae81631b49 0xa9c15786029b4b)) (q (w 0x36ce48787b09b63 0x17f4301828d0f21 0x19403484e49b6b 0x16c02f84e49b6f) (w 0x10ec2eb89a09b73 0x36ee0f7856f0ada 0x2cb631483d71659 0x36f60a8852309a9)))))) (q (q (q (q (q (w 0x19dc6dfc7210799 0x5f40bc804f0222 0x247467f81ef179a 0x18cc3df87b30d5a) (w 0x245a6e0c151093a 0x122c00a491785ca 0x17743244dc38922 0x185c2644dc59122)) (q (w 0x37260a8817c9b8f 0x372e2a384350a85 0x1f5a6e6c6790f69 0x7bc11547d783de) (w 0x2a460f78a908457 0x19b2334c1ef0cd1 0x7bc50d466d83de 0x19de0f786769437))) (q (q (w 0x19d2337c1ef0cdd 0x7bc36f467583de 0x1b860f786e08dbf 0x19ca36dc1ef0db5) (w 0x7bc342467383de 0x2dee0f78b7a8d0b 0x2682607c1ef181d 0x7bc16549a183de)) (q (w 0x1bf60f786fc8597 0x3260dc1ef1835 0x7bc5d0400d83de 0x324e0f78c929743) (w 0x2cf23e6c1ef0f99 0x11fc4bd41ef83de 0x48409688c0967b 0x37460a284d49b9f)))) (q (q (q (w 0x374e33a86c7046d 0x7d46eac6d90ea5 0x20b62d5882c83eb 0x9826ebc6750dbd) (w 0x89c1304dd9814a 0x377633486869bb7 0x19d43604ddf8112 0x187c6d74de18422)) (q (w 0x379623f86029bc7 0x4346f3c1571265 0x5400d87969bd3 0x1082478c8f1003e) (w 0xeec1f94deb8cee 0x11fc5134ded88de 0x37c610383009bdf 0xa86150829f03a9))) (q (q (w 0x37ce0b38db90315 0xbf417f802f1bc1 0xf0c0f7837e9beb 0x5444994df78782) (w 0x9dc13f83669267 0x147428c87329bf3 0x35861a88d609bf7 0x132a6fec38b1bd5)) (q (w 0x16721d3c3a7026a 0xf326ffc59f00d2 0x1d32700c7330e2e 0x3bc0c94e0382c2) (w 0x1bbc1274e058322 0x381e1178a9e8ddf 0x1872704c5b50b01 0x188c59a4e0b8572))))) (q (q (q (q (w 0x38363058d64966b 0xfca2bdc22f0af5 0x2e741284e0f8782 0x2d7a5cec20705c6) (w 0x19dc6df4b5f8106 0xc843068cfe9b7f 0x384e0a288569c23 0x3c602080f10705)) (q (w 0x62c09681210705 0x113c6f54e1583c6 0x55c5e98cfe9c2f 0x1ecc48e87bf0df2) (w 0x386e2538d1c9c33 0x2dbe5b784d10645 0x15b270ec02f041d 0x196270fc28f0526))) (q (q (w 0x1b45c64e2186d2 0xd2c1a786e09c47 0x389e053840c9c4b 0xf2c714c6770e41) (w 0xf0459c4e2b88ae 0xf240b18b4e9673 0x8bc5b7857a969f 0x1ecc4f187bf0df2)) (q (w 0x2dbe04182508af7 0x2ce24b0c06912c1 0x1e72716c91d13c6 0x17a44d04e2f8dc2) (w 0x38ce0ab8abc9c63 0x388271ac2fb06e9 0x173c14282810c3e 0xa164f68a068503)))) (q (q (q (w 0xa022e7c1370625 0x26546b242818cc2 0x27b629c84fe932b 0x38862eb85d51341) (w 0x2aee1b98abb1b91 0xbf262acc5506e9 0xe3c25e4e37840e 0x38ee03c8ba09c73)) (q (w 0x43c71ec1011925 0x39060a481789c7f 0x32862b78ca10ad5 0x164a721c2e90639) (w 0x40c0bd4e458456 0xe5c2b74e478296 0x30842a44e498412 0xfea725c475071a))) (q (q (w 0x124c2a64e4d8106 0x1b6c116866e9c9f 0x394e16986049ca3 0x39560a581550ced) (w 0x395e3188c0b0f65 0x151a72cc2cf06d9 0xa342fe4e5b9752 0x397e16486de9cbb)) (q (w 0x1522730c8b10c9d 0xb244d04e638a16 0x3842732c34f0696 0x38460ab804f009a) (w 0x1b12733c0570ced 0x10d43024e698d0a 0x39a673482369cd7 0xdbc14089d91205))))))) (q (q (q (q (q (q (w 0x240e61388b28503 0x369a572c13b15c9 0x24d440d4da7825e 0x19ba736c51f02c2) (w 0x8d45a74e6f82c6 0xd242e6864e969f 0xa4c30242818502 0x25a61c789688b9b)) (q (w 0x39c66b0860d147d 0x39c2739c2d706e5 0x19ba73ac6ed12d6 0x80c36f4e778232) (w 0x39e602b824e8407 0x39ee22c844f0c05 0x326a73ec1511a01 0x198c32d4c9b9c52))) (q (q (w 0x19dc1e484d69c53 0x13c46284e7f9caa 0x314638d84210736 0x12e2740c9b7104d) (w 0x240a610c3951842 0x1d4c28949038792 0x106428946d98db2 0x1d4e34680888a27)) (q (w 0x39e2741ce7d1061 0x395433b84d700e2 0x554038817c9cf3 0x31042788c1a9d0b) (w 0xe3c52f83c3086e 0x243c4b5849d17c6 0x4443de8a530f6a 0x1414399443788aa)))) (q (q (q (w 0x134c6e58543089a 0x20c2743c49d0a8e 0xd8c4c34e8982a2 0x36642e38dea9d17) (w 0x1b5a746c22f175e 0x366438e82471802 0x38447468dbf079a 0x13e421c838f072e)) (q (w 0x1be425d84bd1ad6 0x243c4b587bf0d5a 0x115469a89e30f6a 0x55c485849d19fe) (w 0x91e31987b3123a 0x44422a84371b7d 0x91c2bd8ab90206 0x33fc69a87bf0d5a))) (q (q (w 0x24740ab890b093a 0x2212123c6330f66 0x19bc6fd84379d16 0x243c2ac83c91842) (w 0x242c24e8cff1a6a 0x2054081811102ae 0x24744458929021a 0x1ab43da896b0f66)) (q (w 0x15ee12386330f7e 0x36fc52f8d0f086d 0x33fc22a8d350cee 0x4440ab890b093a) (w 0x24a408688150206 0x25ac3d9891d1116 0x18cc3df86ad0f6a 0x20c2610c57b048e))))) (q (q (q (q (w 0x15ec61083c31b82 0x33fc4858455048e 0x1ecc48e8d3502ae 0x343a123c49d0c66) (w 0x12ec28e8d011caa 0x18cc3da896b093a 0x135c02b824c8af7 0x2d4a126c15500e2)) (q (w 0x55c6804c2182ae 0x19dc6d5824c9a6b 0x149a126c6c31cf2 0x9343b184d708aa) (w 0x444081815716a2 0x1b543d9891d1a6a 0xbd412386330f7e 0x36ae61084f1093a))) (q (q (w 0x36ac687853d17cd 0x93447e87bb0f4a 0x1b5469a81110206 0x2d4417a82470f7e) (w 0x24740ab84d708aa 0x308424e86330f66 0x191632287ac97cf 0x2ae40418e071b7d)) (q (w 0x1be45f38dab9b92 0x308426b84550d5a 0x444081815716a2 0x1efc3d9891d1a6a) (w 0x9425f3c49d0c66 0xb8417482cb1932 0xf0c1bf86750f5a 0x13ec62880830782)))) (q (q (q (w 0xcd4293841f0826 0x115407e81710c56 0x9343b18c2109ae 0x444081815716a2) (w 0x1b543d9891d1a6a 0x25ac17a82470f7e 0xb2e24e86330f6a 0x152404184330735)) (q (w 0x25dc35682cb02fa 0x2d44126871b0f7a 0x34d4088810302ae 0x1efc36a87b3123a) (w 0x2f9c25c82f5048e 0x127431987b512d6 0x1efc35686f91b56 0x2d4469a81030222))) (q (q (w 0x24740ab84d708aa 0x308424e86330f66 0xac1f78a26848f 0x93626b817b08aa) (w 0x1ab42bd802b02fd 0x25ac24e84bd0f7e 0x3a0a165c6330f6a 0x13e4126437f848e)) (q (w 0x12ec25e84391216 0x91c744424d893a 0x15743128d6c8737 0x336402383c91112) (w 0xee4443887b10fe 0x115433687588af7 0x1d6616b86048e37 0xdfc08684371029)))))) (q (q (q (q (q (w 0x10cc4ce4437848e 0x19dc2108d0f0972 0x10dc28c817d009e 0x1efc356888b10f6) (w 0x40c08887b512d6 0x127426b845506fe 0x1ecc48e839b1216 0x20ca123c2470c66)) (q (w 0x82c181437f8226 0x44c741439b869e 0x91e1238ba510f2 0x1fe44028e8b0fdd) (w 0xe441dd8dea886f 0x2f9e2ec85fc96a3 0x1eb2628c2d3176d 0x19bc7434c99867a))) (q (q (w 0x14242888dea9adb 0x7a43e94dab822a 0x113422b85fc9cf3 0x8041a783029d07) (w 0x3a262ee85849d0f 0xeec1e086dd0ab5 0x3a3436e86449d1b 0x104428946458776)) (q (w 0x12f421c8cd88a27 0x8bc18e4e8f8976 0x13d419e87349d23 0x6be0d7836a8e6b) (w 0xb9c3228c9905fd 0x12f424e8e8d16a2 0x14142858d0f03de 0x35b2322c3bb093a)))) (q (q (q (w 0xf0c5a84d6d8232 0x19bc3c74e8d8716 0x3a5621d86049d27 0x39ae36c843d1cd5) (w 0xee2c2803b0531 0xa6673d84f11cd5 0x39ae5d48e950841 0x80610083550605)) (q (w 0xfda1aac15d09ad 0x3b274ac3c300ea 0x36aa076c19702b6 0x10cc2a4415b820a) (w 0x18942f78d56832f 0x2f060ae8bc09b57 0x28da143c281050d 0xa041af4a378502))) (q (q (w 0x287e1408a1e86bf 0x6a00ac2810029 0xa0400f401b8502 0x21ce1408872803f) (w 0x30ca5efc28117bd 0xa045ff4c338502 0xa061408dc297ff 0x17f430282ab0bd5)) (q (w 0x19dc0cb84209b87 0x326274bc031000a 0xa441094c9985d2 0xa4600a87988427) (w 0x178a0adc15b0979 0x75432784470542 0x192424685e28543 0x3a66331895f0a96))))) (q (q (q (q (w 0xa8274dc5230fe1 0x19d41014e9d86c6 0x3a7e4db880e8407 0x5400f801b0ee5) (w 0x210c3128b789d43 0x3a8e331898706b6 0x91e5d282470fed 0x40c1ca8e7f0841)) (q (w 0x329425d84b917f2 0x247452f8dc1093a 0x18cc3da87b312d6 0x31ea6aec49d1aba) (w 0x58c26b4dc185c6 0x115422783f29d4b 0x3aa66e081ee9d4f 0x37ba755c9551b05))) (q (q (w 0x25dc1bc899d1306 0xa426f7c62d0f7a 0x1652148c01f0036 0x37dc2ad82330bd2) (w 0x104420985269d5b 0x35762918d5c9d5f 0x1c0a758c7a50bfd 0x3262759c015003e)) (q (w 0xbb45bc458b8b16 0x3ade1898eb58c2a 0x3aa21bfc37f0fe1 0x38443374ea9893a) (w 0x1fe40818ba102fa 0x1efc35686f91d52 0x301275cc7b3123a 0x2f044ed866f02c6)))) (q (q (q (w 0x37ec75c84209d77 0xc428c851d0866 0x127425c89dd133a 0x18b43da896b17f2) (w 0x39c0b18e969d73 0x2e944184ebd89ae 0x19dc02784d69d7f 0x40c72a817d1d83)) (q (w 0x10cc2104e55893a 0x1efc356899d1caa 0xc45fc87b3123a 0x18b43da896b0972) (w 0x37225fcc9dd093a 0x127408181511d82 0x3b0e67f87f09d83 0xc8a08dcbc10235))) (q (q (w 0x399c26b4ec580ae 0x10840b08b771782 0x18642c14e679aea 0x16b42584ec7862e) (w 0x3b2e144836c9d93 0x1f0a766c2fd1bea 0xb8c17e8df50512 0xd2c1a786de9d9f)) (q (w 0x201408988989da3 0x2a440887ce9da7 0xee44ce846d080e 0x147428c8ebd0712) (w 0x3b5629287f09d7b 0xa942b685d70db5 0xc4c18a8a1f03fe 0x183c33782e105d2)))))))))) (q (q (q (q (q (w 0x243c24e85591206 0x18cc3d989e30f6a 0x196c2f78c329daf 0x3b6e3128ed99aae) (w 0xc476a8e9b1ccd 0xe5452f87ff1d7a 0x25dc3dd87a50972 0x1be43d9891d0f7a)) (q (w 0x25ac25d82470f7e 0x3a6e24e86330f6a 0x3b6a75ecec51b7d 0x3a6a762c6630fea) (w 0x14645fc4e9b800a 0x96c2054bf98a3a 0x183c1708259062e 0x1ed424e85591dae))) (q (q (w 0xb8412c425b8c66 0x36fc2d98c7b0816 0x96c46383b911da 0x219c463882306c6) (w 0xee43198247093a 0x96e3318e9e84b3 0x399c6ae84fb04b2 0x1be40028cff08aa)) (q (w 0x297c3d9891d0f7e 0x40c08680fd194a 0x12e41ca83890976 0x127431987b512d6) (w 0x37bc12cce9b17f2 0x25ac25c84bb0062 0x147424e86330f6a 0x2ddc38d4d5d8a32)))) (q (q (q (w 0x3af42fe83c90b1a 0x399c74684330876 0x1ecc48e87bf0df2 0x12ec01887bb0f4a) (w 0x18cc3da896b0972 0x336238dc4d1093a 0x3b1440483c91b06 0x145c268871b0826)) (q (w 0x12ec01887b3123a 0x18cc3da896b0972 0x135a209c805093a 0x247400284131432) (w 0x357421b81050f66 0x25ac25d82f504b2 0x104e24e86330f6a 0xb3c0b18e930bb1))) (q (q (w 0x116473d84d70bfa 0x104c2088455089e 0xc46ae8437020a 0x24743d284bb0972) (w 0x1ed43d987bb12d6 0x1417a849d0c66 0x16e4763441384b2 0x208c463821b06c6)) (q (w 0x18446ab471b91d6 0x86c2fe85830bca 0x26dc40e88250b72 0x10cc21d871b0cc6) (w 0x1be428b8e671d1a 0x1e943d9891d0f7e 0x12ec01880fd0f76 0x1ed44b584b90712))))) (q (q (w 0x183a6aec49d0c66 0xc5c33a855b05c2 0x86c1b183c30782 0x96c47588230e36) (w 0x127467f852309f6 0x2fe40028cff1aba 0xc407e87b3123a 0xe2425d8103021a)) (q (w 0x18cc3da896b0972 0x115467f425b893a 0x18cc3d9891d04b6 0x91c24e82590826) (w 0x48f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,8560329696078257004680),(5,1108007568822427798),(6,207993875794555023565875363844),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(28,1044949476249747589),(29,71335072983970160288530573),(44,128450951049373550557331463),(46,9076843046387410083975),(48,13825794191),(51,1108007568553951367),(101,1933373),(102,70126147096801536703266948),(118,1062178850868924119162109984787),(120,7342691439533838475398),(123,423365854844108822),(124,15101313184),(125,720660062951104521),(141,767606243448456851251370565636),(143,1612345298024325127),(173,56494339986559451681841626718876704774),(181,14362542231),(182,3468402264857574031380),(183,14362534021),(187,1950072384023330824),(203,1585320401323008069),(206,30528992813381748808515604),(207,1031441426146336915),(208,7416419867933875028103),(210,66526963638339),(211,187473242849353),(212,1387137825643929620),(215,1441178270984003605),(216,8412530502476195242009),(225,102265387180181),(226,66524010487828),(230,123709756686490),(231,1603422211611050052),(247,15089819494550180372486),(248,7416352313939464470676),(249,140752589545632),(250,2150165702038314504837535380291612),(256,11363433064927097757716),(257,17614319630945720442027993338986151940),(263,10773132750418941878276),(264,10773348923201055662084),(265,10773389486384832880644),(273,810742502202318980),(274,1026915284316102788),(277,2150190453584585897409895756611588),(283,10847144907794660253702),(288,105014636109975),(289,126455515504774),(291,448180237867042515053311615061),(292,125359426805908),(294,465562775817001839479646700767038520082452),(314,1933537),(320,1013429776952729733),(322,47832782774297),(323,102266259734690),(328,981897982156111924),(332,911155908990462425247439519772),(336,1026924079872188564),(340,77380439983340797851664537),(342,118211795853513),(346,1153043563149664431),(348,102266662445202),(355,21475221521),(357,2454434034650137020804559576178708),(376,1108009767241474195),(377,1031441426146295955),(402,136351858229289),(418,1153056759973920974),(419,16712007895),(426,1540278906820018195),(431,851279847053607069),(443,8120664081),(447,810731501514899477),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(460,11953868503918762827780),(461,1387164214124453908),(462,11953940565911115702276),(467,117111478493317),(473,954875284611965060),(474,1026932878649892996),(475,1026937276964839556),(485,12027664488512367419398),(486,12027736546106405347334),(487,12027736550504854511622),(498,963883583378350214),(499,1035941177416278150),(500,131407076245678),(506,202317522141225),(513,1121531562649125033),(523,999917328669024391),(526,1031423831812808851),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,986377388634980484),(535,119860593524899),(539,684599923408338968),(552,1612345298024800335),(600,1044962122512498852),(601,981902380739747986),(608,7379161553578062700611),(611,1031441426750709908),(626,122060220711062),(629,1013428127551529110),(636,1531276106215890964),(639,1153058409241362638),(640,2940969),(649,1567305453124837404),(672,1544788004811014224),(687,1121518367436087431),(696,15385071001765436489764),(701,27915816367868137580902128901337268228),(709,124825686516310671498895399),(717,136905171460325),(720,1071984270166769830),(722,14295670931),(742,1657368647431487533),(743,7859159753297432559769),(744,15436906723),(748,1639370194458083372),(751,8449626711987856973988),(753,130307430383788),(757,1648378493358686254),(761,126456656355462),(765,175929175973948),(775,1878068121400131634),(802,309074350567695746073298221320705851301286095196954630),(809,1157556511042060466),(814,140751515803838),(820,1751936540138848260),(821,27917778992),(822,1769950938648330244),(823,1787965337157812228),(824,1261048030589820948),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,15385071001765033975876),(829,3514711),(830,26391030841352),(831,3578997151558109806600),(832,176478864670768),(833,176474166648857),(834,1769972931565568044),(837,3318025),(838,3350793),(839,3318029),(840,2547999),(841,3318031),(842,3350799),(843,3481873),(844,3547409),(845,14352044320389790793794),(847,3252501),(848,117112082702493),(851,3449113),(853,3514649),(854,3547417),(855,3318043),(856,3350811),(857,3547421),(858,3383583),(859,250092300902524074243272187926),(860,3514655),(861,3547423),(863,3219749),(865,3350821),(868,3350823),(871,3579082725450735730756),(872,163279154626568),(874,3547433),(875,14499618272979467206722),(876,262472305979671133941301526556),(877,1783483730447679532),(878,14942340130748496445506),(879,1819512527466643500),(880,1842030525603495980),(882,2531609),(883,454896551270359060),(886,3547445),(887,1400645875143065608),(889,3449143),(892,3547447),(893,3219773),(894,32038784983802034472189980),(896,3350845),(897,756685010740740136),(903,3547457),(904,3252549),(906,3219781),(907,3252551),(908,3318085),(911,3285359),(915,180876911181872),(916,3481929),(917,2941257),(919,1121518367436087446),(920,815249400096071828),(921,14610298737421724516418),(922,224308627218493),(923,3318109),(924,3318111),(926,2810167),(928,3514709),(930,1612349146651205670),(932,8560329696077853819015),(934,3800421137436423536662),(937,123615321566895229081010180),(938,1026900988382969956),(940,202317387923473),(943,900800198816596040),(944,954843394345042004),(950,436899746759016496),(951,963850593599782998),(953,1035908187637710950),(954,684627416702812184),(956,3579091739247999762454),(957,3481957),(960,1616814808764809224),(962,1121456787267821609),(963,3481959),(968,32946918338680239438708780),(971,1008886589873487968),(972,810728206269186100),(978,3481969),(979,657604719426961424),(982,1860053722890649650),(983,12081062043),(984,107605761626495690282967060),(987,15053002578593220976646),(988,828761849185280148),(992,1031448572636463213),(993,8120664112),(994,391842307860848669),(995,13134568224770857803817),(996,15385039458423552778281),(997,959377232421355654),(998,51177427936563469212387987540404125700),(1002,1031442526463664276),(1003,51177427936563469212387987541813526534),(1006,1265559329550417945),(1007,68915560935102388437680265),(1017,193528073035870),(1021,981901280825409620),(1022,1117012568181407864),(1032,202318260477969),(1036,815235655193903188),(1037,170430141186079),(1046,9076870067985376272585),(1051,80273342496798),(1059,17180762173),(1061,1067469673342738564),(1063,193529013477473),(1065,8523395679379461947524),(1067,29058547734),(1068,9076766473640080891927),(1070,1153058410314768537),(1072,1585320401322975249),(1074,4990047236500344315685013342699654),(1076,74357498236005667703169159),(1078,15906668685),(1081,123710025072775),(1082,14462706763836066160646),(1086,17181810861),(1096,17181737164),(1106,140752790921426),(1108,140752790921364),(1110,66524480446484),(1112,1548409),(1113,544983389372465174),(1114,991292),(1116,1585320401323089951),(1118,17181581517),(1120,1116972980930379896),(1133,1071984270166999238),(1139,981902380337037398),(1144,1008926177124515936),(1150,15053034108739421585474),(1153,108203325431501441643225095),(1154,12618036868861838114889),(1155,2892057),(1156,6936804533563372576901),(1157,1540282755446382614),(1158,69823140833611887920095368),(1159,3416421),(1160,1265563178176659478),(1161,83573018247301),(1162,12618009843414641926169),(1163,11363577188362718978073),(1164,1387155418501259289),(1165,118211594543302),(1166,3383639),(1167,2810185),(1168,3383607),(1169,20892398829588),(1170,29138736037908),(1171,46732801155094),(1172,153937466564628),(1173,71636714075510014758789289),(1174,140753462083795),(1175,423365854844108825),(1176,8043501078399339872396),(1177,3468379745756301697044),(1178,1540282755446104086),(1179,20804182038),(1180,170430141210655),(1181,122060220809366),(1182,1040449725718405270),(1183,1540278907021344799),(1184,968391031363379333),(1185,1387154318519672857),(1186,140754200363223),(1187,2040044),(1188,129754452656180),(1189,1121531562716209321),(1190,1612349146651205702),(1191,117112082702489),(1192,169328347684884),(1193,1153058407294771353),(1194,2810197),(1195,20737130544),(1196,262472003637517751443241058334),(1197,3579060207451055112223),(1198,833250051756556328),(1199,15100977325),(1200,1108003719927357575),(1201,64987179143083960426365063),(1202,2941271),(1203,2548021),(1204,13134536690778379984932),(1205,3416405),(1206,3579091739247865643028),(1207,8596867351469420511256),(1208,8707894651363880632489),(1209,1589822351347433494),(1210,74357498236005668642955430),(1211,3514721),(1212,176478126571600),(1213,436900846270644272),(1214,1040449724912705683),(1215,117112082899145),(1216,999917328266346631),(1217,193520556744781),(1218,1013428127148458119),(1219,1843388),(1220,2629943),(1221,117111747322004),(1222,27716370470),(1223,169328347742228),(1224,1540205),(1225,6198795141428650868776),(1226,13614192578988086059081),(1227,9150274193224595308596),(1228,2547760),(1229,2097213),(1230,66526963794000),(1231,226505905651792),(1232,262470492037476332793191841836),(1233,140754200223928),(1234,9445633786827888050248),(1235,846777897163399315),(1236,959370087072440467),(1237,7933005284632488460420),(1238,3088693),(1239,2531449),(1240,66524010545172),(1241,14430150804),(1242,7859069664260307075112),(1243,17181352093),(1244,6510329873),(1245,53332622835753),(1246,1044947826982305928),(1247,3416373),(1248,2213848007114865426452),(1249,2793781),(1250,25692699239112873404039188),(1251,1535786853340037188),(1252,30528992889958886600376340),(1253,3579060210201847570461),(1254,3579082728199984545812),(1255,16712007864),(1256,725165861937872926),(1257,1044936279962443912),(1258,1108016365116539054),(1259,8120606749),(1260,2629753),(1261,991280),(1262,544986138285875220),(1263,13134581735571753304113),(1264,136904298635417),(1265,3383655),(1266,1531270607113969684),(1267,193529012559952),(1268,122060488810643),(1269,71335183677961894706446504),(1270,77380439969836048766910670),(1271,227052506890262),(1272,32988906012708),(1273,32988906012692),(1274,3557007380),(1275,3557007385),(1276,7416311777694326096017),(1277,21475328041),(1278,9187433413538822389784),(1279,3726512548007385571366),(1280,21475328017),(1281,7416419867934143488133),(1282,1445681871416770596),(1283,170430141210649),(1284,8560320698775009566884),(1285,1387154318989631508),(1286,684600476050317336),(1287,13540387581146570522690),(1288,175925417607197),(1289,3449161),(1290,3579091732649990455304),(1291,3579091732649990471688),(1292,83568722378775),(1293,262468981064678267941168398340),(1294,7674638256168252833801),(1295,103915996954786),(1296,3449129),(1297,235851754487888),(1298,169328817643556),(1299,2150183033198643116711202311913476),(1300,1044961022799618244),(1301,21476384816),(1302,2302000),(1303,2695216),(1304,1044961022799618212),(1305,828761849185075261),(1306,20804182054),(1307,103915527094429),(1308,13134545706772720951337),(1309,1860038328989663302),(1310,10920927384338698674214),(1311,12544222866021097578525),(1312,140754200363239),(1313,53332622835772),(1314,53332622934076),(1315,1540282755446382662),(1316,193520556802121),(1317,1400671166997774358),(1318,2621481),(1319,188569599918102),(1320,1585328099045417054),(1321,3514697),(1322,2695465),(1323,24181209932205710035435528),(1324,153941761531912),(1325,193520556818449),(1326,3407920),(1327,12544240884268099321929),(1328,810733700538114069),(1329,871579912770928300139842642012),(1330,12101392913613734617113),(1331,8412616116498780954676),(1332,2621617),(1333,176473696837640),(1334,1531305793096949828),(1335,3578997151558109700116),(1336,12101501001654193168409),(1337,1387155418031357977),(1338,3579082725450735714312),(1339,1477234008990990404),(1340,3579051196404717559828),(1341,3023201),(1342,486442092244631600),(1343,3726679202636424093766),(1344,12101519022650443767878),(1345,12819218605),(1346,1333121018595975206),(1347,7379400237759766667285),(1348,123709488251030),(1349,11363577184513824161817),(1350,46732801204249),(1351,180871340670984),(1352,59152694578462176571797440854736879652),(1353,3579082725447514095624),(1354,515045322516465967765447049350),(1355,109960827248721),(1356,6936696433976766767237),(1357,756683907134595081),(1358,1044961022799356068),(1359,170426852696089),(1360,2040040),(1361,2793753),(1362,12544222866021097775172),(1363,12544222866021097381908),(1364,3481897),(1365,1771072098453726330888),(1366,391858252255797268),(1367,391859901523238932),(1368,1585320401457291293),(1369,3210102802481169088534),(1370,810701265616691252),(1371,3394583760612538630164),(1372,153934379556871),(1373,391839557940879368),(1374,270242367599198228),(1375,26389956968468),(1376,1585442998144737372),(1377,12618969110135271899158),(1378,117653515739159),(1379,14361501719),(1380,1261048029516038149),(1381,27649343536),(1382,103369356119956558155415577),(1383,95668787273862),(1384,109413085282471),(1385,8560320698775009263749),(1386,1540278906014556182),(1387,436895895179730969),(1388,270242367599198216),(1389,2693494877130267500566),(1390,1261037034399662085),(1391,3579091736498750930966),(1392,1261037034399776787),(1393,900767759061950487),(1394,125908376854661),(1395,12987985061900918005828),(1396,3506236),(1397,53332488560700),(1398,4543769842966944693432111093366920),(1399,53332488618032),(1400,3579091736498281168918),(1401,106391670934711007672139816),(1402,55528894308390),(1403,9076870067985174544455),(1404,1121531562716111001),(1405,1153058409375146137),(1406,1108007568553975958),(1407,130307430326444),(1408,7416419872882147139732),(1409,28723085360),(1410,122602056712252),(1411,1121531562716209305),(1412,391846156487090196),(1413,3221536790),(1414,2693440830086247030804),(1415,1013428127551512736),(1416,391859901523271705),(1417,1044961022799282285),(1418,1771072099553237975048),(1419,118211795779732),(1420,123151745474583),(1421,1603340847750209572),(1422,8486403092793753395252),(1423,10920801280799883444249),(1424,1612349146651058246),(1425,15237506057473788264470),(1426,1044945627622998087),(1427,140749636509869),(1428,68009789020199388517245081),(1429,69823804902881143901438114),(1430,1040455223679312073),(1431,107606942186582415551791124),(1432,140753126596805),(1433,136905707823257),(1434,1121522215726686392),(1435,1612345298024710185),(1436,108211478892378172974243878),(1437,136904701452472),(1438,436900845800882224),(1439,1153045213423935648),(1440,841868142126996347231526092820),(1441,1153045214363574432),(1442,9076838540034976899143),(1443,9076838540031285583911),(1444,1108007568822427783),(1445,136904701681848),(1446,6936804533563037032601),(1447,1612476689999912967),(1448,144294679154210597108698960016868626284550),(1449,544987237797502998),(1450,936859236700323909),(1451,3579091739247999860758),(1452,959382182505652377),(1453,1022420481855627428),(1454,1044962122311188646),(1455,12101951365465422241817),(1456,1477220814515478536),(1457,1022418282630906004),(1458,1153051811835912352),(1459,1013430327111630998),(1460,123709488152726),(1461,12101424440460393652241),(1462,3800421137436624863254),(1463,10920801280799883427865),(1464,13208332683068834390054),(1465,2809904),(1466,126450683011095),(1467,170430141087775),(1468,140753998954682),(1469,983027757818548728225922727940),(1470,991249),(1471,207265190248496),(1472,21475270685),(1473,136347495112727),(1474,270245118056202276),(1475,7047444454062500708488),(1476,102762421323924269040902169),(1477,1585320400853213213),(1478,1477234008990973960),(1479,3579051200253008257049),(1480,117112082505881),(1481,3394583752915957219336),(1482,3579051193653321211912),(1483,103366442524835),(1484,130307430383781),(1485,9076798001593969074199),(1486,3726512548007251353608),(1487,15384967400829514850324),(1488,1787965337627713540),(1489,1481732111664201753),(1490,991273),(1491,609136020754357694537387278470),(1492,15053020599039849799746),(1493,1657385142790520909),(1494,1261023840260128773),(1495,1612349146651205673),(1496,202322756632624),(1497,1585320401255964703),(1498,140753998045279),(1499,24696938544),(1500,8120606758),(1501,3579091732646768836616),(1502,1261048029516054535),(1503,14942159953224739758086),(1504,20804460563),(1505,20803952659),(1506,1531277205727518788),(1507,1878068121400131637),(1508,26297162171447533185081369),(1509,175938572484656),(1510,1261054626988498963),(1511,118211594543305),(1512,9150589481488167305336),(1513,20804427798),(1514,414377897042845716),(1515,9150553451591300980856),(1516,117112082702469),(1517,193520556802127),(1518,911213333151293993680575471624),(1519,65894390187793823386845316),(1520,202317522083857),(1521,99135643833552435346219033),(1522,1477255999693332548),(1523,111234605129682484588019756),(1524,24696938576),(1525,170427658002457),(1526,1950110317778518038),(1527,4026941462),(1528,20804984882),(1529,130856783634622),(1530,74960337607122626161082516),(1531,118211795656861),(1533,12987408601149419987016),(1534,1040453574143418569),(1535,1013429776953188487),(1536,195720251220004),(1537,131404324577447),(1538,170427591024662),(1539,1612464595372122159),(1540,923348437818286213),(1541,227055460081689),(1542,544994935452770340),(1543,6896281739058667973788143892611076),(1544,13209454080476299665487),(1545,66522131365896),(1546,66522131382280),(1547,20804558870),(1548,1603340847884836932),(1549,17614157431096058850378155918396276740),(1550,1603340847750348851),(1551,10551960975468025602070),(1552,544987237797503001),(1553,2302073),(1554,2039992),(1555,1612345298225651719),(1556,66526963810396),(1557,2621629),(1558,2097261),(1559,108312969494662),(1560,10920927381589449711621),(1561,140750307573922),(1562,1265537886321950728),(1563,125908511531209),(1564,968391031027835037),(1565,122060220710935),(1566,1603372184301772868),(1567,118211795656857),(1568,195720251220036),(1569,14295400595),(1570,7859209291242790887558),(1571,194065480204296),(1572,13134536697924198670341),(1573,238046817804313),(1574,3547196),(1575,9076798001594171441302),(1576,24696938537),(1577,32987026735124),(1578,270242367599181832),(1579,235851754471504),(1580,1153058410315178185),(1581,1265555480655724552),(1582,12101519016052702380037),(1583,114907086069852),(1584,14698602694),(1585,238047019081735),(1586,9150490359409638965264),(1587,56628070391830),(1588,9076798001593969737874),(1589,2941239),(1590,12913148744694349021214),(1591,9187514494832574906515),(1592,10367398970685036765209),(1593,3800484181232660586504),(1594,16712040636),(1595,70126110207819738898301060),(1596,74357498236005667501834374),(1597,1697904893777821703),(1598,1108007568553951303),(1599,959382182505652371),(1600,56628070391816),(1601,1067478469435760772),(1602,1153046863228321993),(1603,12027664488512367419431),(1604,1288081172555046926),(1605,170431214927919),(1606,131407076245695),(1607,1153047963343970510),(1608,1396172512689307655),(1609,421967749342159459622477478531062644752388),(1610,1477290084553793604),(1611,900775456516120606),(1612,1860040527677202491),(1613,252564251418715710793019604996),(1614,1585320400517718047),(1615,125359426805970),(1616,881501563282706316697627066372),(1617,1400671166997897238),(1618,12544240884268098854917),(1619,1121527164670107874),(1620,77380329302881304672002182),(1621,3088737),(1622,1585320401457192977),(1623,9445746397715132653728),(1624,9445840977705286746286),(1625,423386199433322527),(1626,136905708282040),(1627,16711950520),(1628,60754721230774898969837608),(1629,7416419879479216906373),(1630,74357276816523391701237906),(1631,1153051812372775109),(1632,12101519022649973981192),(1633,1603411766250586180),(1634,66526963810377),(1635,6789217058628868120709),(1636,1657384043010195473),(1637,63778253305456582278062212),(1638,3579082729299630088214),(1639,74960817064825511073480744),(1640,50780529785106249844572200),(1641,1612345298024783945),(1642,828750302635262087),(1643,47831977345055),(1644,247610980104290664207699984388),(1645,15369470125),(1646,1661888742552027174),(1647,1153058409375654072),(1648,6198813158030546354216),(1649,1585320400987488287),(1650,3375225),(1651,1108003720128938134),(1652,1657384043010400304),(1653,1544791303614152742),(1654,14430150852),(1655,140754200281278),(1656,125908377288905),(1657,1477220814515544081),(1658,86441664509200145917911062),(1659,32644723813297375276466196),(1660,1603340847884836900),(1661,3579091739248268337174),(1662,544991083806138388),(1663,1540278906820018201),(1664,66522131382292),(1665,1044962122311262409),(1666,544983389171138585),(1667,83021248274452),(1668,2924665),(1669,13134536697925339783204),(1670,3088695),(1671,123314344747336099095494722),(1672,8120582166),(1673,8120606742),(1674,1108012517295800498),(1675,544986138151632964),(1676,169328817643540),(1677,8744783615018199654548),(1678,14295908485),(1679,544982286102372374),(1680,1544786351315173398),(1681,75324666880020),(1682,1261030437329993745),(1683,21475172369),(1684,118211795460249),(1685,9445759889819162615956),(1686,12544222866020157857817),(1687,549505681570021429),(1688,238051180060713),(1689,436899747228958751),(1690,66526292156436),(1691,140748294168731),(1692,136904298913976),(1693,66526292385823),(1694,117111478526085),(1695,8449437547608159887508),(1696,65894021054729772913016965),(1697,29058572317),(1698,108209781791927237704228900),(1699,8449455562006065258644),(1700,14610321265866765189166),(1701,170431214952489),(1702,11363649242107861958661),(1703,950360688592978068),(1704,1013428127551529120),(1705,8781695141208057897161),(1706,8120508433),(1707,135255903969502),(1708,3791270980257251462960290220463081835398078470),(1709,175928101806101),(1711,170428396429350),(1712,1387155418031472669),(1713,1040449725517054102),(1714,13208364209366475923529),(1715,13208364209366677250121),(1716,7416419872881677353108),(1717,1261055726097432584),(1718,3925396678833576087369018498927513826138144774),(1719,12617996332616565071891),(1720,130307430424748),(1721,16711590045),(1722,262472306053458110236139733022),(1723,23018749974),(1724,16711950524),(1725,136904298635421),(1726,9445746397715132317841),(1727,2924853),(1728,1108003719927685270),(1729,12618036865013211799574),(1730,2039996),(1731,170427859329049),(1732,16711925950),(1733,140754200355017),(1734,1603336999258398788),(1735,140754200355045),(1736,1603336998251765833),(1737,999919528229519510),(1738,17181909224),(1739,16712007905),(1740,170430141087763),(1741,9445854487954882977940),(1742,125908377215124),(1743,1031441426146566297),(1744,1648378493358686247),(1745,123709756727450),(1746,26296571781038489540403204),(1747,6678482550991350866070),(1748,103375259033023050030850056),(1749,127008694321327),(1750,7932928713543084351635),(1751,136905708388574),(1752,202315508604967),(1753,126041880375618785197236244),(1754,911157118063833467322133741634),(1755,122060220457095),(1756,122060220211335),(1757,59152795997940253360276976861945643044),(1758,12617982821817683009561),(1759,252563344724350999821138575364),(1760,1697904893777846279),(1761,13578452015094321250382),(1762,17181540525),(1763,124808865546388),(1764,1261055726500126728),(1765,193520556818509),(1766,13909331475868269846596),(1767,9150292209824074612856),(1768,1540314091997552722),(1769,252559716987521837668862312452),(1770,12876304794493026664514),(1771,262463237744553761983627837444),(1772,55617081717386495296479377),(1773,6789194545579271716903),(1774,1193490186344906756),(1775,178283314408939000453610389508),(1776,247607956756593339174915981316),(1777,16712057054),(1778,1657385142522028080),(1779,423386199433093140),(1780,423386199433125913),(1781,262470492037476332790507159556),(1782,12101501009351378804804),(1783,20106723619282167357543010196188078084),(1784,11363649242107862130708),(1785,8191322730618124664967),(1786,51177306242105847302383458256748167174),(1787,2028486098790218399601680219283477),(1788,103915929854108),(1789,119687567288493311217205314),(1790,17614096571487847391846150224063021060),(1791,9076870068535266394247),(1792,2150187984958800258232302042628102),(1793,3800421137436423536671),(1794,828750302635253896),(1795,1396172512085401625),(1796,9187541524128665772196),(1797,9076816013242089767058),(1798,13208364209365737611315),(1799,12101528030949210136644),(1800,12618969110132251762695),(1801,29059375154),(1802,492749102924242514252317917318),(1803,2150170653798360943369593620054020),(1804,207263780880409),(1805,14430150789),(1806,10773132750418941878293),(1807,1603336999258267693),(1808,269902968825080357342314709038),(1809,1477256000834183236),(1810,1842030525804879918),(1811,8560226109437932413073),(1812,135255031529662),(1813,274848683283127074027672223748),(1814,15237474527328594370598),(1815,1652879341253935148),(1816,2251609940426824538008949281472556),(1817,391846156151496724),(1818,1441181021038223381),(1819,11363649245956354228265),(1820,12544240880419607224340),(1821,14647043593583743655945),(1822,3456759802610970293228242346074146392454111236),(1823,421967749342159459622588177011004198297621),(1824,153933305774099),(1825,20804231206),(1826,487301963791058876397327476192998517260292),(1827,10330568541175852195848),(1828,13134536697925339521029),(1829,107607384908447333017559113),(1830,12101424440460393652249),(1831,1013431975439237265),(1832,2150098843603384418182525842767876),(1833,202317387923497),(1834,8296352363508421892837578356465668),(1835,66526762426393),(1836,21475328045),(1837,123323420585954960468557890),(1838,1657385141380980781),(1839,1819512527466668076),(1840,1933433),(1841,1585320400853270605),(1842,262470492037476332793393225777),(1843,3813849396697936811605199790738615963168030724),(1844,262474118076930293647676858374),(1845,8276134274198908866357629110730800),(1846,1540401503373287455),(1847,14647106643978392584196),(1848,12545173132139743846429),(1849,2621457),(1850,15976758422209103831069),(1851,119989023840511190087385094),(1852,1013398437112299536),(1853,202316515500080),(1854,544983385748217876),(1855,8296352310013454361379438493581316),(1856,1153047960591581212),(1857,202317387915335),(1858,1261055727171215367),(1859,1387137825308483604),(1860,1031448572636536996),(1861,15100977309),(1862,2150158273491421285300415744196626),(1863,56494218272293882079899336603882012676),(1864,170431214927913),(1866,12101455965657785245703),(1867,58488181990142461720812610835634601990),(1868,1026944424998412469),(1870,1026920231581491348),(1872,1035947774888738918),(1873,1013431974096584734),(1874,1540278906820018183),(1875,1477232909882040388),(1876,123626574292487311370657813),(1877,12581143376865792696342),(1878,549955789925534030732344210574615542882325),(1879,1576312652513779742),(1880,233653603762224),(1881,8043708269822064246824),(1882,140752388006067),(1883,9445732868223009202324),(1884,3651210099003160621901630357037141),(1885,119997325123061033608798212),(1887,11275280414),(1888,67963718561860992146125445194970210308),(1889,12618257541394952929310),(1890,1040455223880122392),(1892,1040457421158686884),(1893,175925887344677),(1894,53175367061162516977590561641689399302),(1895,6247281769639802283430855397490694),(1896,1819512527668027438),(1897,8264952076524132671509),(1900,9445840978256317890722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751910,get4 s2751910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x387c3e182891521 0x31ec30582e91342 0x46c0828ebb1d2e 0x243c3df86f905ea) (w 0x277401887bd12ee 0x37ec34f85190a3a 0x1ed44b584b9072a 0x5c4002849d0c5a)) (q (w 0x14746f74259848e 0x25ac25c80310a32 0x277424e862d0f6a 0xa261e184d684b7) (w 0x351a12cc25904b5 0x148c733425b86c6 0x3a8c41f44138a4a 0x1164292894d0a2e))) (q (q (w 0x18cc3d989e308aa 0x20fc74c88388ab7 0x156c73385230ac2 0x1efc3d986f9123a) (w 0x1428b849d0c66 0xe3c1ca839704b2 0x1c6e2ac856e8ab7 0x156e24e855b1a2d)) (q (w 0x86c4eeceb50629 0x15ec7528cd89523 0x7a424985528af7 0x10ec30282d70fb2) (w 0x145c43f857b0866 0x17622bdc663000a 0x17942fe8603059e 0x22243c786251aae)))) (q (q (q (w 0xfb41e183c10cde 0xfb449f883087db 0x1e943d9891d000a 0xe2c5d286330f76) (w 0x26dc40a81050af6 0x2e9424e88850cc6 0x1e943d9891d0a2e 0xfb601886330f76)) (q (w 0x2a445b186470b09 0x15ee193821b1a8e 0x23ac33188b11d6d 0x145c1f683270af6) (w 0x12ec25c838901fa 0x156c31987b512d6 0x91e123849d04b2 0x29843f781170ff1))) (q (q (w 0x1c3c615898684b3 0x12ec75c8ed30f7e 0x91c31987b512d6 0x2d42f143ed893a) (w 0x156e0ea864f0166 0x15ee0a28b2509ad 0x108434f8ea90235 0x14743df86f91bf6)) (q (w 0xe54420411b8a32 0xc400281ad0236 0x1ed44b584bb0972 0x147c0b8849d0c66) (w 0xee4486469f87da 0x240c23684d7113a 0x3a5c4ce80ab02c6 0x3aa4082887914ce))))) (q (q (q (q (w 0x2e941ca84210236 0x1ecc4f1891d000a 0xc41c487bd12ee 0x1ed44b584bb0972) (w 0x5c424e82470c66 0x46e28c851d07da 0x46c44d8e711049 0x25ac3df86ed0d3e)) (q (w 0x46e12386330f6a 0x46c2b080311bdd 0x12ec25c851d0a32 0x127431987b512d6) (w 0x1a7e0f2854e8237 0x240e44c878f8cc6 0x1b6a3c7c78f1109 0xb2416782371c86))) (q (q (w 0x115422c8e7b129a 0xabc2ff4a6193c6 0xd3c36d82c9146a 0x158c2b382fd0696) (w 0x29846ba84fb0c1e 0x1ecc3768ba505c6 0x3abc33787bb0f4a 0x19d43638ea90ec6)) (q (w 0x1425c80311b82 0x1ed44b584bb020e 0x1be4171881b093a 0x210408d86330f7e) (w 0x145c48182e31036 0x91c31987bf0df2 0x20ca2b1c11b07da 0x226c1ca89038826)))) (q (q (q (w 0x206c4074a61893a 0x158c53082e3022e 0x24743df86f9000a 0x12ec25c80310f66) (w 0x91c31987b512d6 0x1f6a2b1c11b093a 0x2c960f48a6196fa 0x91c08d889907da)) (q (w 0x16e42bd81f097f3 0xb5c042457b8156 0x31ee5d28e7b1b52 0x240a144c1630511) (w 0x2fe42bd88930716 0x1be40028ba510f2 0x3f43d9891d0f7e 0x12ec25c80310712))) (q (q (w 0x91c31987b512d6 0x158c08d83ed093a 0x15ee4e8880e848f 0x3b3c1a5834f0db5) (w 0x35d427d860f1d5a 0x1bb43da8ba518f6 0x294c3d989e3123a 0x19bc3dd87a50f7a)) (q (w 0x206c75487631d5e 0x1a1c3df86f905c6 0x18cc6e086750cd2 0x3abc66c8107093a) (w 0xb8c08387631036 0x15841238ea91b82 0x1be4002811b0ac6 0x12ec25c80310f7e)))))) (q (q (q (q (q (w 0x127431987b512d6 0x1f4a08dc3ed02e2 0x1214123c80f03c6 0x13ee51b864c87db) (w 0x158e00e8013106d 0x306a3c7c78f1029 0x240e088817d1c22 0x147c3f881111ca9)) (q (w 0x1ecc48e87bf0d5a 0x14740028d0f0c5a 0x20443e949d18236 0x31ee4078bf983c6) (w 0x345e74e8d471061 0x147c07e8c7b06c6 0x147c5d289d1101e 0x18b43dd87a50a1a))) (q (q (w 0x162c18e49d18236 0x17f417485eb116a 0xb2416785d30dc2 0x1fbc1b18bb10c9e) (w 0x14f4286849d0596 0x1e943df86f90f66 0x1e6c687862d0f76 0x13c428e80050dba)) (q (w 0x345a2c5c11b0a16 0x203c1b1812f17f2 0x147c5d289d10b16 0x18b43dd87a50a1a) (w 0x1274682458b8236 0x247424e8ec293a3 0x35d422a86330f66 0x444708867698f7)))) (q (q (q (w 0x584494817d179a 0x1ecc37c86ad123a 0x17aa682c6330f7e 0xaac08881031cfe) (w 0x17f414c84bd0e3e 0x10d421c875d0ec6 0x149c4b5891d0f4a 0x1ed43d987bb0db2)) (q (w 0x27442e9862d08aa 0x6b41b184370c9e 0x162c08d84f1093a 0x203c2888c7a8e3f) (w 0x1408d84f10e3e 0x1e742f5471f8b16 0x2ddc76082ab0b1a 0x10f44e885fd0532))) (q (q (w 0x1efc35686f9086a 0x1eec3d287b3123a 0x1ed44b584bd0222 0x1b6421c849d0c66) (w 0x10dc08d84f10a4a 0x22c44c342998b16 0x108468288050ebb 0x1c7c29282990a22)) (q (w 0x142c5811b09e2 0x96e12d8e9c8533 0x12f407e878f101e 0x10e431987b512d6) (w 0x145c5d2849d1aea 0x15ec002811b09e2 0x20e238fc2990b16 0x2c040c4806d1b52))))) (q (q (q (q (w 0x4bc75f878f864e 0x247445981450af6 0x18b43de8a530f66 0x162c38f880f08aa) (w 0x2df473c471f8532 0x5143c788309167 0x2e9424e845509ae 0x6c30981cc8f1f)) (q (w 0xd6c41b81a316f2 0x192432685510882 0x1e3c09181330cc6 0x1ecc3de891d14a6) (w 0x112c41f88b30c66 0x1c7c0d685111aea 0x162c08d84f10a2e 0x1f9a2a8c299000a))) (q (q (w 0x96c38fc1e316fa 0x2e944428823025e 0x86c2dc826684b7 0xe5c46388eb0156) (w 0x89c08a84bd1d1a 0x2ddc2098bc109ae 0x1ecc37c896b123a 0x144431987bf0f6a)) (q (w 0x2214193816104b6 0x46c2788ba5093a 0x154414c80050b16 0xa6610d8ec884b7) (w 0xb2a12dc75d04b5 0x55c278850b1206 0x1ab437c89d108aa 0x18cc3d9891d0f7e)))) (q (q (q (w 0x9640f38a608597 0x18cc3df86ad1252 0x223c3fc82cb1132 0x2264331854f0236) (w 0x46c28b87f90596 0x20ca165c25b111e 0x2ad444c441382c2 0x198c27d455184b6)) (q (w 0x198c592854e8b17 0x96c28b82cb0aa2 0xb2e0a8817884b7 0x1546090812d0f2d) (w 0x12f40198bc10cdd 0x37041718ea90602 0x1efc37686f9093a 0x1ccc3c7c7b512d6))) (q (q (w 0x1428e8d0f0a16 0x96c08d84f10c5a 0x1d8c0f784bc906f 0x13c46ba85270872) (w 0x1d5c3c787508a4f 0x12746e085270a26 0x1440d87b512d6 0x35843df86f905c6)) (q (w 0x18bc17187bf0dda 0x46e12d811b106e 0x96e3ec8e4f10fd 0xd8c18c821b0ab5) (w 0x193c22380b88a27 0x149e1c786448173 0x46c6108a1916a5 0x196423385388ab7))))))) (q (q (q (q (q (q (w 0x1cd43d647578cb6 0x3a3c39ac6770ace 0x149c6ac47638066 0x149e24e86450776) (w 0x22b425e87631361 0x1ed44b587b305c6 0x353439a46458c5e 0x1cd625e830105fe)) (q (w 0x20c44198bf91b4d 0x18b43dd87a502c2 0x156c08d8b53028a 0x6c0104763974a) (w 0x203a3c7c015003e 0x14345a981610ec6 0x19123b1c11b1852 0x1ef44bb815d1ada))) (q (q (w 0x1bb43da896b0a4e 0x134c5a980550f7e 0x127431687b3123a 0x1408d8c290ec6) (w 0x19160ff856c8a4f 0x203a3b1ca1f0c99 0x2c645a9483782a2 0x2d8c2d685829167)) (q (w 0x20e452f88409207 0x86c4818b7493a3 0x127441c89d10782 0xe2441883271ad2) (w 0x12ec25c84d301fa 0x1ed43d9896b123a 0x2d4c0a281610c66 0x46c2ad8ba5093a)))) (q (q (q (w 0x27462098b529207 0x56a481c11b1206 0x144428483bb16a2 0x12746b4880f1072) (w 0x198c4db8327000a 0x20e42848e8c82b7 0x16e46b84a61901e 0x2c06055840b080e)) (q (w 0x3f425e838914c2 0x257c32489b702b6 0x134c1dc88310cc6 0x5740b1896b123a) (w 0x1ed43d9814502c2 0x1274459863316a6 0x149c2ad8005174a 0x46c4e889030236))) (q (q (w 0xd3c10582fc82b7 0x149c08d88b28417 0x22ce6d5858a85fb 0x261c2d1823b146d) (w 0x240e31285ad0aba 0x34aa4e8cda11469 0x8dc51a4a61946e 0x2c941528a60964b)) (q (w 0x240e33188431206 0xf0448180190ac5 0xee43df86f91072 0x15408c866d0d8a) (w 0x20c40f88107000a 0x15ec07e8145174a 0x1ecc48e84d302c2 0x2d4c17e849d0c66))))) (q (q (q (q (w 0x149c0ad81170236 0x45c0b0880f0ab6 0xbf60ad811b16a6 0x3782293c01b1d65) (w 0xbfc39a8033069e 0x12f4171815d131e 0x134c02a82fd0976 0x1ecc376896b123a)) (q (w 0x18cc5a987bf0f6a 0x2e9424e815b000a 0xb244ed411b8236 0x144c10a80b882b7) (w 0x2e6484831903aa 0x37f217ec5d30ae5 0x1b2411b45138722 0x40c08886768ab7))) (q (q (w 0x135c02583f68ac7 0x294c3d9891d0786 0xacc13046c58f7a 0x86c25846c9943e) (w 0x1cd60a888088963 0xfca147c28f0421 0xa6447b4903886a 0x171c6b288fb071e)) (q (w 0x2e9408d888b0b92 0x3f469f42998712 0x242662084bd11ee 0xc418a864519b1) (w 0x2c04324464581fa 0x23bc405866312be 0x1914422851f1cfa 0x10542e284d70772)))) (q (q (q (w 0xe24175891d1176 0xb844848299119a 0x243c2e485cb0c1e 0x2e9444587b512d6) (w 0x18b43d989e3093a 0x211220ac11b113e 0x105608d841502c2 0x135c02b8b771089)) (q (w 0x1efc37c841502c6 0x18b43d9849d123a 0x300447b44158236 0x20a2322c1ff0436) (w 0x3f4086831706c6 0x298473e884494c3 0x183c17083271016 0x19142e4849d0b96))) (q (q (w 0x105431987b5121e 0x46c5d2888b113e 0xe5c25888f6882b 0x23ec4668dbf0b66) (w 0x24242c883890532 0x278c170831b09a6 0x25ac487860f123a 0x1ed43d9815d02c6)) (q (w 0x172c24e862d16a6 0x22ec2e485c70836 0x1054610880b064e 0x2e9408d888b113e) (w 0x172c24e8d2e8533 0x46e14c811b0b92 0xa662d888650b45 0xc6e415810d1019)))))) (q (q (q (q (q (w 0x180a20ac9651b05 0x147c42444b194f6 0x1fc4086880e8c8b 0x208c086880490cb) (w 0x1b2618786c89177 0x337a484c5130979 0x2a8c49449658b62 0x33fa530c49d097a)) (q (w 0x33344244aa399d6 0x203418d8ab69603 0x69e0d38a5e964b 0xd241b1831b18a5) (w 0x198c2a54b51901a 0xb5c3f64b5391e6 0x1c3c59f837103d2 0x242c35b874f119e))) (q (q (w 0x22442208b530a2e 0x5842b086630c92 0xd8c415834911e6 0x3aac52f4b539092) (w 0x46c5a94b75893a 0x46c4c388f296a7 0xc6c629880c97f3 0x2fe41a4836316a6)) (q (w 0x2d4e08d884902c2 0xd8c09781e30171 0x2f0c19d819a8173 0x1fb405c880d06de) (w 0x114c68786b1090a 0x20ac0f081dd19c6 0x1c3c37c86bb0eca 0x1d3c48e850d0a0a)))) (q (q (q (w 0x2d4c28f890b16ae 0x1424e884902c2 0x19ec12640b98236 0x1bc437b896b0d56) (w 0x1ac60b08848849b 0xb84406824d063d 0xc6418880fd025e 0x176c3244b5386c6)) (q (w 0x14cc29687fd17f3 0x2a463318a911843 0x21cc13086c90569 0x192450f85db0472) (w 0x24c331821b130e 0x21dc54881331182 0xad608d88f9083a 0x2d4418f82e10621))) (q (q (w 0xc6c406824d849a 0x86c0028b53056a 0x2d3215ac11b11f2 0x1434580441d86c6) (w 0x86c24e841d1056 0x20ac2868b248d93 0xc6407e824c9523 0x203424e8a9106c6)) (q (w 0xad447986c90236 0x46c47c821b000a 0x2e608d80b90d62 0x3692126c51f1071) (w 0x12f42b78d83005e 0x1c8c4b5890f123a 0x15641e083f30e4a 0x14340d342b5893a))))) (q (q (q (q (w 0x145c51d8776834f 0x108c2e984ff0ad6 0x1b2633088910c92 0xc7a391c70f0f55) (w 0x182c42b4a3b983a 0x5dc3a748578e86 0x2d360868a6082ef 0x2e2201c6210805)) (q (w 0x10442540b9984a 0xc54020c5830b02 0x86c32086110c2a 0x2d4630f894a9097) (w 0xc641768215050d 0x8d46754b538626 0x343c60d8e7f0792 0x142c0888103093a))) (q (q (w 0xf1c56f4c1d8a0a 0x33da614c51d08e6 0x164263dc395087a 0x12e2119c5e90466) (w 0x1c8c1b949c7938e 0x46c61288a099b3 0x3f46f340b98172 0x1aac1a48ae899bf)) (q (w 0x26dc18d8179130e 0x20340ab88f30cc6 0xca408d824512ba 0x25541444ae98172) (w 0x15ba4aac49d14be 0x191242bc4b910ae 0x1be451d4ceb8236 0x379c3a78777096e)))) (q (q (q (w 0x174c675890b1816 0x2a440ab83630c9e 0x2574406815715d2 0x2e419488f9048a) (w 0x2ba4580849d0236 0x25744068157093a 0x46c05c8329048a 0xeec5d18ea69523)) (q (w 0xd2466f831695d3 0x1c3c18f82e106de 0x55c485874f0df2 0x2e8e516817c9603) (w 0xc6a66fc07f05ae 0x3a2c4794d059d16 0xb241b94d178236 0xd4c38686e11a57))) (q (q (w 0x115421086ab069a 0x2c44288817918a6 0x55c2788d171056 0x46c4798d05101a) (w 0x34147458b249a0b 0x20340ab849d1602 0x341608d88f30436 0x341410d8ceb1601)) (q (w 0xca4548811b101a 0x46c05c895d000a 0x9b41074a91848a 0x1b1c1918857046e) (w 0x19d437c877b0d82 0x297c4aa87430e7e 0x8de24e838f16ea 0x2272136cc5b02f9)))))))) (q (q (q (q (q (q (q (w 0x1b6421a82b51166 0x127428b84f115d2 0x226444d8851000a 0x2a443fc810d04b2) (w 0x91408d80b912ba 0x174c51d42b5896e 0x1d3c4a487770df2 0x55c08d890b1816)) (q (w 0x152c24688908d8f 0x1b1c28b82b51126 0x2e44ae87f9096e 0x2264333889b048a) (w 0xad608d8a911142 0x1b6418f860b18f5 0x1d0c2788ae90df2 0xe3c5a08b4d0d8e))) (q (q (w 0x1b1e44d8157093a 0x215e44985bb1b29 0x1fe400282b50d8e 0x199c05c824512ba) (w 0x46c54888a11132 0x44411b8856856b 0x1fe40ab82450206 0x2adc08d88a10cce)) (q (w 0x55c002849d056a 0x46c122895d0ff2 0x2a4444d88990172 0xad615f8a36846f) (w 0x365a363c2bf1865 0x226408d88a10b6e 0x307211bc2371522 0x226c62985591852)))) (q (q (q (w 0x16c42db8349113a 0x14330863b0c9a 0x1fe40ab82370c3e 0x228412280b912ba) (w 0x20ca42bc11b1522 0x8dc24e8857199a 0x2e44ae87f902ae 0x2e6548811b048a)) (q (w 0x355a11bc1511091 0x1ff242bc5ed0c4a 0xc7a4aac52d0a66 0x1d2c37c87871c1a) (w 0x36bc2f28d830e9e 0x2c244244a3b8c3e 0x8dc4064a9181fa 0x2ba6039817a956f))) (q (q (w 0x3b32580c93505fd 0xfca5a0c70f0dda 0xac4121491f923e 0x2dd669987f08487) (w 0x147c6718e2d0ec9 0x314e28f8932983b 0x190262dc51f1965 0x159c25e4c7b8b6e)) (q (w 0x11fc2a089048acf 0x333624285488a83 0x2102675c52d0ff9 0x16dc31d4d059612) (w 0x24fc39e881a9a2f 0x249e0ab89268e7b 0x365249fc5b70c79 0x98a697c8070b6e))))) (q (q (q (q (w 0xa62131c1f703f2 0xf1c6f542998c42 0xf0c6ac4d3f8792 0x23ca1e1cded1502) (w 0x21226acc11b0cc6 0x2e46ac8d5d98b6 0x35744794d598236 0x35a624286029acb)) (q (w 0x328e28f8ca31035 0xb8c6b6c999063d 0x328e0b08ca29ae3 0x17f2340c68106d9) (w 0x156437887a113a2 0x17541ca89c70cf2 0x1e746878ba90842 0xb6c16c8286938f))) (q (q (w 0x35de6bb890a9aeb 0x2fba35fc6bf0d11 0x1a7c4158da586a2 0x20346ac80b905c6) (w 0x1a7e08d88f30a2e 0x1a7a6acc11b0d61 0x46c322811b0d62 0x23cc59f88ce8d3f)) (q (w 0x2e41718d769b4f 0x343a34fcd590d3e 0xb5c6644d5983de 0x36a639e88489993) (w 0x1a7e05c89270d3d 0x12041fc4dc18cc2 0x242600289089bc3 0x20e26f7c4770db1)))) (q (q (q (w 0x18ea6fec2e31946 0x328c3f84e0d8b62 0x243c0e74e2d85c6 0x39562fa894c839f) (w 0x2244211842713d9 0x36bc2f884fe93db 0x9643fa858a9ccf 0x25944764e719da6)) (q (w 0x32ca73cc32d196e 0x39c46d587f10a2e 0x30ca73ec2f51da6 0xd245844e7f9b56) (w 0x383670688089d1b 0x36ba73cc61f1cf2 0x291c6b385170bca 0xe3c0e787470f06))) (q (q (w 0x1e0e1e0861f0ab2 0xcb465b893f11d5 0x16ec3ff4a478c3e 0x3a3e31f863b065a) (w 0x1e0c39e8a470fe1 0x39e430f8e8f0782 0x25944214a4785c6 0x328c30f8e0d065a)) (q (w 0x1a7c6e08a4705c6 0x24fc4204e0d8172 0xb8c651861f065a 0x291c70687831a5e) (w 0x34be6e0869f0172 0x151a4a9c9531071 0x1fc253dc5fd14f6 0x291c6518d2f12a6)))))) (q (q (q (q (q (w 0x2e41718dc10d3e 0x35124a9c0b9124e 0x293c26a4a4793c6 0x22143108cb4949f) (w 0xe3c4e24d2f9112 0x12045b54dc1840e 0x1ddc36a8a4696d7 0x1564103856d0efe)) (q (w 0x390a706c5d3148f 0x119c32d4e799242 0x1e946f244678cb2 0x3a4e30589c89d1f) (w 0x5dc4854dc19b82 0x81c1c78dc082ef 0x144e1bc85129b83 0x1cfc376877b0f61))) (q (q (w 0x16d431d47b18e86 0x3a6e2398c1a9d2f 0x33de47b838f19ed 0x293a14bc2970445) (w 0x20aa527c163045a 0x2544604e9f8a1a 0xea411085829d47 0x3aa603285a29d4b)) (q (w 0x3b224e9c0ab13a5 0x3512755c3a9043a 0x81c37a8aa90f0e 0x3ab61e985a09a8b) (w 0x7c00a801b0ebd 0x29cc14789189d5f 0x28a61d08a28851f 0x3a8a02ac0551b7d)))) (q (q (q (w 0x35146a54ea38142 0x259e4b38d4a9a8b 0x1ba42e9877b19f1 0x3ace10383030c92) (w 0x20c2629cc531061 0x391275ac2e31946 0xb9e30582e705ca 0x210a722cc5b1081)) (q (w 0x104c3a64c5b98b6 0x3ade2e98c748827 0x242a75ccd8b1191 0x1c1448e84d300aa) (w 0x17b46d78517149a 0x143108589093a 0x351462d40558896 0x391672288ea9d77))) (q (q (w 0x3af6171822f13fd 0x1b9a75fc3491a31 0x3ae4760c64d0692 0x3ae426689ec9d73) (w 0x3ae629c8dae93db 0x740fd81fd1979 0x3ae42f78a37197b 0x1543268891084e)) (q (w 0x15631084cd096a 0x152335c7c90cd5 0x192202ac1070232 0x3aec4768e0d9c1a) (w 0x15672289ed00aa 0xd2463a85d30f61 0x1d0c37682070606 0x20941698a108f63))))) (q (q (q (q (w 0x27b63a1870f0f62 0x3b044758a3f1049 0x27b602a849d13da 0x20946c58d45104d) (w 0x27b408b8a11903a 0x248449c405580aa 0x27b675f86e31072 0x28fe3108c59130e)) (q (w 0x242c42181e50e69 0x232c28b891d167e 0xc0c75984ff0dc6 0x261c44883490846) (w 0x201a39ac207147e 0x13fc0f285171266 0x22444208423167e 0x15451f87351192))) (q (q (w 0x18040768c9a8e6b 0x20e4026860b09a6 0x9442b685170bca 0x1e946c48659150a) (w 0x30cc48e8aa90ef6 0x174c37186e90dd6 0x192418183971bf2 0x1ec41a884bd0c9a)) (q (w 0x232440e82d3040e 0x188462c885b1146 0x210a076c49d0b12 0x2aa4542822f1612) (w 0x19341a483030dd2 0x32c22b6c0ed040e 0x22446fc84231866 0x15b4435861f130e)))) (q (q (q (w 0x3b602a873501da 0x15b63248b651121 0x188462c87ff03ca 0x1cd659f88908c03) (w 0x232c40487b183ca 0x794706896e947f 0x365c44885c1167e 0x3b40898601147e)) (q (w 0x3b408b8a1100aa 0x3b628f883080ab 0x79428b89330fed 0x20c42208b3f0a96) (w 0x20c2300c6491122 0x20541a88a119612 0x21fc75a88850c02 0x3ad43d888848c03))) (q (q (w 0x44c08b87f7102a 0x15602a887f0c02 0x152300c6d51509 0x8a457a40558cc2) (w 0x19d47688b848f63 0x81c169849d149e 0x35c251fc7b105c6 0x14644e381ef02c6)) (q (w 0x46424e8a3f0a3a 0x271e1698005020e 0x37f4527c5b51b29 0x293c4f6864c95eb) (w 0x3aba4f6c66100aa 0x2fe40f9854f0a5a 0x25bc463881d03ca 0x2bd430f863b0b6a))))))) (q (q (q (q (q (q (w 0x45c08980550ac2 0x2a8202ac66113da 0x1c40bb49ed8b6a 0x80c1254af582aa) (w 0x2f045a782331c92 0x390c4878a210407 0x1c24490891d13c6 0xb4c1b687050e0e)) (q (w 0x19341a4822f0ab2 0x227c4498d8b113a 0x3a5c44d4b09911e 0x21e430f88931612) (w 0xcfc5bc405580aa 0x198402a4b099b0a 0x2cfe0418bba80ab 0x1eac3768ebf0c99))) (q (q (w 0x2d94616860496cb 0x35625b2c47f05a6 0x3a546f6853f176e 0x1f2439287670f42) (w 0x141c7864d0692 0x21025c2c2d308fe 0x174c5e54c5999c6 0x1c3c3d286051797)) (q (w 0x2e1462c87710ed6 0x2f1a5c2c2d308fe 0x7bc6fb8d0f0b96 0x12dc74a8ded07e6) (w 0x1ea450989770a7e 0x17941fa87a10f46 0x12745c285610b36 0x247a29fc47f000a)))) (q (q (q (w 0x15041e08905096e 0x316c2e5c47f093a 0xfd229fcb650a7e 0x36bc2f287a999b2) (w 0xb4c23f85170c3e 0x338c418453f8a7e 0x12741c783c2923f 0x284c3b3896b08fe)) (q (w 0x17bc27d43c38ed2 0x247c1e188870b36 0x205443d884d1116 0x26821e1c47f1396) (w 0xa9416785e705ca 0x28dc30285fd05fe 0x1bb43d285d30692 0x1d3c3a586490c9a))) (q (q (w 0x24142e5850b0a0a 0x12741e188890a82 0x205443d884d1116 0x14fc076847f1396) (w 0xf0e220889081db 0x23ac6bc83491a09 0x14fe6c7849d1b82 0x1f243788939107d)) (q (w 0x23ac1c7864d0692 0x172e0f285548a83 0x192444884411cfa 0x3ea2a0c1130a82) (w 0x206c128890b0af6 0x1f2437886cd0e8e 0xe3c326834905c6 0x150412c8825040e))))) (q (q (q (q (w 0x14fc6c7811701fa 0x30ca07dc2d301da 0x204c619453f90d6 0x14fc6e081170a82) (w 0x36242f78d8f093a 0x188407d85171b5e 0xd2c11540fb81da 0x2bd458f8e470fae)) (q (w 0x1b5435682d30106 0xe443a786ed1d0e 0x134c3a3896b097a 0x93a115c49d0782) (w 0xd243eb80750462 0x3a1c27d864d054a 0x8c63a786d50dda 0x145c6d786c71b11))) (q (q (w 0x8c42bdc4d30a83 0x219c47788ed0782 0x1f5e24e861f115e 0x20ba48fc5c11b2d) (w 0x210a4e5c7f51266 0x24cc41a88450456 0xf0411884d28457 0x8ac002880b1012)) (q (w 0x12744e5858b054a 0x12cc705422b85a6 0x2de42ba852d003e 0x187c0f28d9703e6) (w 0x2fe46bc835d0c92 0x10ac65e858a8463 0x36bc6c484ff057e 0x247c118822b0a2e)))) (q (q (q (w 0x133425a82d30fae 0xb9a115c61f07d6 0x1e1c7438d610722 0x1d1c3a586ed173e) (w 0xf042bd83510e9e 0x219c477882311da 0xb9e30f849d115e 0x30ca2bac4671961)) (q (w 0x34c43a7457b90de 0x15ec1e084d30faf 0x15ee30f849d0aea 0xb9c2bd8df9130d) (w 0x20d619f83668af7 0x13fc21189871b8a 0xb9c2bd85171b12 0x2c646c1422b8456))) (q (q (w 0xb9e24e88ed0fae 0xdfc65985171ccd 0xdfe089861f1ce2 0xb9c1bf8231123d) (w 0x8ac1f584cd096a 0xb8c39e880e85cf 0x45c17388270782 0x3ee07680fb0456)) (q (w 0x22146bc83491421 0x1922115c0fb01da 0x8c42b642e78786 0x45c3fb881503ca) (w 0x3ec442822b0226 0x3b626684b501da 0x394a07dc47f167d 0x20c62a422b8ba6)))))) (q (q (q (q (q (w 0x2edc4ca88fa8463 0x35821bfc5c70b92 0x78c0c443c385c6 0xb24768457b828a) (w 0x3b633080ec8e7b 0x1c3c3d28bcb1ca5 0x1f5e16987430e7e 0x1be448e8e6d1065)) (q (w 0x17941fa87ab0f3e 0x8ac4a4459b8b36 0x11fc269874b0f4a 0x1d2e55a83eb163a) (w 0x227458e822f0825 0x28dc2f78eb88827 0x224440b8423084e 0x226c52f850d0c9a))) (q (q (w 0x214426687d70b36 0x11fc29d861f0cc2 0x1a8a2cdc49d0e96 0x182c0e7474b9816) (w 0xe3c4858d770e8e 0x145c73f8d88839f 0x21444198161039e 0x156436447d78cc2)) (q (w 0xe3c3eb889d163a 0x1b261f5849d0ac2 0x104c3ebc6611b1d 0x166c44c86c91136) (w 0x3b443c83eb093a 0x29545c6405580aa 0x104e746864c81db 0x166e02a8d5d1141)))) (q (q (q (w 0x1122364c5e71c61 0x176c1d0848f016a 0x198c2098848923f 0x154450859b11e6) (w 0x7cc6d38cea8827 0x23cc33181e50a9e 0x45c406882b0b36 0x15445084130226)) (q (w 0x24ce0968a988b37 0x22ca4cac7a51ca5 0x271c51f88f30a2e 0x46443b88bf1202) (w 0x271e08b882b020e 0x35943318c211165 0x223443b89c711f2 0x228420981171056))) (q (q (w 0xb8c6d449c780aa 0x166c4e388ff0782 0x364a2cdc0551142 0x18a441649c78a6a) (w 0x272e0f48e4e905b 0x36f2508c37d1435 0xdec6df4a1b8946 0x29565cb8b52947f)) (q (w 0x3802513c379144d 0x17147104a9986f6 0x2bd61bd8d3e956b 0x39aa364c5c70d91) (w 0x30046dd4b1986f2 0x269e1b189a696a7 0x13242be829b15fd 0xc64189864f0c36))))) (q (q (q (q (w 0x190a5b2c363027a 0x184c2618443197e 0x2e16333863f0c92 0x362a58ccbb71631) (w 0xcac59d4b978cce 0x2e7e1a48e329677 0x2e7c3f7850d16e9 0x17bc6f14b75893a)) (q (w 0x219c6f48a1f0a2e 0x36145ba8823100a 0x3094169832b1ae6 0x2f2e28b8ed8978f) (w 0x27843ff4c019bd2 0x35ec42d881d1802 0x18843308bc71b16 0x221462987f6978f))) (q (q (w 0x2f1c43f8b971676 0x2f1e0418d6a9677 0x2d32600c50d0a91 0x23ac4118805071e) (w 0x2d361698d8516ea 0x196c6d58e390a7d 0x5dc352851712d6 0x12740418157178e)) (q (w 0x73a0bbc6610c42 0x201c28b87f102c2 0x35cc5a681771d8a 0xcac61241778cc2) (w 0x19846c78177039f 0x69c40a41779676 0x1fdc19589b71a5e 0x38e43a186ad1252)))) (q (q (q (w 0x14fe3308589093a 0x198429f8d8f110d 0x5de02a8b3b02ee 0x379a29fc5171bcd) (w 0x198430f886f0a82 0x2cee0ab89228a83 0x2d3628b85e51bc5 0x15062a0822f1675)) (q (w 0x361229fc53f1d31 0x39b43f84b3b943e 0x1d0c39d86f9123a 0x14344db87ee96eb) (w 0x12745ba84ba9843 0x80a5bac6611842 0x24744f18e790ef6 0x1cec39f86f90daa))) (q (q (w 0x80e2ac822f0e86 0x5840728af50e99 0x14b430e87f10966 0xe5c4c38e99060a) (w 0x12ec25e85090a22 0x174440382d30406 0x2dd440284371d2e 0x1ffc404880b045e)) (q (w 0x127426684b50a82 0x198430f800505ea 0x3a5c29f4203984a 0x21fc3fb8c53110a) (w 0x5dc330861f0406 0x80e02a81cf00aa 0xdd438689771801 0x11fc1a48363104e))))))))) (q (q (q (q (q (q (q (q (w 0x32dc476864d05a6 0x12ce33088090656 0xd24169847f0ed9 0x14fc286880e8a7f) (w 0x1d340b0864d06c6 0x8bc1e08661093a 0x2784475453f8966 0x32dc41f474d900e)) (q (w 0x14fc70187f10656 0x1504259822f0782 0x34cc41844b3893a 0x19341b188150a1a) (w 0x1fdc1958cb7110a 0x12cc44483c1155e 0x12740bb86610406 0x10e454c417780aa))) (q (q (w 0x12ce46689528407 0x201229fca8d107d 0x2e22a0c7f91c5a 0x249e493876d913e) (w 0x15060bb832d0a82 0x20e2259c5bb0965 0x12cc6cb4a99951a 0x12cc4e781770a82)) (q (w 0x202c4a9454182ee 0x15042598b50955f 0x172467b454182ee 0x254a5a8c9530b8a) (w 0x38e439f877b1882 0x254a5bac49d071e 0x2dd42a04c5391ee 0x254c0bb4c5582ee)))) (q (q (q (w 0x202c19689ce98b3 0x249e0bb892718b2 0x315449385b718a5 0x16dc5a8492782ee) (w 0xca44254b51893a 0x212c5ba8c529097 0x249c5a884b507d6 0x104a0bbc1770a82)) (q (w 0x104e0bb89010d3e 0x150624684870029 0x1ac2425cc6b0b25 0x2dcc26a46b182ee) (w 0x223432282d3093a 0x5b2493c6b102ee 0x1aec424836b19ea 0x127426a874f0e1e))) (q (q (w 0x20ac358888d05a6 0x249c4798663136e 0x2c920b6c1770826 0x381c1168a610406) (w 0x2c44351892116ee 0x240424e880d0596 0x158474c42039056 0x1a1443a4a618826)) (q (w 0xd4c116822f0452 0xdac5bb84d7069a 0x1cec38786f9123a 0x1a5c38546858e86) (w 0xb4015836b01a6 0x289c1a4846d0fda 0x14444c3854b1396 0x233c53084bb097a))))) (q (q (q (q (w 0x1a1429182030a2e 0x20ac424816d0a4a 0x249c4798663136e 0x223416986b10826) (w 0xb624e81771202 0xb2101c9ef0d45 0xb60bb89010d3e 0x2422209ce2f0bd5)) (q (w 0x24744b58bc10512 0x127438287071242 0xdac1a489868513 0x212429185250512) (w 0xb4c49388f302da 0xb40bb8901111a 0xb60bb89010d3e 0x2e8a0b6c2c31bb5))) (q (q (w 0x182c559417782ae 0x396a144c1571546 0x2d5c48e85050eca 0x158a291c49d09aa) (w 0x1354291874f18c6 0x3202291c157093a 0x55c50c468585a6 0x1fd408688128d63)) (q (w 0x21d6758870a8e77 0x148a484c51f10c9 0x2192291c10d1052 0x24242918c211a66) (w 0xb424e80051ae6 0x166c0e786610b36 0x4344db88148a47 0x19842cd802d0fee)))) (q (q (q (w 0x148e2cd81cf0a46 0x39ca076c0ed04a1 0x24d2484c48512f2 0x328c28f816116e6) (w 0x148c44682d31092 0x22ee6b988ba8a47 0x22ea35bc1610d6d 0x148c479802d039e)) (q (w 0x5bc11241cf8b36 0x1f7c18a87b9031e 0x148e1958cb50c2a 0x20523dcca870ffd) (w 0x2db245dc7f7021a 0x28141b94927845e 0x2ebc5a684d492f3 0x1bd437b87870cf6))) (q (q (w 0x272c5bb88649397 0x55c4128827045e 0x2dda502c49d021a 0x8bc43281611396) (w 0x2e5c502874d1012 0x272e6bd853b093a 0x193435583491605 0x20c16988651b92)) (q (w 0x219250ccd7b0cce 0x10dc76285170d6e 0xbd429d8a190e9a 0x380c43244379af6) (w 0x2814404822f0782 0x22ec4e587b9086e 0x3f424e84cd0a46 0x287c4c344379af6)))))) (q (q (q (q (q (w 0x15742d48ca70bde 0x3a0408688088a47 0x21940b089270a46 0x127439d88bb0f72) (w 0x199c21b8e971af6 0xb402a89e10c3e 0xcfc1b44055839e 0x28fa19fcdf90aea)) (q (w 0x135c116822f0a4a 0x248448e8b7709aa 0x10de1a4836b0e0a 0x261a0d7c1af03b9) (w 0x10de4248161086e 0x1d3c38786bb035d 0x23fc3128bcb1216 0x4540828437124e))) (q (q (w 0x12744db882b02c2 0x212443b81cf005a 0x15444682d30b36 0x1c1202ac1cf0cc6) (w 0x1520d7c3731816 0x44c3b641cf955e 0xb602a802d039e 0x23da0e7c4b3139d)) (q (w 0x24fc4a988fb0f06 0xcb40e789650c3e 0xb602a802d0cc2 0x15401683291849) (w 0xb3c16486e0805b 0x10de50f8a54839f 0xb4480869f00a9 0x44c0bc402d8236)))) (q (q (q (w 0x9bc1a58df480ab 0x127640d883e84df 0x5e2291c145126d 0x8343e645259222) (w 0x36ca2cdc39b0606 0x199c31d469f937e 0x12c625885468d6f 0x5e23a6c1291885)) (q (w 0x5442a3876d920e 0xfc26547838a3e 0x1ee643e8648807f 0x1cf61b7873d06e5) (w 0x21962ae85ab1411 0xdca2cdced10b35 0x21f61a683531cbe 0x242e1a683530dbd))) (q (q (w 0x2dec2518d910e65 0xac2b7491189aa 0x254e17282fe927f 0x23024b2c1571a25) (w 0x248449b49cb8252 0x27860ab89290d46 0x28161a78ecb0605 0x278445085b11541)) (q (w 0xb4c55f4a199a6a 0x28644f0887902ae 0x286640d87f093c3 0x18c417187bf0df2) (w 0x29564f087f9101a 0x2862530c5b1065d 0x266c17f86e31242 0x295433087f905c6))))) (q (q (q (q (w 0x38d412849e193c2 0x6c00f83809433 0x29561d883ab085e 0xdf61bd837d09a5) (w 0x1dc2543c04f147d 0x21e234cc0d30d32 0x363c4544aa3974a 0x1c3450c4aaf8cce)) (q (w 0x5f435486ab1552 0x111c4984b0385a6 0x2c962548a549623 0x261c142c3490509) (w 0x2d344b288f2969b 0x2db66ce88a896a3 0x20fa5b9c9e9003d 0x370a5bac2e317d6))) (q (q (w 0x1354524879511fa 0x1b140b9866d0cee 0x126c1c48b8d1bda 0x3f423f84c50996) (w 0x1ecc48e8101021e 0x1e943de897714a6 0x16240d286310f76 0x338a0b9c9e116a2)) (q (w 0x21240a8851f12e6 0x131424d817308fe 0x5ce4f08b5101fa 0x2a1a0d2c0831605) (w 0x1b1626a84d70a3a 0x25ce0028e111bbd 0x19dc1a48ba91761 0x314416980710f86)))) (q (q (q (w 0x128c002881112e6 0x1ab437c817d0d8a 0x1e943d9891d0f7e 0x16240ab86310f76) (w 0x27845a88101021e 0x13c48a407182e6 0xb4c33d817d1bbe 0x302c0d786f70d46)) (q (w 0x212428f8beb1372 0x1c445f815705c6 0x2784080810f02e6 0x13c74d407196a2) (w 0x22e40be85471b96 0x54428f89151436 0x1ab448e89771076 0x18c43df87b30f7a))) (q (q (w 0x1c445388d911ba 0x2d444f0810f005a 0x5ce615864c80e3 0x1b1638786d51431) (w 0x1dc453884d10a8d 0xb4c0d286c50e5a 0x14e20d2c08308fe 0x193229cc423084e)) (q (w 0x1c4142c661050a 0x18b46558a4880e3 0x1c43ae88a092e7 0x147c72b88a09433) (w 0x1c44198a191132 0x5ce33081729433 0x2c0e3b88a878e1e 0x224c23f8b518a8e))))))) (q (q (q (q (q (q (w 0x20cc28f86611b16 0x225450c8aaf1132 0x1c44f080fd005a 0x2dee1a183669433) (w 0x4725e5c4a309a9 0x47600286690d3a 0x1fc450c8d3b0ff1 0x268234eca19101a)) (q (w 0xb4c4bd4c218a1e 0x14e45bc497b88fe 0x28344cd8a429887 0x3f4557880508fe) (w 0x19846c587ff13c2 0x286401688010d3a 0xb4c16b87d88d3b 0x283603a867493c3))) (q (q (w 0x18c44d689510041 0xb8c6d249519182 0x10fc22f801a935b 0x255e4ab8e369433) (w 0x190a628c2e31c6d 0x12a426142a98552 0x5e43728d1898a7 0x55c08589c08dcb)) (q (w 0x247458049c185c6 0x5e435286a3137e 0x584525881a9603 0x24747364a4b85c6) (w 0x12a430e4c559242 0xbac074892e98b3 0x9de13b8a8298b7 0x2c02541c8351b09)))) (q (q (q (w 0xcb431f4c6386a2 0x347464184c29937 0x42c5804ca38c92 0x291c4238e369603) (w 0x184c651484785c6 0x32c654783f89957 0x2acc19086091095 0xaa619582a89097)) (q (w 0xa26144860d1095 0x17941918c6b175d 0x2242559c22f1bc6 0x35fc18145398a72) (w 0x233c0418dc88607 0x2dc61178b709967 0x18cc3df86f90939 0x55c372449d85c6))) (q (q (w 0x32f61748dd68dcb 0x22a2144c1570511 0xe142614cbf826e 0x33d6117828899d7) (w 0x7344a78b9116f5 0xa220e6c9870952 0x20d25bdc22f0782 0x117c32e892d129e)) (q (w 0x14cc0f9854b03ca 0x3416243854a99ef 0x233a697c0ef0281 0x9dc5414d3196f6) (w 0x24841a48aca84ef 0x2e140c3856c9597 0xc2c3264d339152 0x34ee6cd84c49a6b))))) (q (q (q (q (w 0xe12598cb3118a5 0x1d2c1654d3f885e 0x1d2e29988568597 0x58440d860d1b05) (w 0x19242ed87fa90af 0x3576152890a9ab3 0x15226b2c90b06dd 0x35c623a8d6b8a1e)) (q (w 0xb166b282c506e5 0x13140c584ab1995 0x1d9445c4d77874e 0x35fe62a87649af7) (w 0x22126c9c49b1ba1 0x31544184d95974a 0x6f26cdc6310f66 0x1ab4084817f004a))) (q (q (w 0x11ec6b541bd8d66 0x369e6ea85149b4b 0x35de2628d931aed 0x366a5d6c0771759) (w 0x129426b4d93974a 0x36a609884ca9b37 0x149a6bbc1311aed 0x150a6d7c48f0912)) (q (w 0x2ea26d9c5190a0e 0x36ee2a385430a0e 0x203a6dec327086d 0xfb441c882f1aee) (w 0x151c45a835107db 0x331448e87bd12ee 0x35de31a87b318aa 0x1b7421b8d5d06dd)))) (q (q (q (w 0x20cc2398137064e 0x10de0028845105e 0x1b7443ec87d06dd 0x364c6d984369abb) (w 0x35dc1f68dcb0a8e 0x1efc3878cc518aa 0x25dc2a387b3123a 0x24421f6c6350f7a)) (q (w 0x16e420744378776 0x1e3a488c3a50156 0x24442478c530912 0x1e3e40e87d1074a) (w 0x7dc0fc8dd90f4d 0x35de00e80130032 0xa826dfc15d1cdd 0x203c12381311856))) (q (q (w 0xfb428f89d71022 0x1eec3d287bf0e1e 0x4dc6de4dc18c6a 0x35926dec833105e) (w 0x203c6b88dc38dba 0x36f41938b65054a 0x37260028833108a 0x1c3c3de89771b82)) (q (w 0x146428f86350f7e 0x37466c983ed0a3a 0xfe41f9802b0739 0xf046d08320873b) (w 0x1e546da839d09a2 0x14746fd86d70e22 0x2d72388c47f0a32 0x210c113855d0b5a)))))) (q (q (q (q (q (w 0xee426883c10642 0x11fc2a4843907e6 0x158428f88450e22 0x1eec3d28005005a) (w 0x1be43de8a5312ee 0x3744171862f0f7e 0x3722388cd9307da 0x1efc3de870f12ee)) (q (w 0x14746c987110c6a 0x1c461f6851f0a32 0x37ec3378dbf1b35 0x2d3c1f98393071a) (w 0x1ecc4f1891d0782 0xd523cac7bd14a6 0x214344866d094a 0x2d3c1f983f90056))) (q (q (w 0x2bb21aac0050782 0x225aec5f10582 0x4c46ce4d9b8912 0x37044088b810f1e) (w 0xfb428f8d931072 0x1e943df870f0e22 0xdba388c6350f76 0x19d23c7c6dd1da2)) (q (w 0x36946e14da19a9a 0xc9c5b282a5101e 0x1442288331b7a 0x36f66d28d5c908b) (w 0x146428e88451b25 0x1efc38783ed0a3e 0x1c4431a87bd12ee 0x151c1f884d887db)))) (q (q (q (w 0x306a1f8cd711bf6 0x372c26c844d0a0e 0x35aa388c5470a86 0x2243888dfb08fa) (w 0x19bc336868907e2 0x132a1f8c02701fe 0x11f609e86a11256 0x18d43d98c550fe1)) (q (w 0x1be450383ed87da 0x36f2388c6350f7e 0x11fc5f448459b66 0x247407f83f11bbe) (w 0x1e943de89770f66 0x193a1f8c0270f76 0x203c23ec36308fa 0x384440883f11066))) (q (q (w 0xfb40ab817902fa 0x1be40028d93048a 0x315448e87bf0d5a 0x18d43dd87a50f66) (w 0xe9420443ed8e22 0x133c2c743f18b72 0x83449f44cf8c12 0x16e4504471195ba)) (q (w 0xa401585729257 0x35ae34e8808927f 0x201a6c9c0150709 0x1ffc3fb880916e2) (w 0x103c02f84049b67 0x2f4e5e98d829b7f 0x31723bac13f0ee9 0x12946b74c5d80f2))))) (q (q (q (q (w 0x5e45df8d649adf 0x370e2e982749b83 0x132a6e4c1e71c9d 0x198c67b81cd14aa) (w 0x374613a85dd130e 0x6c52a842f19d5 0x33dc0e68125026a 0x176c4c386631ba2)) (q (w 0x9ba0e6c2750bba 0x55c5e9426f85ca 0x186463c4bd3923a 0xfb46ca4ceb8c2a) (w 0xfb424e889899ef 0x10de21b84d8893b 0x206c45a82e11465 0x20fc31787bf0df2))) (q (q (w 0x28ce1f68137064e 0x5f40ad8e111b81 0x22bc519880502ae 0x1be43878cf711de) (w 0x1ecc48e87bf0d5a 0x22be1f6849d0c5e 0x1274457847d1045 0x21a21f6c3ed19ee)) (q (w 0x11f630b86130b66 0xc5a24ec8b1062d 0xfb2434c64f1732 0x2b2433a43ed8eba) (w 0x110c32748af977e 0x192422380de9467 0x27aa06fc89105ce 0xd444f849eb8c8e)))) (q (q (q (w 0x1bb442349f1840e 0x23fc4508b710f16 0xfb446788f9111a 0x18043c548479542) (w 0x2284300cb71045e 0x233c47c888d11fe 0x211e1f688470cc2 0x2b2638786750589)) (q (w 0x29ba423c5c1108d 0x32cc42441a5834a 0x32ac2e086b69733 0xaa43fb4cb38cce) (w 0x366433a4cf7911a 0x1d438786f9058a 0x2dc4639878b00f6 0x22fc1e082d3045e))) (q (q (w 0x20ac44688f91202 0x36ca162c9b707da 0xaa41f68cf70a02 0x31ac18f4501908e) (w 0x28ec2f2860d099e 0x55c56f85171bc6 0x33d41e0888508fe 0xf0442382c50a02)) (q (w 0xfcc2b48e52858b 0x1b54529879f0496 0x2dc43c5878913c6 0x11fc16983c1045e) (w 0xfb447988f9111a 0x3572162c2c50cc2 0x1464355838d0e1a 0x26ec0be826d0a3a)))))))) (q (q (q (q (q (q (w 0x2024041847f02ae 0x211c4db82a9104e 0x23ec45b83ed11fe 0xb1444488f511da) (w 0xfb416288ff0cc2 0x1c143518dc0858b 0x2acc28b81ae899f 0xaa43ff82d302ae)) (q (w 0x23241f688cf108e 0x1984162887f1196 0x6be1f682c5119e 0x23fc65f8d311019) (w 0xb1642383ed111a 0x2e14280cd351151 0x198c0d78847058a 0x35fc67141af835e))) (q (q (w 0x11fc1f68849058b 0xfb446788f30ad3 0xb4c5ee8b8c8f17 0x1e943948aa908fe) (w 0x19341ad8c428f3f 0x1e2c31084cd1122 0x1d5a423c1af0d3a 0x22a421381311506)) (q (w 0xaa426687b91122 0x1d5e0d7878b0c42 0x211a51dc35112ad 0xb8c4ab47578eae) (w 0x1e2c3308756908f 0x5de16981768eaf 0x186c327844310d1 0x4f41b186a10996)))) (q (q (q (w 0xfcc5a38de48d43 0x1b3439287a1147a 0x34cc34e478b88fe 0x199c5c28aaf1a6a) (w 0x2e620d7c757035e 0xb4c1ba87090d4e 0x2234406864d0692 0x3b021bac1af07da)) (q (w 0x32fc45488a101fa 0x6bc44688f906ea 0xdd63ab866307da 0x168a3abc53109c5) (w 0x2722434c3d70b66 0x81c1c7819d0c1a 0x2fa423f88cc9393 0x2d1e25384e2955f))) (q (q (w 0x12ea5ccc38f1881 0x14842a24a0b9416 0x310e1148e5097bb 0x1672635c11713e5) (w 0x323a568c59f15a2 0x71c0d14c738cc6 0x1934079c0f30686 0x293e52782e6997f)) (q (w 0xdda448c4271121 0x33d632683778692 0x70c1b38309031d 0xb9c6e283430b06) (w 0xff41ff84010c9a 0x32fc27384e50c22 0x152c21384ad1b46 0x3402184c54f03ca))))) (q (q (q (q (w 0x2cb46474367829e 0x10ac2498cf50fca 0xf9a1fec02d0a96 0x3cc0d184e5002e) (w 0x3062079c64d0686 0x10ac59443ff9a12 0xff42a7854b084e 0x153c69b8da28803)) (q (w 0x208408683668c23 0x2ca6016883d1006 0x3cc3148cbf0015 0x79c5948da301e7) (w 0x10ac1fe8401092e 0xff62a7854b084e 0x368c2a7842b01e5 0x363c27f40f38c22))) (q (q (w 0x192414f85e30803 0x10ac07988e90c9a 0x3ce1fe802d084e 0x368c32681c703d5) (w 0x3cc2498a4f11d2 0xff4016854b0a9e 0x293c18488e881e7 0x3cc1fe802d0a96)) (q (w 0x10ac07981e9092e 0x3ce2a5854f084e 0x70a0e3c8b10c99 0x12a426285030686) (w 0x152c20082e68387 0x71c32681c311ba 0x3ce079854f0856 0xfe20e1c9950e15)))) (q (q (q (w 0x1ab4529817d1736 0x187214fc7bf0f7a 0x225a184c1fb03fa 0x1d821a1c895005a) (w 0x138a1fec3ed005a 0x14bc682440187a2 0x26561c78c188c23 0x32ba200c52f0801)) (q (w 0xb442f4a4f8a5e 0x1fea5cdc8631653 0x169a657c8e7005a 0x32fe31484e30c2e) (w 0x355a67ac61709c5 0xe046764cf78c4e 0x1fec00d801f085e 0x35f23fdc4910502))) (q (q (w 0x14ac0794d058a5e 0x1d5e31387569a13 0x311a698c00f02d1 0xf7446d4c478106) (w 0x9c0bc43dd8bda 0xf2414448db82fa 0x236c33b4289846a 0x1c2449086a71786)) (q (w 0x1a445bb4d338e0a 0x1a46024804d1912 0x38a25bbc04d1bd5 0x303a644c6270a62) (w 0x32940bc817f0096 0x15742d4859c981f 0x29c4494ca58c42 0xac5084d378fb6)))))) (q (q (q (q (q (w 0x5fc25f84bb0096 0x13c2c94d7d82f2 0x309e613817d009a 0x276c3188d0d1809) (w 0xba40268dd6980b 0xc7c19188db02fa 0x1be45e186ad180a 0x138a686c6310f7e)) (q (w 0x138a30ac6150c36 0x35e26bfc383070a 0xe3c3354d958692 0x1fec2aa4d9985a6) (w 0x1e9c0f48d051b32 0x34246ca8b9d0102 0xcb438182d30cce 0x1e4c2ec4b9d8eaa))) (q (q (w 0x11ec5d54d958dc2 0x36662d485829757 0x2bc266eccdd1bc9 0x2ed426c4af18782) (w 0x69226cc91d1646 0x250c6c141a58782 0x1a9435189bf123a 0x234a591c10b02f2)) (q (w 0x220a5dac02d07da 0x182471c4d838362 0x7f42d14da39392 0x218c31483d703f2) (w 0x14dc29a82909b67 0x225c1f683429b8b 0x2e1469c8b9a9ba3 0x1d5470687729737)))) (q (q (q (w 0x16d42d787030f32 0x2a84330832d0656 0x64009801d184a 0xb0c16b8d769bab) (w 0xe3c3e4878a9aef 0x361442f88670692 0x16a42538755173a 0x21bc1698aa10612)) (q (w 0x37543af862303fa 0xcac3cc832d0e06 0x740098019184a 0x19841b485748f17) (w 0x1624311828304fa 0x160c435478b8f16 0xc5401688188f93 0x7dc00c81fb0656))) (q (q (w 0x2ce25cec78b10c6 0x16542f28de30a2e 0x21ac4f6875f0782 0x2aa43c3867b150a) (w 0x218c6a586f50dee 0x21dc5ce87990f16 0x64009801d045e 0x187c33085748cf7)) (q (w 0x19ee33d87f48f0f 0x187c33d8b331099 0x1c0a33dc8770fea 0x16c44e94aa985a6) (w 0x7e400c8299065a 0x19846c549d383fa 0x2ccc3eb81ae9667 0x21bc4e9802d0ec2))))) (q (q (q (q (w 0x21dc3c588630cf6 0x64009801d0fea 0x1e2e25383088cf7 0x7dc0528a6904c9) (w 0x1e9c3df870f03f2 0x743dd87a517c2 0x1c0a4e9c0190026 0x1efc38789d3149a)) (q (w 0x18b400c801d0026 0x1dbc314859f0bca 0x1d7c0fe81f907fa 0x21bc00e80190026) (w 0x240e21c890293a7 0x4c534c3fd10c5 0x33da59cc01d0032 0x33144334b9d8a62))) (q (q (w 0x27526eacb9d19ef 0x145c314828304fa 0x1d7c4378b391baa 0x275600e80190026) (w 0x2ce628b853119ed 0x33de33181e90a9d 0x21546628ea70f1d 0x1d542ea82c910e2)) (q (w 0x1e642fe886f0b5a 0x21346f28d77064e 0x4c00c847f07ea 0x1d541c78bc5003a) (w 0x11fc1fa884d0b5a 0x1e9c59c8cf710ce 0x25ac52987a517c2 0x1ed43de87bb0e1e)))) (q (q (w 0x1e2c42f862d0f7e 0x179400e80130ebe 0x274c4ea85970032 0x4c00e8a6910de) (w 0x2e9438145978032 0xff43b7862910d2 0x4c00e81fd03f2 0x165e2cb886f0032)) (w 0x4c00e83fd0cf5 0xef41f9475f8032 0x1e2a228c45110d3 0x78b8c4e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,8560329696078257004680),(5,1108007568822427798),(6,207993875794555023565875363844),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(22,712789),(28,1044949476249747589),(29,71335072983970160288530573),(31,117111143047301),(32,70126147164364328548991125),(42,1261054628464893974),(44,128450951049373550557331463),(46,9076843046387410083975),(48,13825794191),(51,1108007568553951367),(56,8523206493555462152217),(92,761166616981053492),(101,1933373),(102,70126147096801536703266948),(111,9445759883222092750990),(118,29319144656560684773179400),(120,7342691439533838475398),(121,140752589668571),(123,423365854844108822),(124,15101313184),(125,3579091728799551922196),(141,8120885333),(142,25388475337673277540712452),(143,1612345298024325127),(173,991279),(181,14362542231),(182,6789163017631221293095),(183,14362534021),(185,2621689),(187,47831507476488),(203,1585320401323008069),(206,30528992813381748808515604),(207,1031441426146336915),(208,7416419867933875028103),(210,31133418915280304214450201),(211,3726679198787932069917),(212,1387137825643929620),(215,9187505486533808685143),(216,8412530502476195242009),(222,15975150599754777567237),(225,176478864670761),(226,66524010487828),(227,2097273),(230,125909182619801),(231,224857241894961),(247,15089819494550180372486),(248,7416352313939464470676),(249,140752589545632),(250,2150165702038314504837535380291612),(256,11363433064927097757716),(257,154484739457046),(261,1387164214124494893),(263,10773132750418941878276),(264,10773348923201055662084),(265,10773389486384832880644),(273,810742502202318980),(274,1026915284316102788),(277,202326044966953),(280,2693494877130267500564),(281,196819494387759),(283,1116958684124225559),(288,105014636109975),(289,126455716831366),(291,725163654659670032),(292,125359426805908),(294,900773258164101192),(300,810733705034899477),(301,68010268464384321278771216),(305,1044936280432255139),(310,2951807851951399550984),(311,762601289780520574314646487046),(314,1933537),(315,136902016925852),(320,1013429776952729733),(322,136895036563481),(323,102266259734690),(324,56630687506439),(327,762659319474357767117593583620),(328,981897982156111924),(331,851279296895164548),(332,616563963369094323334083297414),(335,7647077554179324191286885519400968),(336,1026924079872188564),(340,9445854479156642119833),(342,118211795853513),(346,1076465326986903709),(348,102266662445202),(354,53332153073695),(355,21475221521),(357,423386195809214484),(371,17181737169),(376,1108009767241474195),(377,1031441426146295955),(382,1603411766250340388),(385,1607818055877165076),(388,16510501027),(397,9150287705672744869909),(402,136351858229289),(415,9445840977704145813660),(417,117661972725812),(418,1153056759973920974),(419,16712007895),(426,59489890207579233004888689873069998096),(431,851279847053607069),(435,66522534060052),(442,1026937826451980375),(443,12684566545),(446,188022797295683),(447,1035886744006369328),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(460,11953868503918762827780),(461,1387164214124453908),(462,812186592452325406393152118854),(467,117111478493317),(473,954875284611965060),(474,1026932878649892996),(475,1026937276964839556),(481,169330495365149),(485,12027664488512367419398),(486,12027736546106405347334),(487,12027736550504854511622),(494,1044962122311327951),(498,963883583378350214),(499,1035941177416278150),(500,131407076245678),(502,14295179351),(504,69218862422772157221511304),(506,202317522141225),(510,657599221734514775),(511,544994935452770372),(512,9076811512392852299977),(513,136904701313193),(521,33551602663459632861003820),(522,13245226163519336554518),(523,999917328669024391),(526,828761848245624985),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,986377388634980484),(535,119860593524899),(539,59157582658987022389330030969271533572),(552,108210962383546307593183300),(563,140753998831806),(574,1040447525889581191),(590,815249400095998073),(600,495449291633590320),(601,9187527980335105744968),(608,7379161553578062700611),(611,1031441426750709908),(615,1020094631340550533447124434950),(620,124831036716118340599857174),(626,122060220711062),(629,1013428127551529110),(636,1531276106215890964),(637,140749166624925),(639,1153058409241362638),(640,1153046863228117173),(649,262470492295739760873408970758),(657,20804984885),(658,3468379737509561810964),(659,981897982156013608),(668,1153046863966626006),(671,1008859098793811993),(672,1013429776953188485),(680,8264848494286016135264),(685,15089896044747857125382),(687,1121518367436087431),(689,15089819494548301324294),(691,102762421355449467036540948),(692,1117009812086513737),(694,140752791019680),(696,15385071001765436489764),(698,1153056759973658798),(701,55616380669044203415732247),(709,123706736394397),(715,89620466311270),(717,8194856082979735404881305390972934),(720,1071984270166769830),(722,14295670931),(741,1153045213624901785),(742,1657368647431487533),(743,7859159753297432559769),(744,15436906723),(748,1639370194458083372),(751,8449626711987856973988),(753,130307430383788),(757,1648378493358686254),(761,126456656355462),(765,175929175973948),(768,3800484190580187242537),(775,1878068121400131634),(776,1153045214095073481),(778,122060220711091),(802,1116958684795887703),(809,1157556511042060466),(814,140751515803838),(820,1751936540138848260),(821,3726548580652896616489),(822,1769950938648330244),(823,1787965337157812228),(824,1261048030589820948),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,15385071001765033975876),(829,10939727896),(830,26391030841352),(831,3578997151558109806600),(832,59378997100592),(833,176474166648857),(834,6912548872),(837,3318025),(838,3350793),(839,3318029),(840,3468379716069084962823),(841,3318031),(842,3350799),(843,3481873),(844,13023761630398553096200),(845,14352044320389790793794),(846,127005673848919),(847,15385071001762416369684),(848,125358621237405),(851,3449113),(853,3514649),(854,3547417),(855,3318043),(856,10201260055),(857,3547421),(858,3383583),(859,136905708339425),(860,3514655),(861,3547423),(863,2400521),(865,3350821),(866,15975119085003753037832),(867,140753528938658),(868,33551491928950896100589612),(871,3579082725450735730756),(872,163279154626568),(874,3547433),(875,14499618272979467206722),(876,262472305979671133941301526556),(877,1783483730447679532),(878,14942340130748496445506),(879,1819512527466643500),(880,1842030525603495980),(882,391846156487041044),(883,454896551270359060),(886,3547445),(887,1400645875143065608),(889,3449143),(892,3547447),(893,3219773),(894,32038784983802034472189980),(896,3350845),(897,756685010740740136),(903,3547457),(904,107604728577300715888910341),(906,3219781),(907,3252551),(908,3318085),(909,1603338098971279396),(911,8264866510883817201760),(913,3023169),(915,180876911181872),(916,3481929),(917,2941257),(919,1121518367436087446),(920,815249400096071828),(921,14610298737421724516418),(922,1153046864033554592),(923,3318109),(924,3318111),(925,734172511369601045),(926,222122824515637),(928,3514709),(930,1612349146651205670),(932,8560329696077853819015),(933,15503990991),(934,14295474323),(937,123615321566895229081010180),(938,1026900988382969956),(939,123709488251078),(940,202317387923473),(942,1843321),(943,10939457560),(944,954843394345042004),(945,140749636485282),(950,194065480204308),(951,963850593599782998),(953,1035908187637710950),(954,64381978300462753186365464),(956,3579091739247999762454),(957,3481957),(960,1616814808764809224),(961,3579060207449779937300),(962,1121456787267821609),(963,136904634253486),(965,14430150819),(967,792313664997628419433094881326),(968,32946918338680239438708780),(970,62642019491828324636486692238606803010),(971,1008886589873487968),(972,810728206269186100),(975,15680187379546696523784),(978,3481969),(979,657604719426961424),(980,60478508630057),(982,1860053722890649650),(983,12081062043),(984,55528894357545),(987,15053002578593220976646),(988,2097325),(992,1031448572636463213),(993,8120664112),(994,391842307860848669),(995,13134568224770857803817),(996,8560307171480164393060),(997,959377232421355654),(998,51177427936563469212387987540404125700),(1002,1031442526463664276),(1003,16711999717),(1006,1265559329550417945),(1007,68915560935102388437680265),(1017,193528073035870),(1021,68010121102127861117100116),(1022,1117012568181407864),(1032,202318260477969),(1036,815235655193903188),(1037,170430141186079),(1046,1071983720276877513),(1050,860291444757594268),(1051,702609372504858647),(1058,871606505633623524487230668829),(1059,454896551270416425),(1061,3800421130838011592726),(1063,193529013477473),(1065,8523395679379461947524),(1067,12618969118932506058783),(1068,9076766473640080891927),(1070,1153058410314768537),(1072,1585320401322975249),(1074,1040457422299799716),(1076,12101528027100852330564),(1078,15906668685),(1081,123710025072775),(1082,176478999117872),(1086,222122824515613),(1096,17181737179),(1106,140752790921426),(1108,140752790921364),(1110,66524480446484),(1111,1002816059322052934992117514246),(1112,1548409),(1113,1040455223880204445),(1114,991292),(1116,1585320401323089951),(1117,6198808653876867432469),(1118,17181581517),(1120,1116972980930379896),(1133,153933305790469),(1139,981902380337037398),(1144,1008926177124515936),(1150,15053034108739421585474),(1153,1477231810236194886),(1154,12618036868861838114889),(1155,2892057),(1156,6510313489),(1157,1819512527667970077),(1158,69823140833611887920095368),(1159,3416421),(1160,8449568166842304110745),(1161,83573018247301),(1162,12618009843414641926169),(1163,11363577188362718978073),(1164,1387155418501259289),(1165,118211594543302),(1166,3383639),(1167,1031437028099858577),(1168,3383607),(1169,20892398829588),(1170,29138736037908),(1171,3800421137436624887830),(1172,153937466564628),(1173,8449626716386238996644),(1174,140753462083795),(1175,423365854844108825),(1176,8043501078399339872396),(1177,6936696433977102311557),(1178,1540282755446104086),(1179,20804182038),(1180,170430141210655),(1181,122060220809366),(1182,1040449725718405270),(1183,1603340847749865477),(1184,968391031363379333),(1185,1387154318519672857),(1186,140754200363223),(1187,2040044),(1188,129754452656180),(1189,1121531562716209321),(1190,1612349146651205702),(1191,117112082702489),(1192,74959156857857227945844756),(1193,1387141674538803220),(1194,1117016417612955768),(1195,3726512548007385628713),(1196,262472003637517751443241058334),(1197,3579060207451055112223),(1198,833250051756556328),(1199,15100977325),(1200,1108003719927357575),(1201,64987179143083960426365063),(1202,66526292385817),(1203,169881459138601),(1204,13134536690778379984932),(1205,3416405),(1206,3579091739247865643028),(1207,8596867351469420511256),(1208,8707894651363880632489),(1209,66526963793993),(1210,74357498236005668642955430),(1211,3514721),(1212,26391030841380),(1213,436900845800882217),(1214,1040449724912705683),(1215,117112082899145),(1216,999917328266346631),(1217,193520556744781),(1218,1013428127148458119),(1219,1843388),(1220,2629943),(1221,117111747322004),(1222,27716370470),(1223,169328347742228),(1224,1540205),(1225,6198795141428650868776),(1226,13134568225872584286281),(1227,9150274193224595308596),(1228,2547760),(1229,2097213),(1230,66526963794000),(1231,226505905651792),(1232,262470492037476332793191841836),(1233,140754200223928),(1234,9445633786827888050248),(1235,101167217746067),(1236,959370087072440467),(1237,7933005284632488460420),(1238,3557007382),(1239,2531449),(1240,66524010545172),(1241,14430150804),(1242,7859069664260307075112),(1243,17181352093),(1244,6510329873),(1245,53332622835753),(1246,1044947826982305928),(1247,3416373),(1248,391846156487073817),(1249,2793781),(1250,25692699239112873404039188),(1251,120410953269398),(1252,30528992889953937791459348),(1253,74961259836229473207877752),(1254,3579082728199984545812),(1255,16712007864),(1256,13504412838869617721397),(1259,8120606749),(1260,2629753),(1261,991280),(1262,9445732866023784480916),(1263,13134581735571753304113),(1264,11275468849),(1265,3383655),(1266,1531270607113969684),(1267,193529012559952),(1268,122060488810643),(1269,77682044230938697873653928),(1270,16711983305),(1271,227052506890262),(1272,454892702778335261),(1273,32988906012692),(1274,3557007380),(1275,3557007385),(1276,7416311777694326096017),(1277,21475328041),(1278,9187433413538822389784),(1279,3726512548007385571366),(1280,21475328017),(1281,7416419867934143488133),(1282,1441321209106374676),(1283,170430141210649),(1284,8560320698775009566884),(1285,102770058275970783923052564),(1286,122406432757876082136391684),(1287,13540387581146570522690),(1288,32039670540121858879045636),(1289,3449161),(1290,3579091732649990455304),(1291,3579091732649990471688),(1292,1076480171736342663),(1293,1540281106178498585),(1294,7674638256168252833801),(1295,103915996954786),(1296,3449129),(1297,235851754487888),(1298,169328817643556),(1299,262473514794756239832910438404),(1300,1044961022799618249),(1301,21476384816),(1302,2302000),(1303,2695216),(1304,1044961022799618212),(1305,13758931132),(1306,20804182054),(1307,103915527094429),(1308,13134545706772720951337),(1309,3726481021160592318493),(1310,10920927384338698674214),(1311,30830486416546749686530052),(1312,140754200363239),(1313,53332622835772),(1314,53332622934076),(1315,486445391383273513),(1316,193520556802121),(1317,423386198426689567),(1318,2621481),(1319,9445746393866841956512),(1320,1585328099045417054),(1321,3514697),(1322,1031444175731146949),(1323,24181209932205710035435528),(1324,153941761531912),(1325,193520556818449),(1326,3407920),(1327,12544240884268099321929),(1328,9187528014426543653016),(1329,871579912770928300139842642012),(1330,12101392913613734617113),(1331,8412616116498780954676),(1333,176473696837640),(1334,1531305793096949828),(1335,3578997151558109700116),(1336,12101501001654193168409),(1337,1387155418031357977),(1338,3579082725450735714312),(1339,1477234008990990404),(1340,3579051196404717559828),(1341,495455339148984400),(1342,486442092244631600),(1343,3726679202636424093766),(1344,12101519022650443767878),(1345,1121501322656710812),(1346,1333121018595975206),(1347,3547385),(1348,123709488251030),(1349,11363577184513824161817),(1350,46732801204249),(1351,180871340670984),(1352,9150256162880952434741),(1353,3579082725447514095624),(1354,515045322516465967765447049350),(1355,109960827248721),(1356,900766659550552089),(1357,756683907134595081),(1358,1044961022799356068),(1359,170426852696089),(1360,2040040),(1361,98967321780276),(1362,12544222866021097775172),(1363,12544222866021097381908),(1364,756685010740740145),(1365,1771072098453726330888),(1366,391858252255797268),(1367,202323562160225),(1368,1585320401457291293),(1369,9187478404456260116502),(1370,32946955232168386186657838),(1371,1116976278525370391),(1372,153934379556871),(1373,391839557940879368),(1374,270242367599198228),(1375,26389956968468),(1376,1585442998144737372),(1377,12618969110135271899158),(1378,117653515739159),(1379,14361501719),(1380,1072088112990513986994280906756),(1381,20872405040),(1382,103369356119956558155415577),(1383,95668787273862),(1384,74357719601440902301991080),(1385,8560320698775009263749),(1386,1540278906014556182),(1387,436895895179730969),(1388,270242367599198216),(1389,2693494877130267500566),(1390,1261037034399662085),(1391,3579091736498750930966),(1392,1261037034399776787),(1393,900767759061950487),(1394,125908376854661),(1395,12987985061900918005828),(1396,10330505457795518857223),(1397,53332488560700),(1398,4543769842966944693432111093366920),(1399,53332488618032),(1400,3800466180030908145686),(1401,106391670934711007672139816),(1402,262474421489161483201370275844),(1403,9076870067985174544455),(1404,1121531562716111001),(1405,1153058409375146137),(1406,1108007568553975958),(1407,130307430326444),(1408,28412966764657727714304022),(1409,2892025),(1410,122602056712252),(1411,1121531562716209305),(1412,1153058410315104447),(1413,3221536790),(1414,2693440830086247030804),(1415,1013428127551512736),(1416,71636898515908811044323474),(1417,1044961022799282285),(1418,1771072099553237975048),(1419,118211795779732),(1420,123324010841229073163264048),(1421,1603340847750209572),(1422,8486403092793753395252),(1423,10920801280799883444249),(1424,1612349146651058246),(1425,31133049917337438513209366),(1426,1031441426817859781),(1427,140749636509869),(1428,14228414551),(1429,69823804902881143901438114),(1430,1040455223679312073),(1431,107606942186582415551791124),(1432,1153049613081206997),(1433,16711999689),(1434,1121522215726686392),(1435,1612345298024710185),(1437,136901345788066),(1438,436900845800882224),(1439,29319919473868719998050324),(1440,8782530966338520241272636886368262),(1441,1153045214363574432),(1442,9076838540034976899143),(1443,1108007568553976006),(1444,1108007568822427783),(1445,136904701681848),(1446,123700897030169),(1447,1612476689999912967),(1448,136895707988048),(1449,7220787912409933663549492291813412),(1450,936859236700323909),(1451,3579091739247999860758),(1452,959382182505652377),(1453,1022420481855627428),(1454,4848050552863134104548209083949192),(1455,12101951365465422241817),(1456,1477220814515478536),(1457,1022418282630906004),(1458,117110337872029),(1459,1013430327111630998),(1460,123709488152726),(1461,12101501001654058950673),(1462,140751784190100),(1463,10920801280799883427865),(1464,13208332683068834390057),(1465,999912380665405587),(1466,1396239036230049817),(1467,2150158270771006118231380328521732),(1468,140753998954682),(1469,463918595274252313),(1470,991249),(1471,207265190248496),(1472,21475270685),(1473,136347495112727),(1474,136904298897592),(1475,7047444454062500708488),(1476,102762421323924269040902169),(1477,1585320400853213213),(1478,1477234008990973960),(1479,3579051200253008257049),(1480,117112082505881),(1481,3394583752915957219336),(1482,3579051193653321211912),(1483,136904701649097),(1484,1603340297994674249),(1485,136904298660003),(1486,15973753047),(1487,851228161550262292),(1488,1787965337627713540),(1489,26389956968456),(1490,991273),(1491,609136020754357694537387278470),(1492,15053020599039849799746),(1493,1657385142790660173),(1494,1261030437598470149),(1495,1612349146651205673),(1496,202322756632624),(1497,1585320401255964703),(1498,123153423269975),(1499,24696938544),(1500,8120606758),(1501,3579091732646768836616),(1502,1261048029516054535),(1503,14942159953224739758086),(1504,20804460563),(1505,20803952659),(1506,1531277205727518788),(1507,10330568534579856220180),(1508,26297162171447533185081369),(1509,1540282755714834454),(1510,1261054626988498963),(1511,118211594543305),(1512,9150589481488167305336),(1513,15238406777399262388249),(1514,414377897042845716),(1515,9150553451591300980856),(1516,117112082702469),(1517,193520556802127),(1518,12986944727638283509791),(1519,65894390187793823386845316),(1520,202317522083857),(1521,99135643833552435346219033),(1522,1477255999693332548),(1523,111234605129682484588019756),(1524,24696938576),(1525,170427658002457),(1526,1950110317778518038),(1527,4026941462),(1528,20804984882),(1529,130856783634622),(1530,74960337607122626161082516),(1531,118211795656861),(1532,17181745357),(1533,12987408601149419987016),(1534,1040453574143418569),(1535,1013429776953188487),(1536,1585320400853270557),(1537,131404324577447),(1538,8120557590),(1539,1612464595372122159),(1540,923348437818286213),(1541,227055460081689),(1542,544994935452770340),(1543,6896712543703828633564471602913300),(1544,13209454080476299665487),(1545,66522131365896),(1546,66522131382280),(1547,20804558870),(1548,1603340847884836932),(1549,17614157431096058850378155918396276740),(1550,31133418915284153847300127),(1551,10551960975468025602070),(1552,17614238568165740544017971682778382365),(1553,2302073),(1554,2039992),(1555,108209191496116882018344967),(1556,463924093772226582),(1557,2621629),(1558,2097261),(1559,108312969494662),(1560,10920927381589449711621),(1561,140750307573922),(1562,1265537886321950728),(1563,125908511531209),(1564,968391031027835037),(1565,122060220710935),(1566,1603372184301772868),(1567,118211795656857),(1568,195720251220036),(1569,262463237744544753136515039236),(1570,7859209291242790887558),(1571,1589810803387867158),(1572,13134536697924198670341),(1573,238046817804313),(1574,3547196),(1575,9076798001594171441302),(1576,1387164214594281513),(1577,14698586308),(1578,227055661408287),(1579,235851754471504),(1580,1108009767845666994),(1581,423355409080950803),(1582,12101519016052702519301),(1583,114907086069852),(1584,14698602694),(1585,28412966733119335914717204),(1586,9150490359409638965264),(1587,56628070391830),(1588,9076798001593969737874),(1589,382838957232504861),(1590,12913148744694349021214),(1591,9187514494832574906515),(1592,10367398970685036765209),(1593,1035951624253268174),(1594,16712040636),(1595,70126110207819738898301060),(1596,74357498236005667501834374),(1597,1121531562514907305),(1598,1108007568553951303),(1599,959382182505652371),(1600,56628070391816),(1601,1067478469435760772),(1602,1153046863228321993),(1603,12027664488512367419431),(1604,15101255870),(1605,170431214927919),(1606,131407076245695),(1607,1153047963343970510),(1608,1396172512689307655),(1609,421967749342159459622477478531062644752388),(1610,1477290084553793604),(1611,900775456516120606),(1612,1860040527677202491),(1613,1153058410314670233),(1614,1585320400517718047),(1615,125359426805970),(1616,881501563282706316697627066372),(1617,1153046863228321992),(1618,1121527164602982598),(1619,1121527164670107874),(1620,77380329302881304672002182),(1621,1153057309595443400),(1622,1585320401457192977),(1623,981902380739707084),(1624,2951807853050911178760),(1625,75264118800228996913627304),(1626,136905708282040),(1627,16711950520),(1628,60754721230774898969837608),(1629,7416419879479216906373),(1630,262463237486299344951694114820),(1631,8781690632659889864870),(1632,12101519022649973981192),(1633,1603411766250586180),(1634,66526963810377),(1635,6789217058628868120709),(1636,202317388062737),(1637,63778253305456582278062212),(1638,193520556802065),(1639,74960817064825511073480744),(1640,50780529785106249844572200),(1641,1612345298024783945),(1642,828750302635262087),(1643,47831977345055),(1644,3022896),(1645,15369470125),(1646,33249260505570787199418406),(1647,40133852315665),(1648,6198813158030546354216),(1649,1585320400987488287),(1650,3375225),(1651,1108003720128938134),(1652,1657384043010400304),(1653,8560329690578819547270),(1654,14430150852),(1655,140754200281278),(1656,125908377288905),(1657,1477220814515544081),(1658,1108010317802823878),(1660,1603340847884836900),(1661,3579091739248268337174),(1662,544991083806138388),(1663,1540278906820018201),(1664,66522131382292),(1665,1044962122311262409),(1666,9445746393866841620625),(1667,83021248274452),(1668,140752589643991),(1669,13134536697925339783204),(1670,4464589483685049475094),(1671,123314344747336099095494722),(1672,8120582166),(1673,8120606742),(1674,1108012517295800498),(1675,1153058410315161769),(1676,169328817643540),(1677,8744783615018199654548),(1678,14295908485),(1679,544982286102372374),(1680,1544786351315173398),(1681,75324666880020),(1682,1261030437329993745),(1683,21475172369),(1684,118211795460249),(1685,2621487),(1686,12544222866020157857817),(1687,6641530511650326749316),(1688,83573018345605),(1689,15090882344060360769542),(1690,140749904978069),(1691,6641516992599805034512),(1692,136904298913976),(1693,1153058409174179988),(1694,117111478526085),(1695,65894242622850078675615876),(1696,65894021054729772913016965),(1697,29058572317),(1698,56631627259945),(1699,8449455562006065258644),(1700,14610321265866765189166),(1701,170431214952489),(1702,11363649242107861958661),(1703,950360688592978068),(1704,1013428127551529120),(1705,8781695141208057897161),(1706,8120508433),(1707,135255903969502),(1708,9445764409914954465364),(1709,175928101806101),(1710,96717976684280812919078941),(1711,170428396429350),(1712,1387155418031472669),(1713,1040449725517054102),(1714,1819630178432040989),(1715,13208364209366677250121),(1716,1657385142521823249),(1717,810731502656217112),(1718,3355836438),(1719,1540282755445891091),(1720,1585320400316342301),(1721,16711590045),(1722,837766848812695697),(1724,16711950524),(1725,1855536378965319711),(1726,6896712543703496560642099014475796),(1727,74357129229031411410845828),(1728,1108003719927685270),(1729,68916667739741308687400985),(1730,2039996),(1731,170427859329049),(1732,16711925950),(1733,140754200355017),(1734,1603336999258398788),(1735,140754200355045),(1736,1603336998251765833),(1737,65894242622850079749456006),(1738,32947139744644019507281964),(1739,16712007905),(1740,9187519006130528878756),(1741,8560329695528098078856),(1742,125908377215124),(1743,1031441426146566297),(1744,8215138491070938470153360337158150),(1745,102762421292392473237463060),(1746,193520556679197),(1747,262471399174598936929398964252),(1748,117111142981785),(1749,127008694321327),(1750,7932928713543084351635),(1751,8043721778971679006760),(1752,202315508604967),(1753,1044962120633180246),(1754,911157118063833467322133741634),(1755,122060220457095),(1756,122060220211335),(1757,123323420585954960468361245),(1758,871606505633623526136498110493),(1759,1044949476249731207),(1760,6491064351629503745803994167164934),(1761,1843309),(1762,1004420928095289396),(1763,124808865546388),(1764,1013431975439212689),(1765,193520556818509),(1766,13909331475868269846596),(1767,9150292209824074612856),(1768,117659824758836),(1769,252559716987521837668862312452),(1771,262463237744553761983627837444),(1774,1193490186344906756),(1775,178283314408939000453610389508),(1776,12101501001654192971784),(1777,16712057054),(1778,1657385142522028080),(1782,12101501009351378804804),(1783,2150173130585465942759040969359388),(1784,11363649242107862130708),(1785,8191322730618124664967),(1788,103915929854108),(1789,119687567288493311217205314),(1791,9076870068535266394247),(1794,828750302635253896),(1795,1396172512085401625),(1796,9187541524128665772196),(1798,1152978136234106921),(1799,12101528030949210136644),(1801,29059375154),(1802,492749102924242514252317917318),(1803,2150170653798360943369593620054020),(1804,207263780880409),(1805,14430150789),(1806,10773132750418941878293),(1807,1603336999258267693),(1809,1477256000834183236),(1810,1842030525804879918),(1811,8560226109437932413073),(1813,274848683283127074027672223748),(1820,12544240880419607224340),(1821,14647043593583743655945),(1822,3456759802610970293228242346074146392454111236),(1823,421967749342159459622588177011004198297621),(1824,153933305774099),(1828,13134536697925339521029),(1829,107607384908447333017559113),(1830,12101424440460393652249),(1833,202317387923497),(1834,13208359705767049830470),(1836,21475328045),(1838,1657385141380980781),(1840,1933433),(1841,1585320400853270605),(1842,262470492037476332793393225777),(1844,262474118076930293647676858374),(1846,1540401503373287455),(1849,2621457),(1850,15976758422209103831069),(1851,119989023840511190087385094),(1853,202316515500080),(1857,202317387915335),(1858,1261055727171215367),(1859,1387137825308483604),(1860,1031448572636536996),(1861,15100977309),(1863,1914090321282146352),(1864,170431214927913),(1865,30528513261094473547677716),(1867,1153058410315161801),(1870,1026920231581491348),(1871,9150287688079015387221),(1872,1035947774888738918),(1873,9150490368207477612664),(1874,8560320698774204096645),(1875,1477232909882040388),(1876,74357498236005667501695111),(1877,1040457421494231173),(1878,8781695141206782714022),(1879,981897982156275784),(1883,16711647341),(1886,463926290983329833),(1896,1819512527668027438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d846948b810041 0x1c3c00c801d0026 0x743b7862f0f7e 0x12724e9c0190026) (w 0x7ec4e988511032 0x127240cc01903ee 0x214433d81f703f6 0x32245538866893b)) (q (w 0x9f43da896b06d2 0x7440c876f0506 0x126c31780190026 0x843b786270612) (w 0x3f400c8013003a 0x1d7c24e8851025e 0x1612010c7f50cf6 0x7dc1d0849d8bb6))) (q (q (w 0x14dc21749d383fa 0x39cc3d349d58a6a 0x25443df81e30e1e 0x64009862b0c62) (w 0x2d43d34951803a 0x25440d581d11ce6 0x22b41a483511026 0x1efc38784270506)) (q (w 0x7400c80130c5e 0x19d411a8a3483a3 0x313443888551da2 0x322c0e881070232) (w 0x18bc3df86f905c6 0x1d7c01088190b2e 0x10ba0e8c7f50cf6 0x25464ea86270016)))) (q (q (q (w 0x7c60c681f10661 0x3422534c8b50cf5 0x344a59cc42f0cc6 0x2c3c2728cf7828a) (w 0x2c3e0f28b390a5e 0x12ec59cc1071ced 0x51411a893b0936 0x343c4ea8d13146a)) (q (w 0x1ed44b588550896 0x1be464586e10db6 0x2c3c43386310f7e 0x165c40c83511026) (w 0xd2c438834f05c6 0x1d7c3b781d114d2 0x7401087f50cf6 0x25422cbc0190026))) (q (q (w 0x7440108d13028a 0x4c00e875f0ede 0x862cb867b0032 0x74611a83c50b29) (w 0x138a2cbc4a10975 0x145c63e467b8a2e 0x1fd622d83e68ebf 0x36123d4c2d30f51)) (q (w 0x30ac63a48138692 0x25641748bea9033 0x29242a384f1156a 0x359c11985fd1756) (w 0x24844f187a512ee 0x2064382870b0e1a 0x1564211844b0bc6 0x16c43aa877307d2))))) (q (q (q (q (w 0x4c00e82790b6e 0x21c442a827d0032 0x8423f87a9109a 0x53c68642338bca) (w 0x392c6f28959059e 0x1e5448789770f4a 0x13c43da87bd0f76 0x21544b98cc50c5a)) (q (w 0x1564010847f10e2 0x34cc0a789588f2b 0x29242a388fd09e2 0x359c0e885fd1756) (w 0x1c344f187a512ee 0x21dc40c87050e16 0x108c22585e30f2a 0x11fc438885504f2))) (q (q (w 0x279a3cac5610042 0x20643868de312ee 0x1eaa3d4c47f0ba6 0x11fc3d485fd150e) (w 0x9f42c4879507d2 0x1ea666c8de48f2b 0x20661698a2f14e1 0x1f060fe81f70f81)) (q (w 0x3f40bc8e3b02fd 0x1ccc7688851062e 0x21540fb81fb0dba 0x25461a4802110e2) (w 0x1e2c3aa8a8110bd 0x3a9c2fe83890f82 0x4c00e845908aa 0x1d823e0c47f0032)))) (q (q (q (w 0x1f044a8850b0f16 0xdcc16483fd0ede 0x1c3c3568a530f4a 0x1efc3de87bb09e2) (w 0x22d431a8cc512e6 0x1f0600c8013003a 0x20ba4a8caa90f51 0x1e543e449d58a3e)) (q (w 0x17940fe81f70466 0x1e2c64784230766 0x145c1f586611bc6 0x1f0443b89d50ede) (w 0x64009801d0ee6 0xee440c87028467 0x742cf85a70b62 0x7f40fc80190026))) (q (q (w 0x16c44a847958042 0x2a8400c8013003a 0x188c11987950bca 0x4c00e89d50ede) (w 0x2d443e088770032 0x8ce3e0887708fe 0x368a0d7c1af1651 0x144c1f947958226)) (q (w 0x1e2e3c5876e8f83 0x7400988c107fa 0x158c27c47c98032 0xf2c38e87210dae) (w 0x2eac3a2805708aa 0x8cc4388855129a 0x1cc442848198042 0x7ec07e81130e76)))))) (q (q (q (q (q (w 0x36d2398c17103ee 0x12ec27c853d0a16 0x12b4217844b0e62 0x21ac4e983090936) (w 0x8cc42d88551032 0x6400e80130ede 0xac609473b8042 0x10bc285844b144e)) (q (w 0x126c25684bb097a 0x21c42b089d30612 0x25ac010823310b6 0x1dbc313862d0f6a) (w 0x6400e801307fa 0x1644643858e9033 0x21ac398881892a3 0x1ccc38b89510ab2))) (q (q (w 0x260c119887110aa 0x25dc010854708e6 0x1dbc313873b0f7a 0x1ecc4f187bb0f4a) (w 0xff431687b512d6 0x1414009801d0032 0x1ed44b5873b0a86 0x1ef44bb87b313c6)) (q (w 0x189c31687bb0f4a 0x7400983fd0ede 0x15840d8473b8032 0x12f40158a270112) (w 0x8cc184849b1022 0x141431387bb0f4a 0x1a346098d010096 0x1efc3568d7d1a1e)))) (q (q (q (w 0x260c39887b512d6 0x4c1fe876f0042 0x1ef44bb8019003a 0x179c42a88710c5a) (w 0x245c36443098e76 0x17a40108a051da2 0x21c442a85e70dba 0x35f428283090f32)) (q (w 0x260c39d85e70e62 0x1ab4376896b12ee 0x1efc3da87bd0e1e 0x4c43880210c5a) (w 0x1e62184c019003a 0x1c0c39881b119fa 0x36cc2d587550b66 0x216c184886f07fa))) (q (q (w 0x64009801d0466 0x23043e4885f0042 0xc2600c801d0026 0x99c13180a905bd) (w 0x98e42685bb0652 0x8cc42d89ed10d5 0xb8c6a642df8612 0x43c49f877f0dda)) (q (w 0x243c58d8d4c87fb 0x5fa39dc20d137e 0xb7c39d86a507fa 0xb4c33e42df821e) (w 0xca4381822f00ee 0x1dbc6d98b350ee6 0x16d4504885f005a 0x7dc00c8013003a))))) (q (q (q (q (w 0xc24119885b03fa 0x252a16fc2df10a2 0x6c4311884d0b76 0x64009801d0ede) (w 0x1b34018857087fb 0x8241698c311556 0x1dcc381855900ee 0x8cc42d85af0b76)) (q (w 0x7416f87550612 0xc2455080190026 0x7f40fb8e0885bf 0xff403b81768ae3) (w 0x216c16f85d30ae2 0x9e413183090466 0x216c13e81f903ee 0x21ba0bbc3090466))) (q (q (w 0x1c440ab85591b66 0x1bac3bd86ab02f2 0x43c1718d4d0dd2 0xb4c55542638b76) (w 0x98c381807704f3 0x43c2b88755041a 0xb7c2e981770f32 0x216c00c8013003a)) (q (w 0x1e9a0bbc3090466 0xb0c16b82650152 0x7dc00c8013003a 0xb4c42685bb03f2) (w 0x8ce184823310b6 0x36946dd8dfb0f15 0x2f0c171866f001a 0x1cc43b08d6d1a66)))) (q (q (q (w 0xc8c0bc817d009a 0x1c3449086a712ee 0x741b987050e12 0x21c442a80190026) (w 0x53c41742338466 0x5de01081770466 0x29ca119ca8d105d 0x98e10387951386)) (q (w 0x365a13ec53115f9 0x14c45bc42df8b52 0x219c31082830cce 0xa640d7428382ee) (w 0x7e400c82df172e 0x218c0bb886703fa 0x10fc07141af8506 0x34ea0fcc3b3088a))) (q (q (w 0x7f633385011a6a 0x1932141c5b71541 0x50414cc5550396 0xcba16fc8a905ce) (w 0x740fe82df0506 0x2e6c01081710026 0x7f60bb88670cce 0x7f442f82330041)) (q (w 0x7400980190f32 0x5dc4338e8b0467 0x248454f882e8507 0xc5c1a4836b0e0a) (w 0x8bc16982830286 0x7f411983290e06 0x5c40d787731736 0x4c0fd801d0042))))))) (q (q (q (q (q (q (w 0x5dc43381f70032 0x50c0e388c08287 0x198c009801d0032 0x35fa009c17710ce) (w 0x6631380130a62 0x1ff20a1c67b1989 0xe141c181431b0a 0x10a400c88f10c4e)) (q (w 0x50e009842d084a 0x50a0bbc32d1849 0x2a820a1c36f0692 0x213c20341af8b76) (w 0x18d43de897709c6 0x3abc05481af1182 0xe141c183810286 0x1c0c73987a70c4e))) (q (q (w 0x64478837305a6 0x4c21684250852 0xb845f884e88033 0xe141c183870c3a) (w 0x1c1449086270026 0x1cc65e40198032 0x5f446d8bc3063e 0x19d20a1c6a70de6)) (q (w 0x2542081c1030222 0x32ba0e3c7330e2e 0x10b421284290032 0xe141c084c30026) (w 0x52c6ef41f78026 0x7ee19484028297 0x7f60be879f0d51 0x188434e85b115f1)))) (q (q (q (w 0xa0e29780668467 0x3ca16fc52b00cd 0x4cc3b743098cc6 0x45c4f2436b8246) (w 0xe1e4b589bf1ac2 0x145e08a070019 0x83c35f808887fb 0x7da001c0070006)) (q (w 0x2ffc00f8007802a 0x15542968425891a 0x1994280c54f03e6 0x19ee69d88a88ae3) (w 0x25ac48789690971 0x1c343b888448dd3 0x30a40bc86ab0d5a 0x5244578d648dd7))) (q (q (w 0x1b4636882508de7 0xfa398c0fd04f1 0x118406c403f8086 0xb4c125404381c6) (w 0x118616987a881b3 0x1cee11783c11095 0x2b7a3aac51f15e1 0x1df23b0c51d08de)) (q (w 0x14c0be47739446 0x3aa463c477b80e6 0xa4c14687c28f17 0x1cc0a98c14851b) (w 0x1e562558c7e8527 0x2a3cfc4711bdd 0x15746cc47a78a56 0x1dc473a87668f93))))) (q (q (q (q (w 0x20be23f8aee9033 0x1262422c16509d1 0xf4400a445d88ba 0x311c2a3484f97be) (w 0x216e2db8afa90ab 0x13920e6c1cd0685 0x14bc20b85530fea 0xa442ed8948882f)) (q (w 0x61422d84e48feb 0x21ae29781f30a96 0x7a43ed80811901 0xb4c449889d082e) (w 0xc8c04086ee882f 0x5140c28d050fb6 0x73468487f5082e 0x16d444982d3196e))) (q (q (w 0x216c43c822f0c56 0x199c6cb8d8f113a 0x7362138d40830b 0x31a20bc12d0315) (w 0x1c8c69340c78582 0x1bbe22089488583 0x15540c388a90685 0x19940c2862b0dde)) (q (w 0xa44332861f0c7e 0x1bbe29685310a66 0x1bbc2a5818505cd 0x59c0b28798830b) (w 0x61633381848ddf 0x2a0a391c6610cf5 0x1e142f286590f72 0x1c8c098861f0cc2)))) (q (q (q (w 0x18ac4ae84cd0686 0x1fd62dd863a8f0b 0x2c7426c870502e5 0x1fe419781570fea) (w 0x1624330861f0f0a 0x362c1ba4173984a 0x15840b9889d0466 0x307441941738cc2)) (q (w 0x2574449822f08fe 0x2a8431f88990b6a 0x227430f862b030a 0x19840b9889b1b1e) (w 0x2dec68b88788467 0x227444d861f1126 0x363c11987f91d2e 0x198430f81731136))) (q (q (w 0xdcc2e981c282e7 0x226419f847f0c96 0xb4c19781851a52 0x16dc2da88791126) (w 0x268c4a2861f0b52 0x34a413b41858cc2 0xcbc0d78ca28387 0x61425386611346)) (q (w 0xab465141c38386 0x362423385350522 0x187c25381850386 0x5cc44b41858cc2) (w 0x302c6bd4173830a 0xb4c28b8b3c830b 0x36243638de28387 0x21442ed8dc50467)))))) (q (q (q (q (q (w 0x25240b983430cc2 0x162c13b44678c56 0xd0c4288b9d057e 0x1984619427782e6) (w 0x2de41a48b0489b3 0x11fc26c827f1b0a 0x224c330861f10a2 0x136613b8899035e)) (q (w 0x1e1633088511865 0x37c4d181e3065d 0xb4c34084850fb6 0xd246fc89490ba6) (w 0x1e1415e82b31b0a 0x9dc44c84d910f2 0x5cc1a186610c56 0x16bc2ba40df88ce))) (q (q (w 0x9de330861f1542 0x25ec5c7895d0ff1 0x9dc4498a6708fe 0x21443158a37102e) (w 0xd2428b889508ce 0x322444c8d891b0a 0x30940b9834301be 0x11fc3b9899484ef)) (q (w 0xb4c43a89fa8567 0xacc44981af10f2 0x17bc44e89490ba6 0x22646c2834904ee) (w 0x196464485170bca 0x119c44d80df1b12 0x19840b988950686 0x71a06fc62b0c3e)))) (q (q (q (w 0x357a0b9c9831822 0x120c13641af9ba6 0x9de1e283f6838f 0x2ae40a9822d0405) (w 0x1db42a442b38c1a 0x119e6e2893a8687 0xf9e6308b4907cd 0x19ba063c469018d)) (q (w 0x246a234c07900e6 0x136622f845b125a 0x22822d7c623168d 0x3774042476d81be) (w 0x1e1624285448ee7 0x227c3fc82591af9 0x1ed44b587bf0d5a 0x47e08f8c9084b3))) (q (q (w 0x1034272806d14b1 0x22846e88e270ff2 0x3aac0fb47f581be 0x187403280f519d6) (w 0x28a414884ad138e 0x15742d585a30bda 0x374431383d7105a 0x187207ac0df1142)) (q (w 0x143412c485b8f5e 0x38542724259902e 0xaf43fc814512c6 0xa1c5f5831f044e) (w 0x205c19b83391abe 0x143405489a112b2 0x267443c89830a0a 0x17e416988950a8e))))) (q (q (q (q (w 0x22d44ed8c37059e 0x176c2ee8dc50cbe 0x1334428889f111e 0x1be42f485e70c4e) (w 0x226440887db0f7e 0x1e943de8977173a 0x20b444e862d0f76 0x37c4508dd10bca)) (q (w 0xaf606f88a11cc2 0x37422fcc84f09c9 0x21c606f88a1186e 0xa7428b88350cbd) (w 0x193c40b84491562 0x176c1d0891f091e 0x25dc44a8dd10c4e 0x2284438862f0f7a))) (q (q (w 0x305c2c7429d81be 0x119c27181450772 0x189c15e829d1b8a 0x278c3df86f91ba2) (w 0x1e9440887db0f66 0x3d444e862f0f76 0x2a8a43ac0df1142 0x213c24487f50b72)) (q (w 0x1ab44288dc50522 0x1e9440887db0f7e 0x21d4256862f0f76 0xa7406f88a11ba2) (w 0x1eec3d288110fb6 0xa7606f88a10c5e 0x20443ed80a91545 0x228431787bb0f4a)))) (q (q (q (w 0xa343c8487581be 0xfd42ff847b08e6 0x16e4277887905a6 0x223c203840f109e) (w 0x1e9415e856110a2 0x374443a862f0f76 0x317c146c0df1142 0x25ac44a84b90712)) (q (w 0x2284438862f0f6a 0xee42c744ef81be 0x21d624d860909c6 0x12b4281855710b5) (w 0x21441dc884f0b1e 0x18bc3d989e31b8a 0xaf431380f5113a 0x216e06f88a11ba2))) (q (q (w 0x1fd451b85770c9d 0xa4424485f1051a 0x143440b885b18c2 0x21446e2887509de) (w 0x22546e88627057a 0x1ecc4f187bf0d5a 0x1eec3d288110fb6 0x3d444e88710c5e)) (q (w 0xa3614e80df1142 0x247c1f48df90c9d 0xa7414684230bb6 0x1eec3d288110fb6) (w 0x37c45080f50c5e 0x198c3088c8c851b 0xa3444c8b9d1912 0x37c45080f51ba2)))))))) (q (q (q (q (q (q (q (w 0x89c62587be81eb 0x20cc19982690c5e 0xb0c06f88a10ff2 0xb4c43c80a90b66) (w 0x22844ed82d70fb6 0x30bc205428d81be 0xb4c43c85b304ca 0xc8c11383730586)) (q (w 0x18bc4ec87bf0df2 0x25f437781670142 0x22846e883d7051a 0x375a146c14501be) (w 0xc7c11a82e905d6 0x1be416782c90646 0x18bc4ec87bf06e6 0x227c44786ef0046))) (q (q (w 0xa3444e81451ba2 0xe6214ec0df1142 0x33e42b787150baa 0x2240018bcd0d12) (w 0x305446d8c271bbe 0xfac44788330ab2 0x1efc356889b028a 0x1ecc4f187b5121e)) (q (w 0x2284146889d0c5e 0x3d414e87f901be 0xdcc16982d7059e 0x228431787bf0e1e) (w 0x276c450400381be 0xab4233428d81be 0x37c4508dd1094e 0x22842338dd0853b)))) (q (q (q (w 0x306215ec00301be 0x28440b983970bee 0xcf419c860f093e 0x309c12c81ad0dfa) (w 0x227c44785591822 0x226c1f58dd1099a 0x5c4001829d112a 0x1ed448787bf0d5a)) (q (w 0x1ef44bb87b313c6 0x37c45080f50c6a 0x5ce14682c9059e 0x9661eb8a331219) (w 0x2264175c53118e5 0x96444e833d82e6 0xaf42118431091e 0x2a406f88a11ba2))) (q (q (w 0xb5c3ed82d310f2 0xcf212cc349051a 0x37c4508dd10b12 0xe1215ec4310846) (w 0xf5c23e890d0746 0x214424782bd113a 0x1f6c16988790152 0x964257828d05ae)) (q (w 0xaf606f88a11ba2 0x22742d985ed1aa5 0x13ac44c898302e6 0x185c25682bd0522) (w 0xa7444a8dd104b2 0x18d43de89770006 0xb4c43c80df1142 0x37c45088b5051a))))) (q (q (q (q (w 0x101c221864882e7 0x284665425989ba 0xb5c5158bb0851b 0x14345604291890a) (w 0xa443ed8e15102e 0x278c4bb87a5129a 0x1ecc3de87bb0e1e 0xa3444e862f0f7e)) (q (w 0x12bc1dc83d707b2 0x226c42884e709ca 0x22546e8862701ea 0x37c4508003053a) (w 0x398207ac1730ff2 0x13746e284070886 0x3744257828d01ea 0x5cc3fc80df1142))) (q (q (w 0xddc327429190a2 0xa4424784410fb6 0x22846e880f51b8a 0x34dc70a429181be) (w 0x2ac424288170fb6 0xf643de89770a8e 0x145c14884e90c5e 0x189c1f5885101ea)) (q (w 0x1fe4001829d112a 0x37c4508dd102e6 0x322433186c68007 0xc44c80f5973a) (w 0x37c4508dd110a2 0x5ce1c58aa48007 0xfcc1fd804f079d 0xa761f18d628523)))) (q (q (q (w 0x285a15ec0031125 0x13a427383b90a2e 0xdde70d86ee867b 0xe8e44c8cc50579) (w 0x129c49d85171512 0xe0a1bbc76d06ee 0x16bc2af872f01de 0x130c07885028707)) (q (w 0x294c64a84e481e3 0x18d468087bd028a 0x22d4145837287d3 0x1c3c23ecd0d08cf) (w 0x2c5a26ec6350f7e 0x223c26e43b18762 0x13761bb87f9113e 0x1db2229c4531341))) (q (q (w 0xddc3fc814f09ba 0xafc32b44dd9066 0x3982277c65b1866 0x26ca2afc5fd0ba6) (w 0xe0e2538d1d0706 0x369a2f8c46f1939 0x78c05d465b9206 0xeca05dc0dd01c2)) (q (w 0x5a201ec03d088a 0x14c42718b69095e 0xa44d840e18c4e 0x1122222cadd021e) (w 0xac1cc403b8076 0x51c0a6866e8733 0x160c56983808893 0x1b1c11081f68d8f)))))) (q (q (q (q (q (w 0x1c56256861c8d8f 0x88400a83af0939 0x11609c8044875f 0x177a118c2d30461) (w 0x316400d449d843e 0x4e40fb45df8bda 0xb44014127824e 0xb4441472f9002)) (q (w 0x3a223fac8810edb 0xb4474485b843e 0x373431a487191ba 0x4d42144875871e) (w 0x4ac3ba4429824a 0x13c0268ac28eeb 0x1ecc48e87bf0df2 0xc4c17781f69137))) (q (q (w 0xff244ec3190442 0x24a419188db00ae 0x1ab437c81571c32 0x189c13e43fd8f7e) (w 0x40c2508e3884fb 0x1e435e86c10cd2 0x198c27748af80e6 0x158c24f84bc921b)) (q (w 0x24b638e87210dae 0xfca4a2c55715ed 0x188c58349498726 0xc2629683089297) (w 0x24ca3bac1370ee9 0x199c69d493383c6 0xb7e25682de92d3 0x21124e1c6670cf5)))) (q (q (q (w 0x14dc26c4845895e 0x1fee24587fa89b3 0x7324e9c5c51b29 0x18dc65541cd8022) (w 0xeee1dd87608c6f 0x7d2374c38f0dd1 0x147c0c241f5886a 0x71e03f81c6830b)) (q (w 0x23521bec37d086d 0x1d864708437805a 0x5fc0be81530ac5 0x11d623a8e6293ab) (w 0x1cc5d08c1b02f1 0x1ccc21089d500f2 0x39024ecc50b0a0a 0x1e403986770ac6))) (q (q (w 0xea42c149e793aa 0x59c3cb4a078b56 0xce418f479782ca 0x15742d589749447) (w 0x253c46149758c52 0x18ac4d288cd0172 0x224c195863f0c26 0x289e01688c28173)) (q (w 0x199c4d280b90552 0x2e6449862b0656 0x19a07cc53101f1 0x3a824d2c6270a62) (w 0x34142aa8a2b8922 0xcba517c1e71686 0xb446b8b850262 0x28be3338a2f11c6))))) (q (q (q (q (w 0x296601683ed11ad 0x79c2aa8b430ff5 0xb0c50e8c1294cf 0x3a843fd80b513b6) (w 0x129c26280fd03ce 0x238c46b8d291012 0xfa446547fb94b2 0x14ac2a6846d0926)) (q (w 0xe2407e88090ff6 0x129c67684c51a52 0x79c52c88e311ae 0x124e2458a2a87d3) (w 0xb447181e701f1 0x28764e985fc8ff7 0xfa4245852f0a99 0x79c533866711fe))) (q (q (w 0x8e413243e98ff6 0x28bc2be8d75011e 0x13ec598864906ba 0x4ec629842d1af2) (w 0x1d3433d849305ce 0x23fc3338555136e 0x235c1f488e307da 0xfa643781e70ff6)) (q (w 0x199c0f983091d41 0x10b64718a5911fe 0x10b44e181cb1af1 0x296447f8667117a) (w 0xa64471802d11ae 0x238c52c88ff0cce 0x296446b88ff1386 0x22f214cc8e3005a)))) (q (q (q (w 0x14c42a5442d8cce 0x2e8a245c2990cce 0x139403f82d7028a 0x184422d88091196) (w 0x10b4750886b0a5e 0x34241f487e90916 0x1fe14c8d390cce 0x23fc1f48b7d0fd1)) (q (w 0x9fc16e407f80fe 0xfb4440427b84f6 0xb7642e80de8533 0x9da1f4c4d90aa5) (w 0x11443998a1108d2 0x2fba13bc49f0942 0x28420b442d8692 0x114649683ce882f))) (q (q (w 0x122e4b5890f165d 0x2712249cb6f0d9a 0x12a467845539d26 0x1ec63d88ed08c23) (w 0x36ea3fdc04b1135 0x3433786771bf6 0x21be254894e90d7 0x1bf244dc5211b79)) (q (w 0x1be41b78a230516 0x276c60287bf0e1e 0x1284289492d8c62 0x271625f84bb093e) (w 0x2e2a0d0c1670341 0x28ae31687bd12ee 0x28be0b284af1511 0x29d43b880751591))))))) (q (q (q (q (q (q (w 0xb4c4174a678a92 0x29a61ea840c905f 0x12fc71c843d1421 0x39245084a71871e) (w 0x299430482b3089a 0x243c3948e3917c6 0x1a94354851112d6 0x20c1c7817f1726)) (q (w 0x29ce5f5883c8567 0x20c3568ac502f9 0x79c5b087e49507 0x6c439688df1d3a) (w 0x43444b88211506 0xe3c2b080fd0226 0x11e436c4a878106 0x2f8c532849f089a))) (q (q (w 0x1aa44b587291c72 0xe3c0bf8b930d4a 0x2394455853b0106 0x284223cc1ad150e) (w 0x12fc104844d086a 0x124c5f18a651c72 0x2a0c169872d0e86 0x79c74e8127008e)) (q (w 0x98c44b84790fca 0x2a1c1c7856111ca 0x82415988208413 0x239454381b111be) (w 0x82613188970ac2 0x20ca131c5630f6d 0x2e9445042b398aa 0x2b5418f443581be)))) (q (q (q (w 0x161a23cc921123a 0x18e465444938882 0xf640538e148db3 0x2822541c4e50f6f) (w 0x282630b80cd006e 0x182c3068415166d 0x10d443c44158e76 0x11bc1de86ce886b)) (q (w 0x22bc3048ca0877b 0x1b3e0bf8e3900f2 0x5fc0be814d0ac5 0x2f34210873308d2) (w 0x21e623785468e77 0x2ecc23a85f10e75 0xa9c15585948e77 0x2fc07481da8557))) (q (q (w 0x35bc46d8af481d3 0x76e28f891502a2 0x165606f8ce51141 0xace2ca82b31131) (w 0xe8e06f83a31141 0x225415984dd112d 0xe3c1678be689bb 0x27647538e7b08b2)) (q (w 0x11d43c98a4908fe 0x1e94001889313ce 0x1eec3568a5312ee 0x137431887bf0f7a) (w 0xe8c44c888f113e 0x137606f88a10ff2 0x2c622cac22712e9 0x214161868d1cf6))))) (q (q (q (q (w 0xfcc1fc8aed0722 0x5c41dc83df00c6 0x12f2031c04708fe 0x144c33b8b8d004e) (w 0x148449681591a1e 0x12bc3cc80471066 0xe8c447889f0936 0x1ef452987b512d6)) (q (w 0x141406f88a10c62 0x225c1bb88951132 0x144a1efc4dd0566 0x20cc290892d02be) (w 0x18c1f9879901ca 0x1bbc1ef84ed0772 0x145c3138245113e 0x1ef452988170746))) (q (q (w 0x228431887bb0f4a 0x1414449847f01be 0x225c1bb88951132 0x10d43ed80a50566) (w 0x2d7432f406389ba 0x2c451b82d9170e 0x1f6c05280631266 0x224c23f899d16fa)) (q (w 0x145c313843510a2 0xacc44b84dd0746 0x37c4508899102e 0x39cc3ed40038006) (w 0x1efc387800303c6 0x228440b84dd0c62 0x11fc15e400381be 0x2264001850d133a)))) (q (q (q (w 0x225c26e8377112a 0xe06f88a10566 0x2282031c15315d1 0x271a06fc0df1ba2) (w 0x10ac1a242b382d2 0x14c4428890c857b 0xe00180df0c4e 0x213a06fc14f08f9)) (q (w 0x14b40794345885e 0x14b429988e681e7 0x82610488d086ef 0x6a1d1c1491925) (w 0x2caa141c2df0506 0x147c42a42df87c6 0x10be1f6843687bf 0x2f4221ac9af1231))) (q (q (w 0x2d1430144378a6e 0x4940fb447d87e6 0x14ce0b3829c89bb 0x4ee09d812903ed) (w 0x2a301c4451741 0x7da377c6270a6a 0x32ec6d687938342 0x10cc0a98e168f33)) (q (w 0x5fc250849f0056 0x34b455881790a92 0x1ab4286810d154e 0x25dc3da896b0f7e) (w 0x1522219c6310f7a 0x2f6c60747db889e 0x208408d881e8ff3 0x20ce42784ec902f)))))) (q (q (q (q (q (w 0x2382428ca5911c5 0x10ec1cc442f885e 0x245a1cccc0d0e36 0x1d340fb443b8696) (w 0x12442aa488f9a7a 0x2dac362872c8923 0xbd419748938102 0x207c0168820912b)) (q (w 0xd7e1af8312912f 0x32c244cc3491d6d 0xcf40a288550ebe 0x6c4001433d8106) (w 0xf7e0a883de8ebf 0x154e4e486090aa5 0xd7e07e835f1175 0x154e1c782070aa5))) (q (q (w 0x299a42ac14f038d 0x69c53a84a100f6 0x227e23f80050a1a 0x2286177812b062d) (w 0x67617182070339 0xc457c2e313e1 0x245e33a873c91cf 0x2b6248cc5191795)) (q (w 0x1fc2496c1570692 0x10324d7c47f058a 0x272620585a11432 0x16c434e83471005) (w 0x100e201832d0652 0x1284013804f0ee5 0x69c53f8a75139a 0x16c6016883c8943)))) (q (q (q (w 0x139a3b9c0111a61 0x59c0fb49d982ca 0x2e1469a832e94b3 0x100c533c6671386) (w 0x29761698a5c950f 0xcbc2988dab1675 0x1cbc20186671346 0x2a1e4028021150e)) (q (w 0x2a2601683751075 0x2a8e298883d172e 0xdd4552c02d11a5 0x266c1698846954f) (w 0xc44288eb0cc2 0x2a1c3eb8c250656 0xb8c63548478806 0x1f14470499b86a2))) (q (q (w 0x27843fa88971476 0x7a40c389c31546 0xb9c29885550b96 0xb8c6c78cb509de) (w 0x172e310866705ba 0x172a52cca5910a5 0x2a1c42384030042 0x49429983808b97)) (q (w 0x129c4d98ced1a3a 0x29640b28852908f 0x1d2602e874894b3 0x62162c47f0589) (w 0x36b40978cc719aa 0x30b43404a878656 0xb4c6c283491547 0x19846c588c908fe))))) (q (q (q (q (w 0x1f5c20185cb110e 0xb41ba88d48faf 0x2aae33082dc9553 0x24843108145126e) (w 0xa740564ab58e0a 0xc4c0f180370c36 0xd8c20e818d031e 0x8fc59540ad8656)) (q (w 0x361451b836506ba 0xd761f1829d0c2e 0x31442e98ce910fd 0x172c6c28349128e) (w 0x1e9438389bf0806 0x2b400187d70e16 0x2b62018373156a 0x41c08c8a0d0f61))) (q (q (w 0x81c2a9895701da 0x1c0a1b2c00505c6 0x62c0b381651266 0x343a3d8c1e300da) (w 0x1ec450a8a750a42 0x222c1a4834b0dc2 0x388c0c546e188fe 0xdbc3848ab51426)) (q (w 0x20c454380030dc2 0xb4c0f1887f1102 0x2b44f082cf0592 0x2b620185cb000a) (w 0x1b8643f838f1101 0x15242a384f11b4d 0x11fc1c7838d0be2 0x1ec633084ee871b)))) (q (q (q (w 0x255e01086210a2e 0x21c001822d1479 0x2ea40f1868d150e 0x142a389b9152e) (w 0x1c344bb87091442 0xa043c2d306e6 0x2a5c10381e3150e 0x1414043854704a2)) (q (w 0x230c1cb89570a86 0x1e944bb8bb7071a 0x1c24385870d1442 0x6b42e5800506e6) (w 0x100c3eb86e105a6 0x21c64b883a810f 0x2aaa043c7d7015a 0xe3c1b240ad8c42))) (q (q (w 0x27c4414881f06cb 0x172c16980ad05c6 0x13a21c6c7d7010e 0x126c1dc87711c26) (w 0x69c53f85490c1a 0xe3444088150a1a 0x1f5c201862108fe 0x2a5a1c6c5cb010e)) (q (w 0x145c0fb85450132 0x186c17784e7053a 0xc7c0a2818f0fbe 0x1c14386892112ee) (w 0x28ec001832b06e6 0xb4c3eb85610c42 0x2074286840310fe 0xe3446185cb010e))))))))) (q (q (q (q (q (q (q (q (w 0x21c1718aaa810f 0x21e01088470c42 0x484096835d0031 0x6661281830042) (w 0x6440e8553103d 0x198416e82e31476 0x3f43eb862105a6 0x2064600435d810e)) (q (w 0x309400c895d102a 0x11fc2e584030c56 0x100c1ae887f1102 0x7da00cc5cb010e) (w 0x4d41aec1250a66 0x660438019094e 0x4dc44188e71041 0x21e2b083750262))) (q (q (w 0x1fd431088af1555 0xe363eb84030032 0x1f7e462855311a1 0x24843ef89391511) (w 0xc1718df10dc6 0x3f41c68897025e 0x100c00c80870fea 0x2a22043c7d70ac2)) (q (w 0x172c01688c3058a 0xe3620187d70ac2 0x234416983650159 0x1fd41c688c511ca) (w 0x643eb84030b96 0x1fba00cc0870e46 0x20041c7889f1ae6 0x1fdc3ff85cb0fae)))) (q (q (q (w 0xc00c880b0806 0x21c1698364810f 0x1ffc40585cb1002 0x1f5c20180190fee) (w 0xcbc18589b2810f 0xdd440186210c7e 0x6420187d70ac2 0x2ccc6c28661010e)) (q (w 0x21e23c87048033 0x364a056c5410071 0xcbe246848717fe 0x1761ed805d0815) (w 0x27221b2c0151a7d 0x36f2032c05b00ca 0x2f2446f438d800a 0x329a201c885118e))) (q (q (w 0xf9423184650db2 0xfc30b84a71a9e 0x18840fb8bd9027e 0xb1441843e58b4a) (w 0x169c15b8ace8a83 0x18e400a85ed0cb2 0x132c6a78c79075a 0x4fc01f86170952)) (q (w 0xf940fd862117b2 0x237a1d6c5a503ee 0xc1c30e43e5954e 0x172e310863f098a) (w 0x20c1698abb107d 0x6444288c711be 0x19662e584a703f6 0x196436cc3751b05))))) (q (q (q (q (w 0x7ec00c85cb094e 0x19542d345cb8b52 0x188425385af12c2 0x7ec36c80188cb3) (w 0x16a41f285a90db3 0xeb42e5865903f6 0x192431c8c248b97 0x185c26183b50886)) (q (w 0xeb400785a90b96 0x1b640fd83e4876b 0x258432a85a087cb 0x18841f284a70b5e) (w 0xf961da8a41075a 0x290426283070ca5 0xc1e2ae86210c82 0x16be265830d0f91))) (q (q (w 0x186c2d783ab0bbd 0xf942ae8ca5060e 0xeb431083b50c82 0x2d2c52a85ae876b) (w 0xe2436c840287cb 0xf8c1f084a907ca 0x126c1da83b9075a 0x2f1a201c01903f6)) (q (w 0x221446388df0fba 0x100c26580fd0db2 0x6424d84a907ca 0xf8c1f083b903f6) (w 0x2f1a1f0c3ad076a 0x221446388df18e2 0xee40fd80190db2 0xe241d683b507c6)))) (q (q (q (w 0xf8426280fd0986 0x16a4183859e87cb 0x1a41f083e50aba 0xc1e31083ad076a) (w 0x7ec00c817114cd 0xc1e0018b33060e 0x2f6409f803f1a9d 0x1e00d8006807f)) (q (w 0x221a1d6cd8311bd 0x20fa1dac8eb0362 0x11c413143e1829e 0x2c7c5f18a65045a) (w 0x1ab436a872902f6 0xe3c00287430e7e 0x2a3a1f2c2d30106 0x1142201c0190106))) (q (q (w 0x11dc2388b15045a 0x16242018be314ca 0xb4c041838f000a 0x13341da81b111de) (w 0x100e00c81fb0b52 0x100a1f0c3e10031 0x234c46383e107ca 0x13341da85890362)) (q (w 0x6c600c81fb0b52 0x11fc5c78d731029 0x221443f88810dc2 0x2ccc26683b50362) (w 0xc0fd8019060e 0x7f446a41b18b52 0x289c0ab8083005a 0x6c41d687f5154a)))))) (q (q (q (q (q (w 0x2ccc00181fb0032 0x20ea0d8c5a9060e 0xb4c00c80831576 0x2ccc5138307005a) (w 0x14c427741fd860e 0x23141dac667075b 0xed21f0c0130c42 0x23821dac0130c42)) (q (w 0x7c00342098412 0xf960f38490800f 0xf945a18d05000d 0xed4104440383ce) (w 0x7f42d4801907c2 0x7f60d883071666 0x1c342e98c2b0ca1 0x182435586670ad6))) (q (q (w 0x25ac48784bd0d9e 0x6443f81b1000a 0x16a44438b330dc2 0xc0fd81fd1102) (w 0x53c41843b5860e 0x22ec1da86a502f2 0x7f4440817107c3 0xc0fd83070032)) (q (w 0x1f6442a883088a3 0x21fc0d8845103ce 0x2ccc18386e10032 0x7ec2d481fd110e) (w 0x3f41da44518006 0x21fc67987251d3a 0x2ccc18386e10032 0x7ec2d481fd110e)))) (q (q (q (w 0x100a1dac4510006 0x6c41da87d90cce 0xf8400181fb03fa 0xc1c00c888102e2) (w 0x1fd400181fb03fa 0xc0fd830703fa 0x7ee3c584e48363 0x7ea0d8c1b11541)) (q (w 0x53c0be41fb99ea 0x1a945de8dc083fb 0xd92183c0050e0e 0x222c1c643658036) (w 0x1ab43b886ab0e1a 0x14642838cfa871b 0xf861538e68876b 0xabe15382af0f51))) (q (q (w 0x251c27785db06ed 0x39a2201c66710c6 0x364450844518696 0x2904530863e88ef) (w 0xbd400c81710c42 0xd2c4f940198362 0x6633080188363 0x124669289071999)) (q (w 0x153c0f9852d000d 0x72c4c343e587ca 0x199445485198ada 0x42c1a886e48b53) (w 0xca400185a9103a 0x230c64d863f0ffe 0x16dc332861f0966 0x33ba259cd970b76))))) (q (q (q (q (w 0x14c458485310cca 0x199430f84b3118a 0xa259cd970b76 0x33c464243298652) (w 0x16be4c48e728b53 0xcba2e5c32d196d 0x1844678840f0956 0x2ffc534432f874a)) (q (w 0x8bc06c45df800e 0x1234295852681b3 0x123652785550a9e 0x3782310c0f10989) (w 0xaf231cc7d91536 0xaf600c861f0a5a 0x33b2154c2a90005 0x119432b452d94aa))) (q (q (w 0x194e31385371236 0x3f44c989290fed 0x1a96098898a8cb3 0x1ccc33b844915c1) (w 0x149a367c5210842 0x65c6be46d98a6e 0x205445d8d2d0a1a 0x2a2a0cbc7f71116)) (q (w 0x1bb430586090ace 0x44c3da896b0f7e 0xdcc155890a8acf 0x307c07442ab86de) (w 0x1cc234844902f2 0x1b3c00140e980f2 0x31741c480731872 0x14f41ce83f307f2)))) (q (q (q (w 0x294c48187bf0d5a 0x11221cec4b50f7a 0xfdc0bf817d0062 0x1a54389839d01d2) (w 0x108434d873306e6 0x1efc35d86ad0e1e 0x3a63de8a531206 0x17c407484f11989)) (q (w 0x3244bb888b10f6 0x18d43de8a530c72 0x6444688310772 0x31140e28002873b) (w 0xe2453b41c581fa 0xee442681c5162e 0x223431a87bd14a6 0xe7440a83e30032))) (q (q (w 0x220439d8830838b 0x1ab4445887b038a 0x18d43de89770f7e 0x220a0e2c019111a) (w 0x1ecc48e81c5159a 0xee400c888d0c6a 0xe760898d7c838b 0x6444681c512e5)) (q (w 0x3240748972838b 0x22042f88a530c72 0x1ab43de89770e76 0x220c43d888b0f7e) (w 0x1ecc48e83b9122a 0x1b7415540c98c6a 0x146c06488151ae2 0x22244f187bf0e1e))))))) (q (q (q (q (q (q (w 0x1ef44bb85f1038a 0x222c31a87b30772 0xa62064ccc510f6 0x32441840e98236) (w 0x2ea424287528193 0xa661988192838b 0x129c5e7897f0a4d 0x26d44d942ab98c2)) (q (w 0x18e65fb800287ef 0x217209ec13d0005 0x594668469b8cca 0x1b8e0c6819319aa) (w 0xa372c51d10f1 0x14d41f3412f825e 0xbbc00143e78856 0x1c4e1f688d885df))) (q (q (w 0xae210ac2150005 0xcac00142b985ea 0xc4618880028657 0xa18ac3150005) (w 0x4dc00143138626 0xc5e18b8002826f 0x50218cc3190005 0x4e4001414185ea)) (q (w 0x48e09180028273 0xa095c12b0005 0xc2c00141338266 0x4fe09f80028617) (w 0xa186c30d0005 0x8640014327864e 0xc1618280028433 0xa176c2ed0005)))) (q (q (q (w 0xd6c001435986b2 0x86e10d800286b7 0xa10fc21f0005 0xbd419942218442) (w 0xcc617a83308667 0xa111c2f50445 0xd8c001430f861e 0xd861b0800286c7)) (q (w 0xa392c94f0005 0x26dc001473f92be 0x1d4e17a87ae8e87 0xa3d7cb590005) (w 0x287c00147c9964e 0x1f765ad80028faf 0xa3efcb630005 0x2fd4001481997ae))) (q (q (w 0x21566018002908f 0xa42ecd9f0005 0x30fc00148639a8e 0x33617a80cc90f3) (w 0xa44fc9410005 0x311400148e7998e 0x242e17a8df8920f 0xa48dce9d0005)) (q (w 0x1074001494193ba 0x253e5b28002883b 0xa4abc9a70005 0xbd419f495f9d4a) (w 0x1c617a8070867f 0x20d23b1c7630005 0xbd46b5483585ea 0x262617a89ea92c3))))) (q (q (q (q (w 0x34ba34ec2f50d39 0x1a84001499385ea 0x7c617a81f08d43 0xa4a5c94b0005) (w 0x169400145cf8b9e 0xa5e17a82968b4b 0xa3cac7950005 0x11400149a79352)) (q (w 0x1b1e3638002808b 0xa24ec49d0005 0xbd401d43af875e 0x1dd63ba80028077) (w 0xa093c1270005 0x216c001489d913a 0x21be437800290b7 0x28224d4cc390005))) (q (q (w 0x353c00149b585ea 0x1e663cc8002936f 0xa1b5c36b0005 0xd7c00148a19142) (w 0xfe01f800286bf 0xa14cc2f50531 0x27946a640038d36 0x183454542f5872e)) (q (w 0x1a6e0158029097a 0x272646e801911ad 0x197a4eec55d140d 0x51455949e58c4a) (w 0x1cbc29882eb09d6 0x20243fb88071386 0x1994259861f1d2e 0x27ae1f5880d0032)))) (q (q (q (w 0x36122d8c5b11075 0x238c1698e071596 0xb4c63349f18032 0x27c401689c9140f) (w 0x16c456384b30fea 0xb447144b39386 0xeb425949f19392 0x4c1f586650c3e)) (q (w 0xcfc3eb43ad93d6 0x101c1db85770c96 0x3840078db90bbe 0x121c2118d090a62) (w 0x189c2c582eb08ca 0x2e7415f80130cc6 0x3d443840e19912 0xeb43318b6d0026))) (q (q (w 0xeb6176861c857f 0x319a212c4870849 0x319a243c2d3158e 0x20ec46882d302a2) (w 0xbb41ac83168967 0x10141ed86c686b3 0x162e3ca855d0b56 0x241c3638617098d)) (q (w 0x1e54202840f00be 0x8bc3c08b36880b 0x192e3138c4e8bbf 0x131407780671afd) (w 0x14c431384a71c36 0x19c4467427d84fa 0x32fc120865e8ce3 0x139468185ed0b66)))))) (q (q (q (q (q (w 0xf5c31484e30c2e 0x1b1e69e89ca89c7 0x16123c0c5ed13c9 0x132c30b8135052e) (w 0x20d432e42978986 0x152c3dc85db0ffa 0x198c4c382750612 0x74078801e8cbb)) (q (w 0x264c0a084eb09ca 0x7615684a71a3a 0x5a43d3834509d1 0x6a078c4010506) (w 0x6e1ec84eb16ce 0xab4253862701e1 0x7c295801c8507 0x5c2d280ef09d6))) (q (q (w 0x6a00ec283055a 0x84261838102ce 0x129c0b883a7024a 0x344c406401f855a) (w 0x1fb42d78d8681df 0x13846e48d131092 0xab400d814501de 0x7c00e86390c46)) (q (w 0x740948d3d03ee 0x7409480f1003e 0x131415684a7003e 0x1c6c46a401b894e) (w 0x7e0f488e6803b 0x3be4df896b1415 0x25604a81670315 0x9bc5a0834f1cd1)))) (q (q (q (w 0xd2432840f18dda 0x220c3338e0c84df 0x172c470801911c6 0xcac65b428391d2) (w 0x100a141c8e90506 0xa0e47482830c3e 0x11da0bbc17711d1 0x29fc52f83bd078a)) (q (w 0xba46a44345871e 0xc7406c8e530426 0x28843d286c11a96 0x1c2c33786751242) (w 0x5642f487050e12 0x1ea41b9807b00ea 0xb4c117867d1616 0x238c455821388fe))) (q (q (w 0xa0c46f88e90032 0x23821c0c1771106 0x231474b82dd1c1a 0x220c00c88e30702) (w 0x23a4330861f02ee 0x4bc1894381907a 0x22d41c043a786c6 0x514046818e8803)) (q (w 0x1dbc6aa831f0fca 0x220c11082e105de 0x1be443183190626 0x2361c086310f7e) (w 0xb8418e816d13b5 0x1be410d80930622 0xdac1c086310f7e 0x2e941c0408d811a))))) (q (q (q (q (w 0x2361a4808d1106 0x10020b6c2ef0625 0x10a46ce408d811a 0x4c146840707aa) (w 0xea1b5c3a5033e 0xd9442e84018bb6 0x185c1d2891106d6 0x521b5c19f0952)) (q (w 0x141c610401588b6 0x110422d83648807 0xe942dc89710816 0x4c14684a90c2e) (w 0x52214c36b033e 0x185c20580cd1452 0x33614b864e802b 0xa5e25483650882))) (q (q (w 0x1f9431782d516fd 0x181222dc3ed1106 0x22343f682d50582 0x122406685d308b6) (w 0xe9400a85b5052e 0xdac236828d094e 0x10a40cf84a90026 0x3361178cd6802b)) (q (w 0x56678801510b9 0x67e25584a906c9 0xbca146c64511d1 0x80c0ba41298252) (w 0x23fc0ab82e3045e 0x25c66789b50b56 0x223c57288e901fa 0x4a461b84c30996)))) (q (q (q (w 0x54406806d074a 0x4a409e84ca8253 0x1e443024129874a 0x27ec5008c648407) (w 0x5fc355870d06a2 0x4a4415806d0216 0x228214bc015101a 0x86c16b8ccf125a)) (q (w 0x20344468c650146 0x3332160c06d002a 0x25dc69280d3036e 0x1c2c38686a70d2e) (w 0x6de24282d30e12 0x6e40da86991999 0x1a5c06941b5890a 0x5fc24886a90376))) (q (q (w 0x12140db8a01036a 0x369443540d385a6 0x1b4c0aa8977036b 0x9e412886d10212) (w 0x22fc25a88a103fe 0x394169880d1202 0x5fc74281b4836f 0x1c343538977175a)) (q (w 0x6dc1a489fb0e12 0x27404888c101ca 0x12d416080d30fda 0x20ac0368901117e) (w 0xa5c00a880d0252 0x39661b88e881a7 0x30d40ba40d381a6 0x1fb416a8157045e)))))))) (q (q (q (q (q (q (w 0x7dc2c5809111fe 0x3f401a8141199e 0x5440683a50026 0x1844212812900da) (w 0x34c479801b11d2 0x130a01ac3a50996 0xd61d280350956 0x2eb46d280ff10d5)) (q (w 0x34e35187651252 0x1f5444f812b03ed 0xb4c0ab8c668253 0x16e447f888d0283) (w 0x109447484050b16 0xe9400986110036 0x2ab20bac015101a 0x132c26180fd0936))) (q (q (w 0x203461b88e9074a 0x193a0dac3b9002a 0x27bc06941b78af2 0xc441708157045e) (w 0x23cc48088bf036e 0x23fc44682d3173e 0x16ac2dc80471056 0x102c46080fd027a)) (q (w 0x6d43ca84cb007e 0xe9425a8c3711d2 0x5d401a8015101a 0xfc00a8334807f) (w 0x22fc0ab86ea81a7 0x219447f880d1202 0x3f409e830d1056 0x30dc4748015007e)))) (q (q (q (w 0x34c10d892a82eb 0x34e1d281751b8e 0x23cc19785b90669 0x54009803f01a6) (w 0x1b1c32e403f806a 0x10040cf83d508c6 0xfc6788d9d0c2e 0x109420785b9080e)) (q (w 0xe9401a88f30c22 0x5d650d81da81a7 0x24744f18b2109a5 0x6d628e85e7078e) (w 0xfc20dbc015156d 0x1ab41dc87710fe6 0xd40db88db0a4a 0x54406803f021e))) (q (q (w 0x81413c403581a6 0x43c01a888d00ee 0x191400a880d007e 0x348201ac0e501a6) (w 0x372c0fa817509ee 0x147c45c8ce31852 0x12d40d6884902a2 0x23fc0698901117e)) (q (w 0x1a8c61b88e900e2 0x54406803f0eca 0x28040aa814a80ef 0xd440bc817f13f6) (w 0xfac03b882b0216 0x203401a803f117e 0x1c1461b88e9002a 0x3f43c140778d46))))) (q (q (q (q (w 0x2bd424d847b098e 0x147c48a8d6f09aa 0xd448089191092 0x23a403888ff01a6) (w 0xfc03b891d186e 0x23a411b8015101a 0xd600a880d186e 0x59c43c83310321)) (q (w 0x14c431583f71b72 0x1de5be87d880e3 0x1fda038c07103d2 0x20c407e807106ce) (w 0x3a444140719366 0x13c33b407180e2 0x18141678d0c81a7 0xe247538da7087a))) (q (q (w 0x51468080fd0992 0x13c42768a530f4a 0x32428b87bd0f76 0x331423f862d12e6) (w 0x12d443d888b0c4e 0x1c4442887f094e 0x220c69487f7035a 0x51432540e587da)) (q (w 0x148428d8d5c81d3 0x25dc6b88831198a 0x18d43df87bd0e1e 0x221443f887b1116) (w 0x1c6072881500e2 0xf6442785350c41 0x3964bf884d0556 0xfb444184a700e2)))) (q (q (q (w 0x37616180dc80e3 0x17040a5c6530a59 0x6433083e7068e 0x1c44468623094e) (w 0x55425380e482ab 0x556212854a81cb 0x8ca0bac1611359 0x22340dbc661109a)) (q (w 0x187c3d841b980e2 0x1c44f6888c8377 0x22541858d8483b7 0x22442128555030e) (w 0x22345c286671386 0x19ea0edc1db00e2 0x30a41da838d0cb2 0x1d0c3fb881502ae))) (q (q (w 0x39444184b50552 0x76c44280191112 0x76e038888d0cc2 0x4c448588350f0d) (w 0x22546c287b90cf6 0x643308c2503b6 0x270a0edc071111a 0x2bc4292888501fa)) (q (w 0x6e428b883102a2 0x223400c88890782 0x220c0ed887f00e2 0x4c419f41b981ca) (w 0x187c00c89c31af2 0x150444241f58cc2 0x223433082a903ea 0x220c0ed887f00e2)))))) (q (q (q (q (w 0x6e43fb407181ca 0x27841b9407180e2 0x6e61a5895281cb 0x213454186ef0db1) (w 0x1c0c615893283b7 0x247c0ed816702ca 0x151c43f84850fb2 0x20543df870f198a)) (q (w 0x18c43de89771562 0x1c4440811b1106 0x11c19a889c83b7 0x15404480fd06c6) (w 0x51460a8d0111b6 0x18c43df86ad0c56 0x7d63fb80711102 0xcd40ad878f12ad))) (q (q (w 0x816315887b1116 0x112402a82210089 0xea4058809d1062 0x1c4440887b0046) (w 0x81610287028047 0xac419849b0979 0x304c29380890a6e 0x11c1ec8563138e)) (q (w 0x1c4440887b109a 0x8ce346887f0c4e 0x7d411980230409 0x2ea4399891f0d1a) (w 0x1f6443f850508e6 0x33144c185430a8e 0x220c0ed87f714b6 0x25dc55888150236)))) (q (q (q (w 0x1ef438786ad12d6 0x222c31887bf0f6a 0x8e038888110f6 0x14dc29a85db0a4d) (w 0x22340dd87f5128e 0x8e038884d0046 0x1c442680f50fe9 0x8c0fac88503b7)) (q (w 0x8165be888c8047 0x1d2463c42338032 0x16ac2ae8b2d084a 0x31e2128c3d70c52) (w 0x126213cc629002e 0x36bc22f80370926 0xde1d480390816 0x1c0c02e8a190e91))) (q (q (w 0x16ac2ae8279006e 0x9441eb882d0c52 0x12b43c584ec806f 0x16ac314855d0a2e) (w 0xde011803707ae 0xe6446897310fd 0x174c32789890fad 0x11fc3dd87a50bfa)) (w 0x17942f784ef0c5a 0x15740118517109a 0x223401b887f0c52 0x2518032)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1121531562246217780),(2,67),(3,14631420108),(4,8560329696078257004680),(5,1108007568822427798),(6,207993875794555023565875363844),(9,163),(10,125908377215129),(12,2040039),(13,123709488275657),(14,107602810615819359593463844),(15,8301863579623105798196),(16,1335320),(17,125905356439592),(22,712789),(26,1117018615965098104),(27,8523427204579470934056),(28,9150485872850898747432),(29,584376917884737610024945516597),(30,116561655931021),(31,9150616501986083668020),(32,70126147164364328548991125),(33,7637744768020833730696),(34,59243416400315122732539956),(42,1261054628464893974),(44,128450951049373550557331463),(46,74357498236005667703390343),(48,13825794191),(49,1261048029516038151),(50,70126220915305778919956615),(51,1108007568553951367),(56,14295564328),(59,92368641400872),(63,126458937974886),(67,176477455302678),(70,8449572657244570042420),(74,7933005263191407755399),(86,8560302679977648242821),(92,9187491968584946090036),(93,4219246330294658315468693994274948),(99,16040190086),(100,60150258176825453976027161),(101,1933373),(102,463918593596530719),(105,15089756444153048276996),(108,162734633459748),(110,7674498634683864121393),(111,11806461201007570575385),(112,8486515702034280816792),(114,21476212880),(116,999917329072046103),(118,29319144656560684773179400),(119,15384998935372755279892),(120,4828255632155139738693139321089541149382819846),(121,17181712603),(122,15101255842),(123,423365854844108822),(124,15101255840),(125,3579091728799551922196),(129,14942245541958624911366),(141,8120885333),(142,25388475337673277540712452),(143,13209264929291949719559),(145,84122639949876),(147,86321663098932),(148,8449577176790337634356),(149,117107988783156),(151,86321931657268),(153,84122639835188),(155,117108257234996),(156,86321663090740),(157,117108525670534),(158,117108525670452),(159,117107988668468),(160,56630687637529),(161,1042377552306031876766913732630),(165,9445764409915155849426),(170,1153045214564925641),(173,991279),(181,14362542231),(182,846777894948724788),(183,14362534021),(185,12544222866021097775177),(186,47832312832029),(187,963863239258472534),(194,436899747228540953),(203,58492928527098742616017172559378890792),(206,3726683693039764185108),(207,117112150016204),(208,7933005276386017091719),(210,31133418915280304214450201),(211,3726679198787932069917),(212,1387137825643929620),(215,51509653805871586026748073859119890436),(216,32439150198804),(218,1860043277463117903),(219,136904097202216),(220,169328750534676),(221,16711925922),(222,15975150599754777567237),(225,1004356048117006377),(226,17614238560735380003850618335137939460),(227,328800157871292433),(230,923325895078477957),(231,224857241894961),(232,1612349146650976263),(237,15100870696),(247,15089819494550180372486),(248,74960817127884703157878837),(249,140752589545632),(250,11275075624),(251,9798992004),(252,524947030216791854562606645380),(253,74357498236003469619675304),(254,153933708468232),(256,11363433064927097757716),(257,7464174349355454563771075063578668),(258,136350716461073),(260,68916667879307815548166169),(261,1387164214124494893),(263,10773132750418941878276),(264,10773348923201055662084),(265,3800466168484626505759),(266,95119098552372),(268,92919806599220),(269,125905424130100),(271,125905692565556),(272,125905155432500),(273,774711505958502453),(274,1026915284316102788),(277,202326044966953),(280,328795760898547732),(281,127004867624977),(283,1116958684124225559),(288,105014636109975),(289,126455716831366),(291,725163654659670032),(292,125359426805908),(294,900773258164101192),(296,591805464999376624471170097192),(300,633892705661608541904292094088),(301,68010268464384321278771216),(305,2069018730951779147328130038013958),(310,2951807851951399550984),(311,17181802557),(314,1933537),(315,32704756601788351189812915342715224059542629457924),(317,12550807720),(318,123709488275618),(320,1013429776952729733),(321,1013427574171172950),(322,136895036563481),(323,102266259734690),(324,56630687506439),(326,1117010363385913439),(327,762659319474357767117593583620),(328,812187196989031197201966637124),(329,66525352632327),(332,74959599642775838193156149),(334,1040449725516660871),(335,7647077554179324191286885519400968),(336,1026924079872188564),(342,118211795853513),(343,53331213279271),(345,8080642287066521157766),(346,1076465326986903709),(348,102266595065909),(350,140754200305883),(351,1013420427278712952),(354,53332153016351),(355,21475221521),(357,423386195809214484),(366,1153058410314539060),(367,571996610391591629346705784967),(371,17181737169),(373,126458938450126),(374,12550823988),(375,12013690932),(376,1108009767241474195),(378,102770058316503180099354629),(382,1603411766250340388),(385,1607818055877165076),(386,103916265431092),(387,125732196278453124106231830),(388,1843419),(389,103916265185332),(391,103914923008052),(392,846777896962129972),(393,846777896961998900),(394,828760198978109492),(395,846774597487591476),(396,846777896022474804),(397,9150287705672744869909),(402,136351858229289),(403,101716168220724),(404,136901614182452),(405,136901614051380),(408,136351858360373),(409,136351858229301),(414,609131486839280785675740586009),(415,9445840977704145616949),(417,3579082725447514112020),(418,59157542094168419807198453864199692292),(419,16712007895),(426,59489890207579233004888689873069998096),(428,842263300809064500),(429,12685107252),(430,69823399142078709566185604),(431,30575854602816429607288848845398933525),(432,12684992564),(433,12684861492),(435,66522534060052),(442,1026937826451980375),(443,1013432526067826774),(446,7221384601927126756510013545693188),(447,1035886744006369328),(448,117658012811350),(449,1121518367436087458),(450,950348591616016516),(451,1878047778421514269),(460,7221340040619258124874819477733385),(461,1387164214124453908),(462,6896712543703496560642099014705177),(465,421967749342159459622477478531062644793348),(467,828760198508388404),(470,1108009767241474100),(471,8449626719135353315380),(472,1031442526463230085),(473,954875284611965060),(474,436899197472710678),(475,1026937276964839556),(477,436896997912944662),(478,3800466178930859647044),(481,169330495365149),(485,12027664488512367419398),(486,12027736546106405347334),(487,12027736550504854511622),(494,1044962122311327951),(495,29319661219451688064376857),(496,262474118076943804446558969862),(498,1153045210403676305),(499,1108011966868938952),(500,9445746397715669573792),(502,14295179351),(506,202317522141225),(510,1697904893911859225),(511,544994935452770372),(513,2150175606465101724096830399414301),(521,33551602663459632861003820),(522,3800421132488621236246),(523,7416311779893550694533),(526,828752501926993972),(528,15053020595190753755202),(530,123709689569481),(534,12683984918),(535,125358687854692),(537,36573917189982056488345625),(538,544982288182976537),(539,1117015317564457080),(541,1387155418434150425),(546,1261074419674193925),(548,14647012049144898576388),(552,2150187976193165593699170983927814),(553,2150158271677700482952799449350159),(558,1008928926104912016),(560,60479649685545),(563,21475827757),(564,14647043593583743614985),(570,1585320400853246025),(572,227054990180374),(574,61151141045592451034639982396751511600),(579,117654656720921),(581,15385039467770273890324),(582,77379554458553868558270504),(590,8449626711987856973876),(592,1126319677372007947206692183419507050083975184),(600,495449291633590320),(601,7896161283299176947737),(608,7379161553578062700611),(615,1020094631340550533447124434950),(620,140751918473423),(622,959350843269759108),(625,1040453574143369417),(626,122060220711062),(631,140753998954658),(636,1531276106215890964),(637,140749166624925),(639,1153058409241362638),(640,140752589496480),(649,262470492295739760873408970758),(652,1153046864033194133),(657,20804984885),(658,3468379737509561810964),(659,981897982156013608),(662,1031444175865422030),(665,1040449725516685447),(668,1153046863966626006),(671,1008859098793811993),(680,8264848494286016135264),(681,3726625148993387438100),(685,15089896044747857125382),(687,202318260584528),(689,15089819494548301324294),(691,13909299949570896601113),(692,1117009812086513737),(694,140752791019680),(696,136904298799264),(698,1153056759973658798),(701,55616380669044203415732247),(714,1040457422434017319),(715,1531274456545263635),(717,8194856082979735404881305390972934),(720,1071984270166769830),(724,140751784263881),(728,14363033630),(742,1657368647431487533),(743,7859159753297231028276),(744,15436906723),(748,1639370194458083372),(751,3800470670433308672008),(753,130307430383788),(757,1648378493358686254),(760,1585320400450560031),(761,126456656355462),(764,67103426737414140121596054),(765,175929175973948),(768,3800484190580187242537),(769,119996218318405065291014167),(775,1878068121400131634),(778,122060220711091),(784,67103463621898386686623878),(795,9187591063173938610361),(796,118211795460148),(805,999917329072046230),(813,54500497992883589103547413458810585116),(820,1751936540138848260),(821,3726548580652896616489),(822,1769950938648330244),(823,1787965337157812228),(824,84633957858870501090467860),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,15385071001765033975876),(829,140754200207508),(830,26391030841352),(831,3578997151558109806600),(832,59378997100592),(833,176474166648857),(834,6912548872),(837,3318025),(839,3318029),(840,3468379716069084962823),(841,3318031),(842,3350799),(843,3481873),(845,841892317138354110433968857093),(846,127003794268213),(847,15385071001762416369684),(848,125358621040692),(850,959379434061930649),(851,3449113),(853,3514649),(854,3547417),(855,3318043),(856,10201260055),(857,3547421),(858,3383583),(859,136905708339425),(860,3514655),(861,3547423),(863,2400521),(865,3350821),(866,15975119085003753037832),(868,33551491928950896100589612),(871,3122248623636678218380139993803310265511493636),(872,1771072098453726347272),(874,3547433),(875,14499618272979467206722),(877,1783483730447679532),(878,14942340130748496445506),(879,1819512527466643500),(880,7822320299544079278120),(881,532369833679242459978021347368),(882,1585320400987480137),(883,454896551270359060),(884,15385039471619370197028),(886,3547445),(887,14698602646),(889,53174799168551011043756972159742959622),(892,3547447),(893,3219773),(894,32038784983802034472189980),(896,3350845),(897,756685010740740136),(903,3547457),(904,107604728577300715888910341),(905,66527634841684),(906,1108009767845683378),(907,3252551),(908,3318085),(909,1603338098971279396),(911,8264866510883817201760),(913,16711852180),(914,117112082473012),(915,180876911181872),(916,3481929),(917,2941257),(919,117661972496408),(920,671058886882697224),(921,14610298737421724516418),(922,1153046864033554592),(923,3318109),(924,3318111),(925,7140101458947501073167453675315225),(926,222122824515637),(927,15100911668),(928,3514709),(929,17181155380),(930,1612349146651205670),(933,15503990991),(934,14295474323),(937,12013756469),(938,3800466176181677580310),(939,123709488251078),(940,202317387923473),(942,1843321),(943,8412152194057900466201),(944,125358688600164),(945,140749166624820),(950,117659019157544),(953,10201784453),(954,959348643239198744),(956,3579091739247999762454),(957,1261048030455603207),(960,127008492871870),(961,3579060207449779937300),(962,1585320401457348625),(967,792313664997628419433094881326),(968,32946918338680239438708780),(969,64987179224154252015452292),(971,8265109703064537825376),(972,7933005276386017091636),(975,262472305979671135590367641628),(978,3481969),(980,60479649685552),(982,1860053722890649650),(983,959382182505422900),(987,532374972757682964120619630737),(992,54500497985454437562986660933270650886),(993,8120664112),(994,391842307860848669),(995,13134568224770857803817),(996,140749368041524),(997,959377232421355654),(998,51177427936563469212387987540404125700),(1003,103915527094324),(1005,1585320401524457551),(1006,1022420481855488052),(1007,1022418281489924148),(1018,117661972627496),(1020,58492928527080002236423596970835386388),(1021,207263780380679),(1022,1117012568181407864),(1032,202318260477969),(1033,2039869),(1035,963886878959804444),(1036,9150553451591300481076),(1037,170430141186079),(1046,1071983720276877513),(1047,53332488560681),(1049,4990022473770143847950149580243094),(1050,860291444220592181),(1051,702609372504858647),(1058,1108003719121936531),(1059,74960337548573631176671284),(1061,3800421130838011592726),(1063,8043748802220925706402),(1064,126458199482470),(1065,8523395679379461947524),(1066,131404324462644),(1067,12618969118932506058783),(1068,9076766473640080891927),(1069,1031448572636536884),(1072,1585320401322975249),(1076,12101528027100852330564),(1078,15906668685),(1079,120410818682932),(1080,136353804877944),(1081,123710025072775),(1082,4464598510128979419209),(1084,118211795427380),(1086,222122824515613),(1095,117111478526086),(1097,240182433026567651508648845329),(1098,101716101103669),(1099,117661972529180),(1100,16711000125),(1101,7140200494150643948634787727794205),(1102,8449455563653923258420),(1104,959370085729984564),(1106,140752790921426),(1108,140752790921364),(1110,66524480446484),(1111,55528894308381),(1112,1548409),(1113,1040455223880204445),(1114,991292),(1117,6198808653876867432469),(1118,17181581517),(1120,1116972980930379896),(1133,153933305790469),(1144,1008926177124515936),(1150,15053034108739421585474),(1153,1477231810236194886),(1154,12618036868861838114889),(1155,7859209280796557885492),(1156,6510313489),(1157,103915594154037),(1158,135255031529634),(1159,3416421),(1161,83573018247301),(1163,96717976576180674074034180),(1164,1540284404982276118),(1165,1026908686507999284),(1166,3383639),(1167,1031437028099858577),(1168,3383607),(1169,20892398829588),(1170,29138736037908),(1171,3800421137436624887830),(1175,423365854844108825),(1176,8043501078399339872396),(1177,846763051877277829),(1178,1540282755446104086),(1179,20804182038),(1180,170430141210655),(1181,122060220809366),(1182,1040449725718405270),(1183,1603340847749865477),(1184,9445732866022643499060),(1185,1387154318519672857),(1186,9076870067981147463751),(1187,2040044),(1188,12101519019901194911749),(1189,1121523864993734708),(1190,1612349146651205702),(1191,117110337675316),(1192,886463599641378489965073776712),(1194,1117016417612955768),(1195,101165607051316),(1196,262472003637517751443241058334),(1197,3579060207451055112223),(1198,833250051756556328),(1199,8560320698774203703348),(1200,684603224292237336),(1201,64987179143083960426365063),(1202,66526292385817),(1203,169881459138601),(1204,1121522216397873300),(1205,3416405),(1206,3579091739247865643028),(1207,8596867351469420511256),(1209,66526963793993),(1210,1040457422434017446),(1211,3514721),(1212,26391030841380),(1213,436900845800882217),(1214,1040449724912705683),(1216,999917328266346631),(1217,193520556744781),(1218,1013428127148458119),(1219,1843388),(1221,117111747322004),(1222,27716370470),(1223,169328347742228),(1224,1540205),(1225,5756068781163868618805),(1226,13134568225872584286281),(1227,9150274193224595308596),(1228,2547760),(1229,5704687645),(1230,66526963794000),(1231,226505905651792),(1232,262470492037476332793191841836),(1233,140754200223928),(1234,123709488251015),(1235,959370087072161844),(1236,968391031027638324),(1237,7933005284632488460420),(1238,3557007382),(1239,684600475513331736),(1240,66524010545172),(1241,14430150804),(1243,950360687451996212),(1244,6510329873),(1245,53332622835753),(1246,1044947826982305928),(1247,3416373),(1248,391846156487073817),(1249,136904298897556),(1250,841831266642862133021270769670),(1251,120410953269398),(1252,116556286443604),(1254,3579082728199984545812),(1255,16712007864),(1256,13504412838869617721397),(1257,4021840609816753848364),(1258,15090697706923750531080),(1259,8120606749),(1260,9076798001593969746067),(1261,991280),(1262,1040457421494190213),(1263,13134581735571753304113),(1264,11275468849),(1265,3383655),(1266,130857387671742),(1267,15090697706924220629017),(1268,122060488810643),(1270,16711983305),(1272,1035945576267448422),(1273,32988906012692),(1274,3557007380),(1275,3557007385),(1276,7416311777694326096017),(1277,21475328041),(1278,9187433413538822389784),(1279,3726512548007385571366),(1280,21475328017),(1281,7416419867934143488133),(1282,1441321209106374676),(1283,6912548886),(1287,13540387581146570522690),(1288,32039670540121858879045636),(1289,3449161),(1291,3579091732649990471688),(1294,911157118063788429125494358060),(1296,3449129),(1297,170428396429334),(1298,169328817643556),(1300,1044961022799618249),(1301,544988886930628637),(1302,2302000),(1303,123709487784083),(1304,1044961022799618212),(1305,13758931132),(1306,20804182054),(1308,13134545706772720951337),(1311,30830486416546749686530052),(1313,53332622835772),(1314,53332622934076),(1315,486445391383273513),(1316,193520556802121),(1317,423386198426689567),(1318,2621481),(1320,1585328099045417054),(1321,3514697),(1322,1031444175731146949),(1323,24181209932205710035435528),(1324,8523395679379461972100),(1326,3407913),(1327,12544240884268099321929),(1329,871579912770928300139842642012),(1333,176473696837640),(1334,1531305793096949828),(1335,3578997151558109700116),(1336,56494400865979539472231711412655800324),(1337,1396233538000797721),(1338,3579082725450735714312),(1340,3579051196404717559828),(1341,495455339148984400),(1342,486442092244631600),(1343,3726679202636424093766),(1344,12101519022650443767878),(1346,1333121018595975206),(1349,11363577184513824161817),(1350,46732801204249),(1352,9150256162880952434741),(1353,3579082725447514095624),(1354,515045322516465967765447049350),(1356,900766659550552089),(1358,1044961022799356068),(1359,170426852696089),(1360,2040040),(1361,140742857556016),(1362,123159530176599),(1364,1026930677478359127),(1367,202323562160225),(1368,1585320401457291293),(1374,270242367599198228),(1375,26389956968468),(1379,14361501719),(1383,95668787273862),(1384,74357719601440902301991080),(1385,8560320698775009263749),(1387,436895895179730969),(1389,2693494877130267500566),(1391,3579091736498750930966),(1393,900767759061950487),(1395,12987985061900918005828),(1397,53332488560700),(1398,4543769842966944693432111093366920),(1399,53332488618032),(1400,3800466180030908145686),(1401,106391670934711007672139816),(1402,262474421489161483201370275844),(1407,130307430326444),(1408,28412966764657727714304022),(1409,2892025),(1413,3221536790),(1414,2693440830086247030804),(1416,71636898515908811044323474),(1417,1044961022799282285),(1418,1771072099553237975048),(1419,118211795779732),(1420,123324010841229073163264048),(1425,31133049917337438513209366),(1426,1031441426817859781),(1429,69823804902881143901438114),(1430,1040455223679312073),(1436,14647097636781151133702),(1439,29319919473868719998050324),(1443,1108007568553976006),(1444,1108007568822427783),(1446,123700897030169),(1447,1612476689999912967),(1449,7220787912409933663549492291813412),(1450,936859236700323909),(1451,3579091739247999860758),(1455,12101951365465422241817),(1460,123709488152726),(1464,13208332683068834390057),(1465,999912380665405587),(1466,1396239036230049817),(1467,2150158270771006118231380328521732),(1469,463918595274252313),(1470,991249),(1472,21475270685),(1473,136347495112727),(1474,136904298897592),(1476,102762421323924269040902169),(1478,1477234008990973960),(1480,117112082505881),(1482,3579051193653321211912),(1484,1603340297994674249),(1486,15973753047),(1488,1787965337627713540),(1490,991273),(1491,609136020754357694537387278470),(1492,15053020599039849799746),(1493,1657385142790660173),(1495,1612349146651205673),(1496,202322756632624),(1497,1585320401255964703),(1498,123153423269975),(1499,24696938544),(1500,8120606758),(1501,3579091732646768836616),(1503,14942159953224739758086),(1504,20804460563),(1505,20803952659),(1506,1531277205727518788),(1510,1261054626988498963),(1511,118211594543305),(1513,15238406777399262388249),(1514,414377897042845716),(1518,12986944727638283509791),(1520,202317522083857),(1521,99135643833552435346219033),(1522,1477255999693332548),(1524,24696938576),(1525,170427658002457),(1526,1950110317778518038),(1527,4026941462),(1528,20804984882),(1529,130856783634622),(1532,17181745357),(1533,12987408601149419987016),(1534,1040453574143418569),(1538,8120557590),(1539,1612464595372122159),(1540,923348437818286213),(1542,544994935452770340),(1544,13209454080476299665487),(1545,66522131365896),(1546,66522131382280),(1549,17614157431096058850378155918396276740),(1551,10551960975468025602070),(1553,2302073),(1554,2039992),(1555,108209191496116882018344967),(1556,463924093772226582),(1557,2621629),(1565,122060220710935),(1566,1603372184301772868),(1568,195720251220036),(1569,262463237744544753136515039236),(1572,13134536697924198670341),(1574,3547196),(1576,1387164214594281513),(1578,227055661408287),(1579,235851754471504),(1581,423355409080950803),(1584,14698602694),(1585,28412966733119335914717204),(1586,9150490359409638965264),(1587,56628070391830),(1588,9076798001593969737874),(1590,12913148744694349021214),(1591,9187514494832574906515),(1595,70126110207819738898301060),(1597,1121531562514907305),(1601,1067478469435760772),(1604,15101255870),(1605,170431214927919),(1606,131407076245695),(1609,421967749342159459622477478531062644752388),(1610,1477290084553793604),(1612,1860040527677202491),(1614,1585320400517718047),(1615,125359426805970),(1616,881501563282706316697627066372),(1622,1585320401457192977),(1625,75264118800228996913627304),(1628,60754721230774898969837608),(1631,8781690632659889864870),(1632,12101519022649973981192),(1633,1603411766250586180),(1634,66526963810377),(1636,202317388062737),(1638,193520556802065),(1641,1612345298024783945),(1645,15369470125),(1646,33249260505570787199418406),(1647,40133852315665),(1648,6198813158030546354216),(1649,1585320400987488287),(1651,1108003720128938134),(1654,14430150852),(1657,1477220814515544081),(1659,10134429749),(1660,1603340847884836900),(1663,1540278906820018201),(1664,66522131382292),(1665,1044962122311262409),(1667,83021248274452),(1669,13134536697925339783204),(1670,4464589483685049475094),(1671,123314344747336099095494722),(1672,8120582166),(1673,8120606742),(1674,1108012517295800498),(1676,169328817643540),(1677,8744783615018199654548),(1678,14295908485),(1679,544982286102372374),(1681,75324666880020),(1684,118211795460249),(1685,2621487),(1692,136904298913976),(1694,117111478526085),(1697,29058572317),(1698,56631627259945),(1701,170431214952489),(1704,1013428127551529120),(1705,8781695141208057897161),(1707,135255903969502),(1708,9445764409914954465364),(1709,175928101806101),(1710,96717976684280812919078941),(1711,170428396429350),(1712,1387155418031472669),(1714,1819630178432040989),(1716,1657385142521823249),(1719,1540282755445891091),(1724,16711950524),(1726,6896712543703496560642099014475796),(1728,1108003719927685270),(1730,2039996),(1731,170427859329049),(1732,16711925950),(1734,1603336999258398788),(1736,1603336998251765833),(1741,8560329695528098078856),(1744,8215138491070938470153360337158150),(1746,193520556679197),(1747,262471399174598936929398964252),(1748,117111142981785),(1749,127008694321327),(1751,8043721778971679006760),(1752,202315508604967),(1754,911157118063833467322133741634),(1755,122060220457095),(1758,871606505633623526136498110493),(1759,1044949476249731207),(1760,6491064351629503745803994167164934),(1761,1843309),(1764,1013431975439212689),(1765,193520556818509),(1767,9150292209824074612856),(1769,252559716987521837668862312452),(1775,178283314408939000453610389508),(1777,16712057054),(1778,1657385142522028080),(1782,12101501009351378804804),(1784,11363649242107862130708),(1785,8191322730618124664967),(1791,9076870068535266394247),(1794,828750302635253896),(1799,12101528030949210136644),(1805,14430150789),(1806,10773132750418941878293),(1807,1603336999258267693),(1810,1842030525804879918),(1811,8560226109437932413073),(1813,274848683283127074027672223748),(1820,12544240880419607224340),(1822,3456759802610970293228242346074146392454111236),(1823,421967749342159459622588177011004198297621),(1829,107607384908447333017559113),(1830,12101424440460393652249),(1833,202317387923497),(1834,13208359705767049830470),(1836,21475328045),(1838,1657385141380980781),(1842,262470492037476332793393225777),(1844,262474118076930293647676858374),(1846,1540401503373287455),(1849,2621457),(1853,202316515500080),(1857,202317387915335),(1859,1387137825308483604),(1863,1914090321282146352),(1864,170431214927913),(1867,1153058410315161801),(1871,9150287688079015387221),(1872,1035947774888738918),(1873,9150490368207477612664),(1875,1477232909882040388),(1878,8781695141206782714022),(1886,463926290983329833),(1896,1819512527668027438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145c4f282b715a1 0x9442ae859f0046 0x11c42fe42518c52 0x94612881f484f3) (w 0x1274143833713a5 0x213424a8431087e 0x5cc2ec42978ac2 0xeb4339849b0f1a)) (q (w 0x161410f8287066e 0x1ed44b585611116 0x379416782c90ba6 0x76c442847f0bfa) (w 0x18d43dd87a50bca 0x17bc038888110fe 0x18a400c888d006e 0x7e210fc84d0aba))) (q (q (w 0x294c10f838917ca 0x3794161847f0f7a 0x2f843ec81db110a 0x21fc31a87bb0f4a) (w 0x644468071006e 0xf407141f98bca 0x7e411080990b0a 0xb2414b85d30586)) (q (w 0x11fc2fe8de5059e 0x2f843ec81db110a 0x18d43dd87a50bca 0x17bc2f6807110fe) (w 0x157400c888d006e 0x18541af8d06807b 0x21343fb833509ca 0x26644680711102)))) (q (q (q (w 0x26401e81e315e5 0x1f640ed888508fe 0x17942cc85ef17c2 0x1ef44bb80230a2e) (w 0x94431a87bb0f4a 0x1c4440803710fe 0x226a01ec019111a 0x20c444288151766)) (q (w 0x21ec44581e903c6 0x296204cc0711102 0x14341a488151266 0x145c4268549116a) (w 0x223431a87bd12ee 0x8c03888810032 0x7e601b887f08fe 0xeb40d183051265))) (q (q (w 0x7c25685030c3a 0x28bc52c854d0502 0x213404c81f9110a 0x18a42ae80230a2e) (w 0x1ef44bb87bf0e1e 0x7e00c888d0c6a 0x32427282410b4d 0x1fdc0ed888513ca)) (q (w 0x18a42ae80230a2e 0xdc43f8019111a 0x68c00f80768347 0x7e00c888d007a) (w 0x213452c812d0dc5 0x25dc38785170132 0x1bb41e188150f7a 0x1c444086350f7e))))) (q (q (q (q (w 0x5e201ec019111a 0x1fdc08980c91876 0x1f640ed8885007a 0x145c00f83310466) (w 0x18d43df86ad0046 0x1c4440803710fe 0xdca00fc019111a 0x148445a84751cca)) (q (w 0x25dc3df870f0a36 0x205201bc6350f7a 0x1c74148403d92ae 0x113c72e8e7a80ef) (w 0x8c28b81b68133 0x3966d780e48193 0x213c2ed803b075d 0x3941d4861707a2))) (q (q (w 0x213431787bf0e1e 0xee25680c9111a 0x1b4050817d0fed 0xec2728407028a) (w 0x1efc38786ad01ca 0x8c28b83a90c5e 0xee064888d095a 0x305446d82cd1bbd)) (q (w 0x308c5e689db1a1a 0x20c40a281670fee 0xe1402383d909ca 0x12bc064888d0076) (w 0x220443d884d1116 0xfac011851700e2 0x2a3468f803c8077 0x59441887f7066a)))) (q (q (q (w 0x18ac0a280711102 0x8841b18846807b 0x5e440a80fd0226 0x1efc356862b1a3e) (w 0x1c444087f70c62 0x24ec01e8703028a 0x8c28b803b00ce 0xb8468840e58c4e)) (q (w 0x149c28181c9062e 0x145c1108045016e 0x4b468983a90046 0x1c0c0508145179e) (w 0x189c033893b007a 0xec07280230a2e 0xd241708316808b 0x1c3c37c836f063e))) (q (q (w 0x88409986310f7e 0x3940228815135a 0x189c033803d0e06 0x145c01d893b028a) (w 0x324446403b8046 0x1484418403b8076 0xec0dd8038807b 0xe642680230a2e)) (q (w 0x5640af858d0f81 0xd5c19c831f063a 0x1c041b78467006e 0x14346878db512b2) (w 0x1e9401c85050a16 0x1eec38786f914a6 0x11fc31687bf0f7a 0x213444581bb111a)))))) (q (q (q (q (q (w 0x8c28b856110f6 0x21fc00f8889099a 0xf403888810076 0x1c43fa81f50046) (w 0x199c4cd82dc803f 0x28d402989368047 0xe659c89c4806f 0x220201dca6d062d)) (q (w 0x223201ec071005a 0x14ac12d8b7d0cc2 0x59438181cd0a4e 0x7942468d5107d6) (w 0x28bc381404599c2 0x1160f28045082e 0x11602281671309 0x29642718c090a4d))) (q (q (w 0x150c66685170fb2 0x2861eb8c61109a 0x4b450183311235 0x684198812e816f) (w 0x7c05b8703012a 0x32e463b409592fa 0x32600f8071108a 0x3241dc8a511299)) (q (w 0x278c4448887016e 0x18d43de89770f66 0x189c4468045110a 0x39604a801f0b7e) (w 0x102c1ec8ce10531 0x33241c487d9014e 0x1e9400f888707fe 0x11444286350f76)))) (q (q (q (w 0x12bc4ec41a3911a 0x2dc06483d90e06 0x22240d180e50a2e 0x25400f85bf0c4e) (w 0x254097891a812b 0x33243ec4095803e 0x31340a287ab13f2 0xb8c4f98bef01fa)) (q (w 0x361419585d30692 0x221404a8c25128e 0xd243404095808a 0x12144a38d850ba6) (w 0x1f6410287d913c2 0x114442809503c6 0x27844ed888c808b 0x14c42a58dc90cca))) (q (q (w 0x2541848424812b 0x1bbc5a48168812b 0x12246d7848f16e6 0x11431389db13c2) (w 0x378c22f8c8c816f 0x2232064c0191b12 0x223205bc0c9016e 0x1c3c5be8a011026)) (q (w 0x151c6d787710fb2 0x11b405b85170a6a 0xd8a05bc095110a 0x268c0228d85112a) (w 0x3f418b40c98cc2 0x25442fa8cf881cb 0x158c423872103fe 0x26746be839d01fa))))) (q (q (q (q (w 0x243c4b5887b1116 0x1ef44bb89830f6a 0x1ecc4f18559184e 0x220431a87bf0d5a) (w 0x7c443888d00e2 0x326437e41a38fee 0x20cc1b7849b08ce 0x158c680859b028a)) (q (w 0x68c2828d0f0dba 0x222c2ac8c07184e 0x7c443887b109a 0x1ab438783eb099a) (w 0x1ecc4f187bf0dda 0x18d43de89771306 0x1fdc0388881111a 0x68e225842b0846))) (q (q (w 0x2ecc4d0833706d1 0x1f6406282c91062 0x39cc235846706e6 0x68c44487810bda) (w 0x189c0d6887b1116 0x260c3df870f016e 0x223431a87bd12ee 0x221403888810192)) (q (w 0xf442258045012a 0x18d43df870f1856 0xd8a0d1c0c9111a 0x20c20dbc349086a) (w 0x14140e285470d9e 0x1c4460987f90096 0x222c089856700aa 0xfac00f888710f6)))) (q (q (q (w 0x243c4b587bf0d5a 0x1ef44bb89830f6a 0x72603888810c6a 0x151c2fe84590dad) (w 0x141404481c50d12 0x304c3fc804b127e 0x25ac3df86ad1a02 0x1eec3d287b5121e)) (q (w 0x18d43de89771306 0x9fc13d8a948113 0x3c04e84270356 0xa6c11285e30022) (w 0x22407e884703a6 0x193c3ec85d310da 0x222c0d181b71022 0x1e941f5888710f6))) (q (q (w 0x1c444086350f76 0x324446801f0392 0x1fdc04a8885016e 0x30f44234011808a) (w 0x174c04480fd096e 0x145c40885430c9e 0x1e940e481b70022 0x1ef43dd890f12ee)) (q (w 0x32444686350f6a 0x21ec4458095110a 0x1c4440801f110e 0x4602287f707d6) (w 0x1e7a022c6d700ed 0xd8c327407788fe 0x3a9c65680848113 0x2ce433687330d12))))))) (q (q (q (q (q (q (w 0x2b9c5384095820e 0x44c04a40b792d6 0x17544b58bc5016e 0x322415a8650816f) (w 0x2da064c663173a 0x2de23f83f3009e 0x2dc0d1c11905e9 0x2240648885171a)) (q (w 0x21ec426888b0ba6 0x25ac3df86ed0dc2 0x1ef44bb8a530f6a 0x21fc03888810c6a) (w 0x2de00f88870022 0x142c1f9804f0129 0x13e23f8bc5171a 0x13c44285311165))) (q (q (w 0x21ec426888b0ace 0x21d43de897714a6 0x38e401789951112 0x15cc4b5856b0c12) (w 0x1ed448786e1016e 0x21fc03888810c6a 0xbe00f88870022 0x15342368c9503f5)) (q (w 0x79c48d409583ca 0x2543fb8cf30fb2 0x294c31585c30a62 0x265444486270f7a) (w 0x15ac3048e3901fa 0x243c37080b712d6 0x1c444086350f6a 0x7c443801110fe)))) (q (q (q (w 0x78c4234095805e 0x33243ec83631236 0x3f40178095110a 0x15cc30481ff1c72) (w 0x243c3d280b70ad6 0x18d43da87bb12d6 0x1c437088810c56 0x7c443801110fe)) (q (w 0x25635b8884805f 0x223400c85c11541 0x4600f8011005e 0xbe3038cc30c9d) (w 0xa405bc3cf1981 0x1b0c38e8ca10002 0x342c24f84210dae 0x113466040018c12))) (q (q (w 0x443b640c987f6 0x2202008c0711102 0x4440a80710046 0x38401e88830c46) (w 0x6401e888300e2 0x36141a48a448047 0x143442681bb0a2e 0x205444280711102)) (q (w 0x252a011c0230022 0x1c444088bb022e 0xf44418011102a 0x6dc53c8094836f) (w 0x8c43f86e10b82 0x1c4440801f110e 0x220c3118011102a 0x19e2011c019007a))))) (q (q (q (q (w 0x389c1c483b91caa 0x220444485bf081e 0x1ed400f888700e2 0x18d43d989e308da) (w 0x2840538023111a 0x25dc43f87d9032e 0x121423986ad12d6 0x1efc3da87bd08fe)) (q (w 0x22042868635133a 0x220c008881500e2 0x46011888d007a 0x14c4331830902a9) (w 0x221442680f4803f 0x4601e88830022 0x3a82011c7530e29 0x23da01ec7fd0032))) (q (q (w 0x2e12038c8cd1732 0x28642480958652 0x3d639780951019 0x5564158095112d) (w 0x23fc1be85171b55 0x24743538bd311b6 0x55c38287091242 0xc1c487836f1202)) (q (w 0x55c04a890111f2 0x21c1b74197854a 0x1f5c0cb89c90782 0x3d40ab802d0026) (w 0xd8c1a488b102aa 0x174c4a34087930e 0x3d600c88e3132a 0x38e403c851104ed)))) (q (q (q (w 0x294c3a0817f1712 0x1ddc3be86ad13c6 0x4341c785590efe 0x25447188d101ea) (w 0x25647280050032 0x200c04a88b511d1 0xd2404388e11042 0x5da043c98706c6)) (q (w 0x261c0438349116a 0x28605085b0812b 0x215c4e481370491 0xdbc3828921123a) (w 0x21c4c383490142 0x261c4588095005a 0x1fc40ab8524810f 0x25628b83c11496))) (q (q (w 0x1fc413815718c5 0x152c28b809512c2 0xcb445482e701fa 0x1fe00c8667170a) (w 0x261c45483491521 0xcfa03fc07f0cc6 0x270c2b689870396 0x643338b850c6e)) (q (w 0x21c1f5807f11d2 0x200c546883c80ff 0x6ea04ac17711a2 0x20ec52580a18a2e) (w 0x4c04a83c1005a 0x1fc438801913e2 0x370c1ff407f810e 0x19d476888b4812b)))))) (q (q (q (q (q (w 0xe4c47280051786 0x1be408f8c8b012a 0x278c17185590f7e 0x208204ac6330f66) (w 0x132c6d480fd0352 0x3d61c4838f11a2 0x4362e980cb05fd 0x1c6c08682fb1169)) (q (w 0x25440180f507fe 0x1efc37687b5121e 0x10bc04382e30c66 0x15c660409580fe) (w 0xbf4327404d809a 0x39a202bc34905f6 0xdc6e9410d806e 0x141b682a7023f))) (q (q (w 0xb8c073831e82ab 0x39c106815481cf 0x91451a8057144a 0x1ed448786f90e1e) (w 0x1efc376880301ea 0xa8202bc2e30c66 0x9ba073c1e50262 0x18242b585d30cc6)) (q (w 0xd2407388d11c72 0x15c0d482ff1042 0x243c4b5880301ea 0x18cc3df86ed0f6a) (w 0x1fc217808705c6 0x1be41718a73012a 0x21c03f86330f7e 0xfb440d85b080af)))) (q (q (q (w 0x18cc3df86f900ae 0x15e04382e300fe 0xdd447480191965 0x645bd89f080ff) (w 0x1fc438872f0412 0x1fe02b801107d6 0x18042e0832b139d 0x2aa44e488710b12)) (q (w 0x1fc141802d06ea 0x1fe02b801107d6 0x1fc02b8ba50021 0x214442b85b080af) (w 0x3cc3a58d5880ff 0x1fc331802d07da 0x1efc3d986f9123a 0x1fe02b83ed0c6a))) (q (q (w 0x21e2ba890b0c99 0x2560b38981119d 0x34a073c3490fb9 0x34e1fd83f3004e) (w 0x19a2079c363112d 0x1af418f814902a6 0x3a7c4e440f5851e 0x3d20aac5890032)) (q (w 0x18c43df86f90dda 0x5de1eb875681eb 0x1aa207ac2e301e9 0x2c340bf858d1d1e) (w 0x65e169808314de 0x6447184870021 0x6de31583811006 0x200c563842d1b09))))) (q (q (q (q (w 0x716171862b0702 0x19840e283290c7d 0x1d620dbc1b70c3e 0x9ac00841c58906) (w 0x110c22084068393 0x76e30c8312839b 0x23ac0fac21b0021 0x7ee30d831283f3)) (q (w 0x81609182ef0629 0x826461850d1039 0x13a20b6c12302d9 0x12044e6420d9356) (w 0x59c460421b871e 0x7ec274421f82ca 0x17e0b3818f00be 0x26ac0fdc1cd0c9d))) (q (q (w 0x121446787ed014e 0x1c344bb854508fe 0x8428b843706e6 0xb4c007801702e2) (w 0xe04313805f12ba 0x23fc1098848814f 0x29c52c8213812a 0x3c0b88021000a)) (q (w 0xe04313805f12ba 0x1b2c305898c814f 0xb44040824b0bbe 0xc5c11787ed03fe) (w 0x186c1dc88ff03d2 0x2da442980951be6 0x5c40108531134a 0x17c4ae8167001e)))) (q (q (q (w 0x214c10940818c4e 0x84e0b3800f000a 0x8940e983590355 0x10dc2ed85e1088e) (w 0x1434415864f0426 0x237404088f3014e 0x17c193895d1366 0x5c0b880210dde)) (q (w 0xe043138167001e 0x5e63d8010801f 0x295a010c0930021 0x5946374081845e) (w 0x3af447540938032 0x6ae1338010814f 0xc5a109c97d03ed 0x188442741398272))) (q (q (w 0x8861ec84a7055a 0x304c0a481531bbd 0x46c3f141539a02 0x225a112c7e50fda) (w 0x126c4194233970a 0x14d429b80068483 0x26845d48c9c8497 0x2872128c34f1c4a)) (q (w 0x2b9c22c82c9071e 0x22b44ac834b1cf6 0x46c23f8547140a 0x1e9452986ed0e1e) (w 0x1ab439d81130f76 0x18b43de89770f7e 0x99e213893084b7 0xdda135c02d0e25)))))))) (q (q (q (q (q (q (q (w 0x199415e426f8a62 0x9ee42889f084ef 0x138a13fc62707cd 0x34e411942818a6e) (w 0xa0e00c84fe8467 0x104a147c01314b1 0xdec13142918b8e 0x79e0f383e484c7)) (q (w 0x309a14bc1110d35 0xb4444942998ab2 0xaa619680108543 0xb6c00842ab8c86) (w 0x85610a8010856b 0x4215ec5b70021 0x16b400842c18b76 0xb462dc8010859b))) (q (q (w 0x4216ac5b30021 0x97c00842d985b2 0x296052801084bf 0x42054c0a90021) (w 0x27c00840ab8156 0x26e04d8010813f 0x42047c08f0021 0x8640084097812e)) (q (w 0x8e611c80108433 0x4211dc23b0021 0x85c008423d847a 0x87610e8010842f) (w 0x42051c0a30021 0x94c008425784ae 0x97612e801084a7 0x4212ac2550021)))) (q (q (q (w 0xca400842db864e 0x986130801085bb 0x42134c2690021 0x914567401184ca) (w 0x88e122822284cb 0x16fa179c2450b81 0x91444a42f5848a 0x3960ff80e4848b)) (q (w 0x15fc2c1829b0445 0x51e0a384688447 0x102a14dc2a90c81 0xadc13242fd8156) (w 0x5ec014830085ff 0x165c33a417b821e 0x28b44ea43058206 0x3b616980ec860f))) (q (q (w 0x112c1dc89c70ff9 0x2ce4509873307e6 0x3b472980750f46 0x2d432785d308fe) (w 0x78c49981d5043e 0x240400282a10fda 0xe1c415896b178a 0x3b607e88dd0a16)) (q (w 0x23cc327847f0455 0x21dc2fc88ce83ab 0xc02115c42b0846 0x4436d81ff1672) (w 0xb3c1a58227046a 0xdbc6458a350586 0x1c3c37c86ed06e6 0x26646a5430185c6))))) (q (q (q (q (w 0x11cc5ee430d85a6 0x151c60f8452862b 0x1ad40f08bb3157e 0x5e435687710d46) (w 0x14602880be864f 0x1ffa05fc5e704f1 0xfb4400427995c6 0xcb61a78e588653)) (q (w 0x18ac197ccf703e1 0x8641a483188663 0xaa219ac8b505b6 0x6431f863b05e6) (w 0xcfe3308e968673 0xcaa1afc9ed11e5 0x644768c251a8a 0xd7e479835f11d6))) (q (q (w 0x213c478853709c9 0x7da1b2c6ef10ce 0x12bc051c0a3012e 0x1a121b4c4e9137a) (w 0x9143a1436b8106 0x309455086610582 0xd242bb80a686db 0x251c154832b0996)) (q (w 0x23b46128aa11b0a 0x20fa053c1310032 0xdd616988df0f8a 0x16820a5c4a70295) (w 0x7b21bbc3db047a 0x6360c7818d014a 0x4cc0c0861b0419 0x8360b683190622)))) (q (q (q (w 0xb342ae821d15a5 0xf6402d8ce686f7 0xe1e68e899280b7 0xcd20d4c1a91045) (w 0x15440d443358266 0x86418c41a981fa 0x185c111438d8266 0xe761548c248447)) (q (w 0x90e0e482430355 0x208a1e3c32b1849 0x13341e380a706ea 0x23ca053caa5073a) (w 0x263a053c0a7176a 0x1352018c0330062 0x7da019c4d708aa 0x8404f825d040a))) (q (q (w 0xe9411184c284bb 0x39468542238b6a 0x189c27740e59c72 0x2e9a1bac5310026) (w 0xf3e3138531134a 0x158a1e8c9070989 0x1cf21eac421046a 0x11d45d983e58dba)) (q (w 0xad415143e78be2 0x1602059c2170166 0x7da10bc5dd042e 0x210a151c021013e) (w 0x232c46b88090e76 0x13e412d43f1916e 0x231439d88d084b7 0x1d5446143f79156)))))) (q (q (q (q (q (w 0xfda0a8c02d02a2 0x96a0a8c15111ca 0x234466289830226 0x237a12dc8ab118a) (w 0x73c21043ff814e 0x274c1a588ac839f 0x2fc04c8559096e 0x1e3c6088ae70bce)) (q (w 0x11fc662899d09e2 0x1ecc4f1870f000a 0x11d43dd87a514a6 0xb8c64587bd12ee) (w 0x26631787bf0df2 0x1404c83e71085 0x1ef44bb87bf0e1e 0xd2c12840998c5e))) (q (q (w 0x322c4c18bb307cf 0x2644658839116a 0x1efc37c82e3000a 0x1e9455787bd12ee) (w 0x13a04cc62f0f76 0x1634481404f896e 0x23f428d85fd1b4e 0x33144ce83511c4a)) (q (w 0x1451a88b50be2 0x1e943de897714a6 0x1be41718c8b0f76 0x100623f862f0f7e) (w 0x26446188d71076 0x18bc3dd87a5155e 0x41c25b80d28133 0x144c0148b8c81a7)))) (q (q (q (w 0xa2c2e644058cee 0x14142028d0e881f 0x127c03b83fa880b 0x26c425f84bd0052) (w 0x1bb400281190062 0x294c3da896b0f7e 0x245a1fdc62f0f7a 0x28d411a893702b2)) (q (w 0xfec37c870f000a 0x18bc3df86ed1ac2 0x23b4463883f05c6 0x26604c88ef11a6) (w 0x98413481f50b79 0x144c28684b884d3 0x357c0ac860d06ae 0x9a41138323063a))) (q (q (w 0x1bfc0fb80470042 0xd2436e838d02da 0x2ecc2f884670586 0x18ac1b988b508ea) (w 0x1be438782db000a 0x25dc3da896b0f7e 0x1eec3d28aaf0f7a 0x11642af43238c6a)) (q (w 0x33144ce84f112b2 0x1ef44bb800508ea 0x46c31a87bb0f4a 0x1e9455783fb88fe) (w 0xc8e19186350f76 0x357c3058c111341 0x22d41348227063a 0x2ecc0ad82c3059e))))) (q (q (q (q (w 0x1431583731306 0x278c3df86f90e1e 0x2abc3de89770f66 0x104e31a87bb0f4a) (w 0x2df420980a50fc1 0xc8c41c88cb05b6 0x268428786fc8647 0x29413482271abe)) (q (w 0xb2416b84f10fc6 0x33142a482c3059e 0x18ac1b988b50be2 0x1be438782db000a) (w 0x2abc3de89770f7e 0x11fc31a87bb0f4a 0x264191883b1186 0x3940fc83108647))) (q (q (w 0xc74170860b0c1a 0xd241618269044e 0x1c3c31588b506e6 0x243c4b587bf0df2) (w 0xb6c46386330f6a 0x234c5be87e7014a 0x245a072c0990646 0x32520fcc0051786)) (q (w 0x5140ac84e50a26 0x1bf46af8a23046a 0x22d42f883f1059e 0x1ab437c870f06e6) (w 0x145c0ad8a530f7e 0x15242868cc509e2 0x18d43de897708fe 0x1e94557809907f6)))) (q (q (q (w 0x26607286350f76 0x200c471815107f5 0x25dc3df86ad0132 0x1eec3d28aaf0f7a) (w 0x26608d80e50c6a 0x20e406fc00501bd 0x1eec3d28aaf02a3 0x1ffc31a87bf0e1e)) (q (w 0x256204cc0e50132 0x174c1dc80bf1206 0xd240a2864f09ca 0x133445a84671a1a) (w 0x1e943de8a53000a 0x331427885170f76 0x18d43df870f01be 0x30146e0865a84d3))) (q (q (w 0x55c5a783c1036a 0x1c3c002826911a2 0x278c48e87bf0d5a 0x18d43de8a530f66) (w 0x235c4b98cc509e2 0x2abc04c88c31002 0x39431a87bb0f4a 0x9a606f883e8133)) (q (w 0xfc6402832391de 0x104e31987bf0e1e 0xe8a04cc0e50132 0x37c41d40e5940a) (w 0x24345fc826e8747 0xfa417544178cc6 0x105a175c5310cc6 0x4c48643e98026))))))) (q (q (q (q (q (q (w 0x109e31384178a62 0x2320f3c66303cd 0xb64143408d85b6 0x10ae06f87d28853) (w 0x262216cb7d0fc5 0x1fc46840998eba 0x10d60a887fe80ff 0x110647d80df1085)) (q (w 0x26c2223c0df1079 0xc45c68029004e 0x280c7028792804f 0x14dc0fd80068063) (w 0x1bbc4d581fb89ca 0x604090812d0396 0x60467b818e8303 0x7ea0c0c0130062))) (q (q (w 0x346437789ab0692 0x3f40c18121025a 0x18ac19781218026 0x1efc05581810dda) (w 0xf9a096c0990c62 0x2df45d9836f0fd6 0x25dc4c187bf0e1e 0x91a0c1c6310f7a)) (q (w 0x322c38781831ce6 0x18c43df86f905c6 0x6b409681e3000a 0x56c0c18842825b) (w 0x4b4090833103c6 0x1404c80ab0302 0x4b631887bf0dda 0x2ecc4c183e706dd)))) (q (q (q (w 0x209c6458829101e 0x1c3c17180050786 0x25dc3df86ed0df2 0x4b609686310f7a) (w 0xcc40d481210341 0x4b41e188230e3e 0x1bb417180990156 0x3272096c6310f7e)) (q (w 0x260c1f2818188e6 0x2ecc00287bf0e1e 0x18d40c1c7bd12ee 0x7ee16b8d688343) (w 0x11246ef82c70db5 0xa5c0a6cbcd029a 0x44c502843b000a 0x202c0d087f0858f))) (q (q (w 0x28140ad86da8343 0x18c43df870f0dda 0xcbc2e28cc8865f 0x10ec68081531742) (w 0x140d08113088a 0x1e943df86ed0d5a 0xcbe1f586310f76 0x262198c22704c1)) (q (w 0x180c680432f865e 0x18c43df86ad000a 0xf9e5ba880487cb 0x18c43df86f9065e) (w 0x4b604c801f025a 0x18ac0c8812103e1 0x4840f1842c8243 0x2ac29189d7103e))))) (q (q (q (q (w 0x18bc3df86ed0df2 0x1b6c08083e48243 0x22d41a7834b1926 0x2004171815b088a) (w 0x1efc37c86ad0242 0x229c46c80990c5e 0x20f2090c12d11ae 0x46c31888e50306)) (q (w 0x64608d88df025b 0x79c11241f18242 0x18ac1e18b7d102e 0x7c431787bf0dda) (w 0x177405941e78242 0x1be449c883a8167 0x484468862f0f7e 0x23641d1412183ce))) (q (q (w 0x200431787bf0e1e 0x6ac15887d683cf 0xb440fa81c9041a 0x7da0f8c2db0156) (w 0xd8c4ab838d00be 0x1a02fc2db025e 0x92c5f942258a6a 0x2cc14382b70576)) (q (w 0xb440fa8011123e 0x17dc60642b18152 0x1c5c0ff855912a2 0x3574399820d104a) (w 0x22d45d981810692 0x1408d83eb06e6 0x1ecc4f187bf0e1e 0x1ef44bb89830026)))) (q (q (q (w 0x162197c7990c5a 0x22c1dc8145046a 0x454203818f0cea 0x3041c480fd020a) (w 0x1a4c2368bc509f2 0x267422789590d16 0x91c2868ab11aca 0x1408d83eb065e)) (q (w 0x25ac3df870f0f76 0x17c05581710f6a 0x260c0ad801303e2 0x1e6431687bd12ee) (w 0x7fc198405985b6 0x23dc67c87450586 0x22e2e285c7176e 0x7c4045881100b1))) (q (q (w 0x2ac16d80130f32 0x1ecc4f187bb0f4a 0x16631687b5121e 0x26ac2478b550e35) (w 0x8340b6836503fe 0x7b419a83490f2e 0x1ed44878627116a 0x1e6405580130c5a)) (q (w 0x17c02c88eb05b6 0x4c16d879903e2 0x6046ae40598c4e 0x209c42189831766) (w 0x17c02c88ed11f6 0x1431381210132 0x1ef44bb87bf0e1e 0x326436f40598c5a)))))) (q (q (q (q (q (w 0x54c508810306de 0x1c6c60683970bae 0x1ed4487870f000a 0x1ab414c815b0ab2) (w 0x18b43d989e30f7e 0x304c01481528117 0x277c2c740c1800a 0x19dc1e58559072e)) (q (w 0xac40ac815f100e 0x1fbc38b83371446 0x357421087331342 0xa2c16489830692) (w 0x2ecc0c087cf0586 0xfac06f8373116a 0x1be438780050236 0x278c3da890f0f7e))) (q (q (w 0x25dc40880130f66 0x18b43dd87a50f7a 0x4c21482b0848f 0x902059c3630166) (w 0x271c25e80070a6e 0x54c1ec81450056 0x3f40938c131a02 0x7d448f80b306b2)) (q (w 0xfac3e987f11082 0x1ed44b580050c4e 0x1e9440880130c5a 0x203a059c62d0f76) (w 0x2cc00287f10866 0xdbc70f8e1c8167 0x22c06081030d82 0x1fc44c18c110532)))) (q (q (q (w 0x1efc356870f000a 0x1ecc4f187b5121e 0x156431687bd12ee 0x2641f582470166) (w 0x1eec3d2881100b2 0x22d2045c1210c5a 0xd9c2948ab106ae 0x1c5c37d85630eb6)) (q (w 0x254411a871d0e42 0x171c2e4880b0b22 0x106c1398271083e 0x1ecc4f180050236) (w 0x22c31687bd12ee 0x164090809907d6 0x2ce13488048117 0x1efc387808b07e1))) (q (q (w 0x2022045c0590c5a 0x1c3c02c808b0882 0x1e6202cc62d0f7e 0x3632045c2db03e2) (w 0x4bc2bd4103872a 0x35740e788211446 0x23941b988b51766 0x1be4387811b1156)) (q (w 0x18b43de89770f7e 0x278c16d8c11107a 0x23842ac81030f66 0x1f943da890f011a) (w 0x1e943de89771022 0x46c46f862d0f76 0x1c3c22341f18156 0x46c472862d0f7e))))) (q (q (q (q (w 0x48404c81f11006 0x16602c811b11c6 0xea0f8c01f0131 0x161c2c083890c32) (w 0x37c407403b8ba6 0x1663ae80588483 0x48402f83a31001 0x1efc387862711b2)) (q (w 0x2c4a02fc0590c5e 0x179c60885fd0aae 0xb3c057424788e6 0x1acc3e181bd0382) (w 0x1ef44bb8da50f7e 0x940df40af8c6a 0x1efc3598c1302a6 0xb8464941bd8c6a))) (q (q (w 0x3f407f8109062e 0xd241a9834d037a 0x56c6b2868f015e 0x18d43df86f90e1e) (w 0x3574283854309fa 0x1e946d28811048e 0x1eec38789e312ee 0x18d43df87b30f7a)) (q (w 0xb440fa808b1002 0x229c46c885f07d6 0x258c06a84068117 0x31dc00e82550712) (w 0x7dc4d581ff02ce 0xcd41a4816d041a 0xb6c3cc81ed116a 0x18bc3da890f0156)))) (q (q (q (w 0x234c02f881f0116 0x48442f80990c4e 0xe6200ec05911ae 0xa645df8c130182) (w 0x1c6400e88011022 0x278c3d28c071aca 0x1eec38786ad121e 0x18bc3df87b50f66)) (q (w 0x2641f5808b11aa 0x189c45388d90242 0x234c02f881f11ae 0x20ea00ec1f100b2) (w 0x1be448e88d31cda 0x234431687bf0f66 0x1d7400e805900bf 0x6ac0348242803b))) (q (q (w 0x1a608d88de80b3 0xe3c7538bc512b1 0x22e41c8841198a 0x294c4b589830306) (w 0x243c03887bd12ee 0x2da04cc6310f6a 0x1a1c6d8808508e2 0x19dc3348dd30e42)) (q (w 0x2df4026893702b2 0x23ac0d1883f146a 0x262057c8c7009b 0x2bc1668099899a) (w 0x1be416684cd0b12 0x1ed44b587bf0dda 0x1eec3d287bd14a6 0x20e2057c0050c62))))))))) (q (q (q (q (q (q (q (q (w 0x1e94557818307f6 0x31a05bc6310f76 0x1842cf85a307c6 0xdc233845080c3) (w 0x28d41b988b5054e 0x18c43df86f90e1e 0x17fc12b8b128183 0x2bb40d482c90312)) (q (w 0x2942f283e301e2 0x167c2d1814502b2 0x89c49b80370fce 0x20fc0308a3516fa) (w 0x1bb437c82e30b12 0x15742b0871f11de 0x208c312855d07ba 0x201402686ed0786))) (q (q (w 0x294c3d280b7118e 0x1eec37c86ed12d6 0x18c43df87b50f7a 0x1400e8589015e) (w 0x1ab42224037899a 0x262026c6310f7e 0x20fc02680f50ac2 0x1c43df870f01be)) (q (w 0x158431887b5121e 0x1401b804d01ea 0x2012026c12d006f 0xdc026809987fe) (w 0x239412d88de809b 0x25ac4bb804d12ca 0xdc31887b50f7a 0xfa2026c427006f)))) (q (q (q (w 0xdc08d801d0c4a 0x46c02688c500ae 0x5346804037806e 0xea4109404d9826) (w 0x8f41eb82d505fa 0x8744ee40af92ea 0xa1c25682f103ee 0xb545148217000e)) (q (w 0x25d411d823d0aba 0xa044de8006816f 0xf5c16a80ab18c2 0x31c0d08804818f) (w 0x6ac1138bb881ab 0xb544d881ff1a46 0x18ac19980d50226 0x64400e8037018e))) (q (q (w 0x12bc032838481ab 0xf5c0bb8b69015a 0x10942aa4065965a 0x205c331830903ca) (w 0x18bc3df86ed1ac2 0xdc16a806505c6 0x2b606a8013003a 0x198c514826f09dd)) (q (w 0xb5408d86250aba 0x20f2078c013003a 0x1c3c47288ab009a 0x46c31a87bf0d5a) (w 0x25ac21d839b0346 0x18d43df87b50dda 0x200c08980f111c2 0xb5403283eb015a))))) (q (q (q (q (w 0x46c009801d006e 0xb54032403781aa 0x95416f81f6809b 0xe340ed82ed042a) (w 0x4bc1d38957083a 0xc62032c2db06c6 0x160402080ad8c8e 0x37fa06ac55d03ea)) (q (w 0x7dc14380f18bde 0xe340ed82ed042a 0x4bc1d38957083a 0x3d616d862506c6) (w 0x18942ae8d03016d 0x11b406e40b785aa 0x21b42fe85ff00c2 0x340c2f2864f0ba6))) (q (q (w 0xd8c16a86251aa6 0x2502030c0b70152 0xf740208a31044a 0x157416681f501aa) (w 0x2324515882481ab 0x2cac1ad864e81bb 0x2a042b983b90ba6 0x14341048077071e)) (q (w 0x357203bc0130a0a 0x26744c1844f17f6 0x1dc374881d1562 0x140ff821504aa) (w 0x1c452987bf0e1e 0x19406e87b5121e 0x18b43de89770026 0x31c01b82db01aa)))) (q (q (q (w 0xe3c23e4077803a 0xbb4188411b88fe 0xb643eb82870243 0xb0c08d87e1056a) (w 0x1f5c1c6411b84c2 0x46c11e823b03ee 0x18944088077040a 0x1eec3d287bd14a6)) (q (w 0x19406e825d0c5a 0xdc16d80d50026 0x203bc01d018e 0x268440e8c99071e) (w 0x60445a84671aba 0x40c045815b1766 0x162406e80770aae 0x1c3c3d98005099a))) (q (q (w 0x25dc529896b0f7e 0x1ed448780710f7a 0xb6c06380d50c5a 0x4c00e803700ca) (w 0x122c6ad86e880ef 0x18b43da87bf0e1e 0x1c3c0028d5c8237 0x1444284862d0f7e)) (q (w 0x83c35f8084825b 0xefc22b85d717c2 0x11c40148a811d06 0x2064c38f0192) (w 0x3240968a5f1b22 0x23ac411838f0236 0x19403b8001918e 0x1426685890026)))))) (q (q (q (q (q (w 0x1ef4529896b02e2 0x243c03887bb0f4a 0x31c06a862d0f6a 0x19600e803705b6) (w 0x21541c6816d03ed 0xb6c2ce85a3047a 0x7fc07388b480ef 0xee403b85571a16)) (q (w 0xb6c312847f1502 0x1ed448787bd14a6 0x1de00e80370c5a 0x113c6ae8bb30115) (w 0x8245588983133a 0x133406e8077103a 0x25ac3df870f000a 0x1c43de897714a6))) (q (q (w 0x35431687b5121e 0xdc07a82db018e 0x3d40008013003a 0x294c3d2807100ca) (w 0x1ef43dd896b121e 0x31c06a862d0f6a 0x1624009817105b6 0x142668037003a)) (q (w 0x201c39d83fa8003 0x1efc35680051192 0x243c03887bd12ee 0x17aa032c62d0f6a) (w 0x17f474182c9141e 0x142c32785d30c0a 0x2f144b988b100ef 0x1423f838f1502)))) (q (q (q (w 0x1ef452987b512d6 0x10d431687bb0f4a 0x1c43df870f0b12 0x19431687b5121e) (w 0x1c3c05982cd00cb 0x1ed448780710f7e 0x2a045c2cd0c5a 0xecc29a8b491226)) (q (w 0x160c1ee8a31000e 0x2e312855d03ea 0x243c03280710165 0x18b43df87b50e1e) (w 0xdc000808b0016 0x37c420400b803a 0x1efc38788f7100e 0x8f400840658c62))) (q (q (w 0x178c14a8169042a 0x193c29a86ef13d2 0xb54244848f000e 0x4e2038c0a906c6) (w 0x28cc2b783b703fe 0x155c03884090712 0x405480610c32 0x2c05b83d705aa)) (q (w 0x1ed44878013003a 0xdc1b187bb0f4a 0x18421587ce80c3 0x204403287bf0e1e) (w 0x2dc31887bb0f4a 0x40058013003a 0x1c60548a6280c3 0x22e3f787cf0a1a))))) (q (q (q (q (w 0x54c3e884b700e1 0xe241cb808b0866 0x1ef44bb83eb000a 0x1f6c6ae40718c62) (w 0x260c002850d1562 0x22c12087ee8117 0xb540308071178a 0x25ac3df870f07ae)) (q (w 0x25dc40880650f6a 0x18c43dd87a50f7a 0x2c009801d016e 0x2a420440618002) (w 0x31043f5846d0712 0x2044032806117d2 0x2c05b83d705aa 0x1ed44878013003a))) (q (q (w 0x431887bb0f4a 0x1da000c0010826 0x2a04282850d01e6 0x11fc47288ab12e6) (w 0x200c1fb83fa8017 0x231400588e1011a 0x20f2005c02d11ca 0x3d4410808b1766)) (q (w 0x25dc3df870f11ca 0x18616a86310f7a 0x2c03084471005 0x1ab452989770f4a) (w 0x1efc3de87bb0e1e 0x4c01688e50c62 0x401b801d0b12 0x63ae800100d2)))) (q (q (q (w 0x236400e85890181 0x17944a2400b8002 0xde5d589031c96 0x8f401b8d5d1b4d) (w 0x13c40b6838d03ee 0x33142a485f10692 0x1c3c23f82db116a 0x294c3da890f0f7e)) (q (w 0x1eec3d287bd12ee 0x35446a883b0c5a 0xb6c45388d90c4a 0x7406388c30016) (w 0x79c00088d30002 0xde000805f0002 0xee423c405f884e 0xdbc0b085a10e0a))) (q (q (w 0xd2441d85ef0476 0x230c4c3876305aa 0x74009866300fe 0x17c46880370016) (w 0x1b2450e40018002 0xde26f8c088017 0x37a000cba50001 0x17e31a87bf0e1e)) (q (w 0x1862ae85ab1451 0x1d0a032c5db04e9 0x17bc13240698cc6 0x25d42d5855d00ba) (w 0x17631383a1105a 0x2ecc23a85f10db9 0x110c0658d1880e3 0x1de26284c301fa))))))) (q (q (q (q (q (q (w 0x1dc125852309cd 0x1de00084a70c4e 0x1efc37c86ed10f2 0x1da03fc0010c6a) (w 0x18c43df86f90dda 0x92c1108b4680ef 0x22e0098627055a 0x7e2054c4010181)) (q (w 0x1c3c3f880270526 0x294c3df86ed0df2 0x12d405486310f7a 0x3940bc40a98002) (w 0x2a2059c2e31916 0x18c43dd87a5155e 0x18c43df86f907ce 0x111471e80b28153))) (q (q (w 0x22d4645834f0696 0xb8c46588cd0ffe 0x1ab437c870f0152 0x1431887bf0dda) (w 0x16346af40a980fe 0x36f46d386fd1206 0x193c2e980bf0bfa 0x119c1b983490592)) (q (w 0x33144ce84f1116a 0x1be43878001096a 0x1ef44bb8a530f7e 0x11fc31a87bb0f4a) (w 0xb240d786de816f 0x22d41b984670cea 0xa7c03980791786 0x129c313847f016e)))) (q (q (q (w 0x1efc37c870f0002 0x2a405b40c98c6a 0x1eec3d28aaf000a 0x2a603f88090c6a) (w 0x23e047809b03ed 0x359463684110a29 0x19d416487510eb6 0x12d45e1837308d2)) (q (w 0x1cc66284f10002 0x1be438780df00f2 0x145c14f86350f7e 0x13344b9847f198a) (w 0x1400084a70c4e 0x18d43dd87a5155e 0x1c3c55784350152 0x18d43dd87a50f7e))) (q (q (w 0x1efc38783f100fe 0x203fc07f0c6a 0x1f3203fc07f0116 0xd2c059409b9da2) (w 0x355a054c4451a32 0x1fc1e78b4708ca 0x2ce00084a70c4e 0x2cc000801b00fd)) (q (w 0x129c68e828e8167 0x189c67b84e6816f 0x156a065c001094e 0x288c6af879d00a6) (w 0x174c2fe82910bd6 0xd2420782c90c9e 0x1fc445a83730be2 0x1be4387880508fe))))) (q (q (q (q (w 0x1e943de89770f7e 0x2dc3ff862d0f76 0x40598bfd0b12 0x2ff455780c880a7) (w 0x1e9400280cb0166 0x14c00086350f76 0x3263878322816f 0x2abc38780b702a1)) (q (w 0x1eec3d287bf0192 0x2cc5fe80530c6a 0x1bcc6e040538002 0x26941e88b468167) (w 0x14c00984a70c4e 0x14e5d280010196 0x9f2022cae70089 0x4d40fb40b78026))) (q (q (w 0x1efc66280c88197 0x14c29885170c62 0x32466288048193 0x14c298851710f2) (w 0x1ffa03bc0770002 0x347426e40c9855a 0x129c0648533098a 0x1c298800100fe)) (q (w 0x1dc02985370a6a 0x1b9c1d588c881ab 0xd4426284c301fa 0x129c69482ad103a) (w 0x14c29b8535000e 0x354064800100ee 0x14dc29a800700ee 0x32206ac00100a6)))) (q (q (q (w 0x1c00080d510f2 0x1dc02985370a6a 0x233441c805f0193 0x24f403f405f80ee) (w 0x132c07e8d01028a 0x1c1cf85310192 0x402985370a6a 0x66a029cba500be)) (q (w 0x2f40f081df01d6 0x1de17281b080bf 0x14845dd8147064d 0x141416481cf0db6) (w 0x1cea03fc47f0a16 0x1c2438686a712ee 0xdcc196807e817b 0x1fe0898077017a))) (q (q (w 0x1bb44b582c700a9 0x1dc43b3870f0d5a 0x15608985471776 0x25ac353829702fd) (w 0x1c1c3848449137e 0x1ccc0e7873d157e 0x32608980770dba 0x44c171881313e5)) (q (w 0x240403f884881ab 0x151a03fc00501aa 0x4c23f8b030142 0x284c4bb804e8143) (w 0x1c1c384870d12d6 0x284424404f8232 0x2bb435d805e81bb 0x148405287710d5e)))))) (q (q (q (q (q (w 0x1fb412886df0896 0xb0c16b82c9039e 0xd3c48081ad0a76 0x6043cd89d080bf) (w 0x1b24490897700e2 0xdcc3d487050e1a 0x1dc4f9834f00be 0x1c648082e307d6)) (q (w 0xdcc1b7834b00bd 0x141406e8071009e 0x28440689010a16 0x13e03f800507d6) (w 0x2e844df896b052d 0x1cf455f83070e0e 0x343c36e8733039e 0x44c03b850b0a0a))) (q (q (w 0x2124290805480bf 0x354480805f08e6 0xe743ff4055800a 0x1de1608aa080bf) (w 0x2ce46d0407f80be 0x8d40ac88f90db6 0x28d418f82d10696 0x1bb4180873d06de)) (q (w 0xb3c164870f0df2 0x14840c084b10ee2 0x240417184730bce 0x389459c89f281ab) (w 0x248451a8c8b046a 0x1b74399873d0e0a 0xb8c28585051a1e 0x31c42488ff01aa)))) (q (q (q (w 0x2404467880d0156 0x13c002805500fe 0x156160829a809f 0x6043b8870f0e79) (w 0x369c28a87371092 0x13c45f8901035a 0x404382891680ff 0xb8c5f589251242)) (q (w 0x9b40398079029e 0x233c45f8901029e 0x34a440688490116 0x233c23f807f0872) (w 0x1fe02788dd0116 0x203406acd871091 0x151c3b886f91a52 0x237404588cf08fe))) (q (q (w 0x1fe027807f09e2 0x376461847f1485 0xd2406e82c10c75 0x6ec6c286610a2e) (w 0x1fc06ec0130c46 0x110c4a3404f809e 0x4c1c18ced0496 0x13e03f804f01cb)) (q (w 0x145c2a38d430ee1 0x18741a082b880ff 0x14cc22185d10c9e 0x36040fb87fd14aa) (w 0x189c10f81250dde 0x129c26184c51a3a 0x264c03f84e681cf 0x11fc68e84c501ce))))) (q (q (q (q (w 0x20ac313808b119e 0xd7203fc8dd094e 0x143403f40eb894e 0x20d203fc04f1056) (w 0x198412580870bc2 0x644a381bb1b0a 0x1fc043c0130c46 0x53c5f7404f809e)) (q (w 0x3ce166858080ff 0x1fa07ac2bd0c79 0x28e203fc83b05c6 0x202208dc2070606) (w 0x1dc2096c8270262 0x20c07d85470d8a 0x22c46782d308fe 0x4d6027851701f7))) (q (q (w 0x10e421e87271c99 0x146c29082d31b4e 0x240402780fb0a7a 0x2ff446784b5117e) (w 0x4d642488ff026a 0x1b1458b872d16bd 0x14f4169819701fa 0x233c027808301f6)) (q (w 0xe240ce40fb826a 0x23e407e84c30ab2 0x4d407d80351366 0x233a07dc4a7009e) (w 0x4d608583510462 0x4d44d983871279 0x4d60d684a702e2 0x46a09cc197119d)))) (q (q (q (w 0xd447c84c30712 0x42c09a88ff0272 0x13c25380fb06a2 0x27ec1a481d481f7) (w 0x1aa435587a50e1a 0x44c29d88cf0ce2 0xd2c0a78326826b 0x23e409cc6e7069e)) (q (w 0x240421b80611092 0x142c28b8113117e 0x3ec46e88ff026a 0x44c09c4147809e) (w 0x12b401185028273 0x16ac03083dd000e 0x2122011c6290aba 0x240401188f90272))) (q (q (w 0x142c47f8135117e 0x51c02780fb11ba 0x212429080c8826b 0x141445f8901026a) (w 0xc3407d88dd0a16 0x179c3c840fb809e 0x1e94100860507ea 0x27ec383870b137e)) (q (w 0x22fc1a882d308fe 0x46c47c8035119e 0x34a441583510712 0x3ac287850711fe) (w 0x347441584c301fa 0x23742538d29098a 0x3ae07d880d009e 0xd2417d80ed0ecd)))))))) (q (q (q (q (w 0x11fc25a897b0a8e 0x203407584b7119e 0x1b12076c04f01f6 0x34c0f7872d00ea) (w 0x212407685211a1e 0x3ac16988bf1202 0x1d6467847f009e 0xd243b587a503a9)) (q (w 0x11fc29d897b0a8e 0x1e94743820281a7 0xb4c383870b137e 0x22fc069852106e6) (w 0x11fc169850b0a0a 0x233c03a88490aa6 0x332203ac0eb009e 0x78c48787ed0f42))) (q (q (w 0x15842e98d1b0f8e 0xb4c33583490c9e 0x18421b802281a7 0x12dc069402391f2) (w 0x1434415804f01fa 0x3ec406802301d6 0x264434f406180ea 0x8c373834914ba)) (q (w 0x1d403080d391fe 0x13a030c8ff009e 0x1860308075861a 0x2cfc4048d29010d) (w 0xe0c4d9851701fa 0x21e009847f0032 0x6ec29a8b110495 0x1fa40f18013128e)))) (q (q (q (w 0x12dc40482a10126 0x209c46580fd0226 0x92a049c0190a1a 0x4c0dd866117f2) (w 0x24c2a988f501d7 0x13c46580871392 0x23d2043c0610032 0x361407583490cd6)) (q (w 0x24e25b801905a6 0x3ac1a486e711e9 0x272404980191b0a 0x18402780870116) (w 0x18623980c8809f 0x13a043c2e31be1 0x14c40dd404f80ea 0x13c00980e511a6))) (q (w 0x152c26c828280eb 0x2012049c6650a62 0xd7c19c40c98a7e 0xe74311866101d6) (w 0x24c02780750192 0xc6055803080eb 0x13c47980b711b9 0xc980ea))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,1121531562246217780),(2,67),(3,14631420108),(4,8560329696078257004680),(5,61146577141910517915467537129018867756),(6,207993875794555023565875363844),(7,614075084644440797446239076404),(8,8560081975006121230376),(9,163),(10,125908377215129),(11,1121531562514907176),(12,2040039),(13,123709488275657),(14,126458065264680),(15,15101255881),(16,84121834545192),(17,74961924180253491501760565),(19,99143280947737883534860293),(22,712789),(23,1603384829692125252),(24,64987179224154252283945000),(25,1540278906820091926),(26,1117018615965098104),(27,67405547466815706261233797),(28,65969835572562788519445135619644628998),(29,6896593738637736247949122121408564),(30,981897982155620454),(31,9150616501986083668020),(32,70126147164364328548991125),(33,7637744768020833730696),(34,3925377623021129934291629775335161194726588482),(38,8523409190180961402920),(39,968339897092644917),(40,9961593105865477586959),(41,1761401),(42,1121531560635605032),(43,125359426814025),(44,70126183936239890450153512),(45,9076766475296462413959),(46,8523427204579739639849),(47,1121506263210197016),(48,17614238560736589261756676583962435609),(49,1261048029516038151),(50,15369773261),(51,1108007568553951367),(52,15100780596),(56,185589974592715397769145755995561220806170990793187348),(58,1121514512769065013),(59,16711753768),(63,954809304517877785),(64,31132791662929753703522312),(67,1387164214124421140),(68,15838978100),(69,14430150857),(70,8449572640197643239464),(71,80274080735272),(73,16711950551),(74,74961592138833777457561672),(75,110510113611816),(76,123159664394264),(77,67132261031759413856219153544220033028),(79,84121834528808),(80,16710901833),(81,110510717607976),(82,84122371432488),(83,123155570753623),(84,435612943491313339643826040559154099331092),(85,110511187370024),(86,9482693908164473159732),(87,8523427204579470811176),(89,6491064351629762090302364765593606),(91,15101255893),(92,9187491968584946090036),(93,4219246330294658315468693994274948),(94,794789545334485120562950823961),(95,1657384043413102665),(96,544993835873640488),(99,1040449724912705576),(100,968339896824135733),(101,959350843269857414),(102,463918593596530719),(105,614083246664484508333280403476),(106,1396252231980195865),(108,162734633459748),(110,9187446939181984153640),(111,1441218408325832729),(112,8486515702034280816792),(115,9150553451588079255605),(116,999917329072046103),(117,16711983319),(119,15384998935372755279892),(120,9076843046387410395271),(121,8707903660214080274472),(122,9445854497301805334568),(123,423365854844108822),(124,15101255840),(129,1603336999258464333),(134,6287809451250094793243592747188263),(142,25388475337673277540712452),(143,6287799536849263634700497624121348),(144,846779546632224820),(145,84122639949876),(147,86321663098932),(148,8449577176790337634356),(149,117107988783156),(150,8486461622547485261848),(151,86321931657268),(153,84122639835188),(155,117108257234996),(157,117108525670534),(158,117108525670452),(159,117107988668468),(160,56630687637529),(161,1042377552306031876766913732630),(165,1153047413319721173),(170,8523350610944776216669),(181,14362542231),(183,14362534021),(185,12544222866021097775177),(186,47832312832029),(189,93097618525725993520513029),(192,193520556695583),(194,436899747228540953),(198,67706635002884023475404840),(207,117112150016204),(210,31133418915280304214450201),(211,3726679198787932069917),(213,8560118003803140194344),(218,1860043277463117903),(219,16711860310),(220,169328750534676),(221,16711925922),(225,1004356048117006377),(226,202317387866129),(227,328800157871292433),(228,8560118009300698333224),(230,1067465825119158408),(232,1612349146650976263),(249,140752589545632),(250,125905154768936),(251,9798992004),(253,202317522280465),(254,153933708468232),(258,828752501658509364),(261,1387164214124494893),(264,10773348923201055662084),(266,95118829191208),(267,1044961022799355944),(268,90718635196456),(269,30528956027997586175721489),(271,9150553418602596302968),(273,75264081839173655507410985),(277,74961592138863465278144584),(280,328795760898547732),(281,1121520014622687260),(283,1116958684124225559),(284,96218475716648),(285,127005338427432),(286,127004801294376),(289,70126183868674899044253736),(290,101715026550825),(292,125359426805908),(293,14967038156),(294,900773258164101192),(297,101716034101288),(300,633892705661608541904292094088),(302,8597011484801921089576),(303,128105521225768),(304,6789194543930004275240),(305,252565763055637102942576877574),(307,7563885732482891530380),(309,8121049175),(310,2951807851951399550984),(311,123710025072726),(314,1933537),(315,16711950555),(316,900803494196871191),(317,126458200227942),(319,126458535796936),(320,127008023109833),(322,136895036563481),(323,102266259734690),(324,56630687506439),(326,1117010363385913439),(328,4095636594410358423596),(334,1040449725516660871),(337,84122438541352),(340,136901614051368),(341,1153058409375014952),(343,53331213279271),(345,8080642287066521157766),(350,136904835899432),(351,1013420427278712952),(352,136904835670056),(354,53332153016351),(357,423386195809214484),(358,128108608659496),(360,128108474212392),(362,128108608430120),(364,97318524297256),(365,101715093651496),(366,136901613223976),(371,17181737169),(373,126458938450080),(374,12550823988),(375,12013690932),(377,1049465172316979241),(378,1117020816129425449),(383,105014568730665),(386,1002834193910409017964586123268),(389,103916265185332),(390,6912647209),(391,103914923008052),(392,846777896962129972),(393,846777896961998900),(394,1585320401323024415),(395,846774597487591476),(396,846777896022474804),(397,9150287705672744869909),(402,136351858229289),(404,684613669652955160),(405,136901614051380),(406,21475270701),(412,9445854497301738356889),(414,609131486839280785675740586009),(415,136905708314825),(417,3579082725447514112020),(418,59157542094168419807198453864199692292),(419,16712007895),(426,59489890207579233004888689873069998096),(428,842263300809064500),(432,12684992564),(433,12684861492),(436,609136624958968043875427598376),(437,56629748113433),(438,136902687826072),(442,17181712599),(443,8781695141206379520040),(445,1040457422299242536),(446,7221384601927126756510013545693188),(447,1035886744006369328),(448,117658012811350),(454,6936804518167793008680),(462,16711360552),(470,1108009767241474100),(471,8449626719135353315380),(472,1031442526463230085),(474,436899197472710678),(477,436896997912944662),(478,3800466178930859647044),(483,16711360564),(486,12027736546106405347334),(490,17614360255194211061098755824273268757),(495,29319661219451688064376857),(496,262474118076943804446558969862),(502,14295179351),(510,1697904893911859225),(511,123159664861280),(513,2150175606465101724096830399414301),(514,446468079638839428293334259933471037341702),(519,202315508719661),(522,3800421132488621236246),(523,16510623959),(526,828752501926993972),(528,15053020595190753755202),(530,123709689569481),(531,1843415),(535,125358687854692),(539,1117015317564457080),(558,1008928926104912016),(560,60479649685545),(563,21475827757),(564,14647043593583743614985),(570,1585320400853246025),(572,227054990180374),(592,1126319677372007947206692183419507050083975184),(601,7896161283299176947737),(608,7379161553578062700611),(615,1020094631340550533447124434950),(637,140749166624925),(640,140752589496480),(652,1153046864033194133),(662,1031444175865422030),(668,1153046863966626006),(671,1008859098793811993),(689,15089819494548301324294),(692,1117009812086513737),(696,136904298799264),(714,1040457422434017319),(720,1071984270166769830),(724,140751784263881),(743,7859159753297231028276),(744,15436906723),(761,126456656355462),(765,175929175973948),(775,1878068121400131634),(796,118211795460148),(805,999917329072046230),(820,1751936540138848260),(822,1769950938648330244),(823,1787965337157812228),(826,1823994134176776196),(827,1842008532686258180),(828,15385071001765033975876),(829,140754200207508),(830,26391030841352),(831,3578997151558109806600),(833,176474166648857),(840,3468379716069084962823),(842,3350799),(843,3481873),(846,127003794268213),(848,125358621040692),(850,959379434061930649),(851,3449113),(853,3514649),(854,3547417),(856,10201260055),(858,3383583),(859,136905708339425),(860,3514655),(861,3547423),(872,1771072098453726347272),(874,3547433),(877,1783483730447679532),(882,1585320400987480137),(884,15385039471619370197028),(886,3547445),(887,14698602646),(892,3547447),(894,32038784983802034472189980),(903,3547457),(913,16711852180),(914,117112082473012),(916,3481929),(917,2941257),(919,117661972496408),(920,671058886882697224),(922,1153046864033554592),(924,3318111),(926,222122824515637),(927,15100911668),(929,17181155380),(933,15503990991),(934,14295474323),(938,3800466176181677580310),(943,8412152194057900466201),(944,125358688600164),(945,140749166624820),(953,10201784453),(954,959348643239198744),(956,3579091739247999762454),(957,1261048030455603207),(961,3579060207449779937300),(962,1585320401457348625),(967,792313664997628419433094881326),(972,7933005276386017091636),(978,3481969),(980,60479649685552),(982,1860053722890649650),(983,959382182505422900),(987,532374972757682964120619630737),(993,8120664112),(996,140749368041524),(997,959377232421355654),(1003,103915527094324),(1006,1022420481855488052),(1007,1022418281489924148),(1021,207263780380679),(1022,1117012568181407864),(1036,9150553451591300481076),(1037,170430141186079),(1047,53332488560681),(1051,702609372504858647),(1061,3800421130838011592726),(1065,8523395679379461947524),(1066,131404324462644),(1068,9076766473640080891927),(1069,1031448572636536884),(1072,1585320401322975249),(1076,12101528027100852330564),(1078,15906668685),(1079,120410818682932),(1080,136353804877944),(1081,123710025072775),(1084,118211795427380),(1086,222122824515613),(1095,117111478526086),(1099,117661972529180),(1100,16711000125),(1102,8449455563653923258420),(1104,959370085729984564),(1106,140752790921426),(1108,140752790921364),(1111,55528894308381),(1114,991292),(1118,17181581517),(1120,1116972980930379896),(1133,153933305790469),(1154,12618036868861838114889),(1156,6510313489),(1159,3416421),(1163,96717976576180674074034180),(1164,1540284404982276118),(1166,3383639),(1168,3383607),(1169,20892398829588),(1171,3800421137436624887830),(1175,423365854844108825),(1177,846763051877277829),(1178,1540282755446104086),(1185,1387154318519672857),(1187,2040044),(1188,12101519019901194911749),(1191,117110337675316),(1194,1117016417612955768),(1195,101165607051316),(1196,262472003637517751443241058334),(1197,3579060207451055112223),(1199,8560320698774203703348),(1200,684603224292237336),(1201,64987179143083960426365063),(1202,66526292385817),(1203,169881459138601),(1204,1121522216397873300),(1205,3416405),(1206,3579091739247865643028),(1207,8596867351469420511256),(1211,3514721),(1212,26391030841380),(1213,436900845800882217),(1214,1040449724912705683),(1217,193520556744781),(1219,1843388),(1221,117111747322004),(1226,13134568225872584286281),(1227,9150274193224595308596),(1230,66526963794000),(1231,226505905651792),(1235,959370087072161844),(1236,968391031027638324),(1237,7933005284632488460420),(1239,684600475513331736),(1241,14430150804),(1243,950360687451996212),(1244,6510329873),(1245,53332622835753),(1246,1044947826982305928),(1247,3416373),(1248,391846156487073817),(1249,136904298897556),(1252,116556286443604),(1254,3579082728199984545812),(1255,16712007864),(1265,3383655),(1267,15090697706924220629017),(1270,16711983305),(1274,3557007380),(1275,3557007385),(1277,21475328041),(1278,9187433413538822389784),(1279,3726512548007385571366),(1280,21475328017),(1283,6912548886),(1288,32039670540121858879045636),(1289,3449161),(1291,3579091732649990471688),(1296,3449129),(1297,170428396429334),(1306,20804182054),(1311,30830486416546749686530052),(1315,486445391383273513),(1316,193520556802121),(1318,2621481),(1321,3514697),(1326,3407913),(1333,176473696837640),(1335,3578997151558109700116),(1338,3579082725450735714312),(1340,3579051196404717559828),(1341,495455339148984400),(1342,486442092244631600),(1343,3726679202636424093766),(1346,1333121018595975206),(1349,11363577184513824161817),(1350,46732801204249),(1353,3579082725447514095624),(1356,900766659550552089),(1358,1044961022799356068),(1359,170426852696089),(1360,2040040),(1361,140742857556016),(1374,270242367599198228),(1375,26389956968468),(1387,436895895179730969),(1389,2693494877130267500566),(1391,3579091736498750930966),(1397,53332488560700),(1399,53332488618032),(1400,3800466180030908145686),(1402,262474421489161483201370275844),(1407,130307430326444),(1408,28412966764657727714304022),(1413,3221536790),(1414,2693440830086247030804),(1418,1771072099553237975048),(1420,123324010841229073163264048),(1425,31133049917337438513209366),(1426,1031441426817859781),(1436,14647097636781151133702),(1446,123700897030169),(1449,7220787912409933663549492291813412),(1451,3579091739247999860758),(1464,13208332683068834390057),(1465,999912380665405587),(1467,2150158270771006118231380328521732),(1469,463918595274252313),(1472,21475270685),(1473,136347495112727),(1474,136904298897592),(1478,1477234008990973960),(1480,117112082505881),(1482,3579051193653321211912),(1488,1787965337627713540),(1490,991273),(1495,1612349146651205673),(1496,202322756632624),(1497,1585320401255964703),(1500,8120606758),(1503,14942159953224739758086),(1504,20804460563),(1506,1531277205727518788),(1510,1261054626988498963),(1514,414377897042845716),(1521,99135643833552435346219033),(1525,170427658002457),(1526,1950110317778518038),(1527,4026941462),(1528,20804984882),(1529,130856783634622),(1532,17181745357),(1538,8120557590),(1540,923348437818286213),(1544,13209454080476299665487),(1549,17614157431096058850378155918396276740),(1554,2039992),(1556,463924093772226582),(1569,262463237744544753136515039236),(1572,13134536697924198670341),(1576,1387164214594281513),(1578,227055661408287),(1579,235851754471504),(1581,423355409080950803),(1584,14698602694),(1586,9150490359409638965264),(1587,56628070391830),(1588,9076798001593969737874),(1590,12913148744694349021214),(1601,1067478469435760772),(1605,170431214927919),(1615,125359426805970),(1616,881501563282706316697627066372),(1631,8781690632659889864870),(1634,66526963810377),(1636,202317388062737),(1641,1612345298024783945),(1645,15369470125),(1646,33249260505570787199418406),(1647,40133852315665),(1649,1585320400987488287),(1660,1603340847884836900),(1663,1540278906820018201),(1671,123314344747336099095494722),(1673,8120606742),(1674,1108012517295800498),(1685,2621487),(1694,117111478526085),(1705,8781695141208057897161),(1709,175928101806101),(1710,96717976684280812919078941),(1719,1540282755445891091),(1724,16711950524),(1730,2039996),(1736,1603336998251765833),(1741,8560329695528098078856),(1747,262471399174598936929398964252),(1748,117111142981785),(1749,127008694321327),(1752,202315508604967),(1755,122060220457095),(1759,1044949476249731207),(1765,193520556818509),(1767,9150292209824074612856),(1769,252559716987521837668862312452),(1775,178283314408939000453610389508),(1777,16712057054),(1782,12101501009351378804804),(1799,12101528030949210136644),(1805,14430150789),(1813,274848683283127074027672223748),(1823,421967749342159459622588177011004198297621),(1829,107607384908447333017559113),(1849,2621457),(1859,1387137825308483604),(1864,170431214927913),(1867,1153058410315161801),(1873,9150490368207477612664),(1878,8781695141206782714022),(1896,1819512527668027438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751910 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20340648a8d1091 0x79407c40c980ea 0x13c03a88f30192 0x45c4d988dc809f) (w 0x32641589f501fa 0x7da027c075009e 0x5f203ac13b0762 0x14b2072c4691742)) (q (w 0x192a076c52b0a5e 0x1e45ca40f98772 0x1e448b40fb8722 0xd0c0bf80630292) (w 0x1dc4356870f08fe 0x1be406a40639492 0x23cc4678a490ee2 0x2f5442440d5809e))) (q (q (w 0x35404588dd0226 0xa1a06ac80d009e 0x4c3eb41178026 0x4d600987ca8237) (w 0x13ea09cc01310a5 0x4c3b141478026 0x54600987b6829b 0x26aa0a9c0130375)) (q (w 0x4c026415b8026 0x13621380d48027 0x35602680e711b9 0x132073c5370455) (w 0x11bc4344169818e 0x104420c807082db 0xd2c36d80391672 0xcb41b78c8b046a)))) (q (q (q (w 0x240445f82e3146a 0x25ac3b886f90e1e 0x35423f85490ece 0x324026804f1092) (w 0xe647988cf11fe 0x11fc01c82d315dd 0xe646788f3009e 0x33c21080250ced)) (q (w 0x5640eb851b01a2 0xc7c18a8545046a 0x248434b8977146a 0x1214382870b0e1a) (w 0x9617182d71ce6 0xc41b4825f01c5 0x78c0a8848f016a 0x1ff421880250fda))) (q (q (w 0x22fc02780e70dde 0x2ac31383eb1202 0x1fb2012c04d0192 0xd243828e731266) (w 0x87c18f8bef1242 0xb8c4248025028a 0x23fc186804d0192 0x19ba012c03911e6)) (q (w 0x1ff2018c15f02b2 0xbaa01cc0e70dde 0x134064802503ca 0x12ec24d829c804b) (w 0x2bba038c0fd1b9e 0x1c40c540b5809e 0x1fb44b580a503c6 0x2d42a482d70ece))))) (q (q (q (q (w 0x324026804f01aa 0x23cc467847f004a 0x10c133849480e3 0x2c41b982c301c6) (w 0x1dc43f6870f03c6 0xa8c6e785491212 0x1c40b28167043e 0x324026804f08fe)) (q (w 0x20ba021c8f3119e 0x10c47988cf009e 0xbfc65f4043884e 0x940b4804280e3) (w 0x310c5108a84814b 0x314410587090696 0x2c616982e306e6 0x4640838a5d137e))) (q (q (w 0x240445f80d30046 0x1a9446e80a50b12 0xa041eb8c610ffa 0x10c02680c9004a) (w 0x236445380628047 0x1b041088a8a804b 0x12ec182840f0c1a 0x1bb44b580ef0f4a)) (q (w 0x1dc43b3876b00e6 0x2a4c1bc838f0722 0x9423f89cd1492 0x322c3c74025809e) (w 0x1834304849f19a6 0x1be44b589e30976 0x1dc43b387650e1e 0x13c4e685490716)))) (q (q (q (w 0x64404880b000a 0x19d2021c47f0046 0x195c2f2873d03a2 0x188c4038bf90496) (w 0x64404880b000a 0x278c1a280230cc2 0x1d94387896b121e 0x13c2a487710ece)) (q (w 0x8c00c88091016 0x14fc469404d88fe 0x127c4b64063900a 0x11ec41c80610a36) (w 0x233445182d315de 0xaf431d40618226 0x2d625388a4814b 0x2d4012811301b9))) (q (q (w 0x8c3118661014a 0x41c08c804c804b 0x29405a88010086 0x9401186230cc2) (w 0x10e330814a804b 0x20bc012404d84fe 0x2a644614025809e 0x188c33080a5016a)) (q (w 0x32601280230ffe 0xbcc02180611185 0x64027827f1542 0x32401287ff0046) (w 0x198402180b4804b 0x18a021c01904fe 0x8c021866106ea 0xe740114025804a)))))) (q (q (q (q (q (w 0x20bc4764025804a 0x13c2138019061a 0x232a021c0250046 0x940218019061a) (w 0x8c03b80258046 0x13e1228c248087 0x10a030c623067d 0x152021c023009e)) (q (w 0x184012404f8c46 0x46405840558046 0x29744df8087020e 0x23ec47a808b11ae) (w 0x13c18680050032 0x8c012804300aa 0x963aa88488047 0x23fa021c55d01e5))) (q (q (w 0x13e01188e90d3a 0x8c47482370049 0x8c1464025919e 0x18e1a88b0080ab) (w 0xbdc2a385fb19f1 0x183c3b2817905f2 0x247438786ad121e 0x13cc48c874f0e8e)) (q (w 0x30a42ac8da709ea 0x1bb40bd408780c6 0x12943b88af50d5a 0x2d5c2a1860d0946) (w 0x377a043c0870ef2 0x5f446d8d6f1992 0x1b5448e87a5150a 0x1dac2c683c90d5a)))) (q (q (q (w 0x29ec56f87710eca 0x21c2ea847b1b96 0x23a448088bf00aa 0x23e41f584b50046) (w 0x267a012c025006a 0x9202ac1b508e6 0x9601188e9046e 0x94043c02d11b9)) (q (w 0x203401188e9009e 0x8c5a688e8804b 0x9601288f3101a 0x13e171822f1095) (w 0x32a058c2c51091 0x5d442440b5824a 0x32e05888ce8193 0x74a067c02311d2))) (q (q (w 0xd240ca864f10da 0x20ac5f780f70262 0x212428f817502c2 0xb8c01188e9004a) (w 0x23a404380cf006a 0x32441540358046 0x2552064c02311d2 0x198c2a78555087e)) (q (w 0x23cc06481e51b52 0x23a40438025006a 0x17b475640258046 0x2061e08080806b) (w 0x210a064c1571645 0x644b0810b0f06 0x33e0128023036e 0x212068c51702a5))))) (q (q (q (q (w 0x2c643438a0105a6 0x250c01586770cd2 0x241470784a3094a 0x1bb448e8a130f4a) (w 0x1da43b5804b0e1e 0x15450b87710eca 0x3442a384c115e2 0x11fc06783c106a2)) (q (w 0xae0118025036e 0x1fbc41b80d115e1 0x8c0db8019104e 0x18a015c02b004a) (w 0x1ffc40e824d04f2 0x9401181b70056 0x12e154863e8057 0x187c6f185e508c2))) (q (q (w 0x25ec02540558cc2 0x187c1a880550a2e 0xae012802b0cc2 0x6dc01582c5101d) (w 0x20e2015c0250046 0xac40e804b82ea 0xae0128023036e 0x208c00c80c911d9)) (q (w 0x6dc0158099118e 0x16a2015c0250046 0xb0202ac63b0c26 0x3a4447a4063848a) (w 0x187c00c86611d2e 0x27ec382892105c6 0xd440128077115e 0xb0415540858056)))) (q (q (q (w 0x30940318aa08193 0x92067c17100c7 0x22644ff40d180ee 0x2094068822f148e) (w 0x2084016881f002a 0x1fbc00c88270046 0x9406782e3004a 0x200a015c0850056)) (q (w 0x187c05240858702 0x2a8a067c66700ae 0x9140c3855508da 0x199c1a88b851386) (w 0x5d441d40d185a6 0x9401680cf01a2 0x27dc0158023010a 0x8c4fb80850096))) (q (q (w 0x16a44e0872e8097 0xb0406486b70c26 0x943338023036e 0x61c39a40c986a2) (w 0x270c02a82450b6a 0x1d82068c667170a 0xb8c11789ff13da 0x8c06480d104f6)) (q (w 0xd44012802b0032 0xaf4550404b8096 0x15616080548193 0x225c33380cf103a) (w 0x153c45e8872819f 0x199c0c380b50aaa 0x33c12289c30466 0x9401188970466))))))) (q (q (q (q (q (q (w 0x232a015c04b0056 0x23b400c80a100ee 0xb64008404b8032 0x2d615e81470143) (w 0x8c0128285036d 0x3462448006819f 0x17e067805f0049 0x278c50989b906a9)) (q (w 0x11fc3b28769123a 0x11fc0a985170a8e 0x34c03b805e81a7 0x26401281b70096) (w 0x70a025c023019e 0x17e6c281530692 0x21b406181cb01b5 0x251c0a3867b05ce))) (q (q (w 0x1f43f486611b0a 0x223c16986d100da 0x34f411188f5040e 0x55c00c805f1196) (w 0xd2407e8abc80bf 0xb4c3308d850cf6 0x198429c815280ef 0x1dc13c8d3d0446)) (q (w 0x6dc015805f034a 0x5c402580250046 0x645bd88ec80bf 0x1dc1b688c680ef) (w 0x9401181b702e2 0x17e025802b00be 0x9400c812d0e45 0x13a03bc02b035a)))) (q (q (q (w 0x4c4391404f8782 0x18a069c7ff00fb 0x17c01580d300fa 0x3a1c04d4063804a) (w 0x1ec2f4811d0cea 0x2040ae896719ba 0x14169822f02c6 0xdfc027847f0782)) (q (w 0x6b400c807700c6 0x940db802d0056 0x17c04c804b05a6 0xd2403f404b8046) (w 0x940db802d1b0a 0x273a027c04b0046 0xe74012405f8b6a 0x13c18680230e5e))) (q (q (w 0x9400c804b04f6 0x23c05a404b8046 0x2fe426184970afa 0x184c32481f30aaa) (w 0x51c05281cb0472 0x199c02a85191af2 0x13e4e1813b0e9a 0x270c02781310489)) (q (w 0x2fe419c404f970a 0x187c13b8571000e 0x13c39781e503e6 0x8c0258667019e) (w 0xfe2011c02b004a 0x2082012c3c500e6 0x2594011402b87da 0x425a83288097))))) (q (q (q (q (w 0x1560608022809f 0x8c031c0531005 0x1ee02988e280ef 0x237a03ec0531079) (w 0xb8c71f407f80a6 0x23e02988e48103 0x1efc37c811f1771 0x28d204dc0230c6a)) (q (w 0x1bb437c81b9021a 0x2d601186350f7e 0x2d408781010135 0x1f606f807c8137) (w 0x2d631a87bf0e1e 0x26a060c05311c1 0x18d43df870f1a56 0x14011808f0046))) (q (q (w 0x1f0c011404b8096 0x12e025834f059e 0x34204dc08f0169 0x2e9401140b5891e) (w 0x8a025c04b019f 0xd2c04040d180a6 0xb8c6458005069e 0x1ab438780a906de)) (q (w 0x1efc37c80050dda 0x2392040c0230c62 0x344011808104d6 0x14c462404b8096) (w 0x2a602988208103 0x12c027804b00ed 0x239402a404b8046 0xfb4011405581a2)))) (q (q (q (w 0x8c000805500ef 0xc463640558b12 0x2fc66285491a26 0x1ce42e9847f004e) (w 0xd2c76886db0c9e 0x1bb447280050692 0x1e943de897714a6 0x1be41718c8b0f76)) (q (w 0x22d4011862f0f7e 0x8c040805500f6 0xd3c45a402780ee 0x1f92013c023004e) (w 0x9bc0e2854f03d2 0x198c13a80650ba6 0x9c02588df00ae 0x20431787bb0f4a))) (q (q (w 0xba013c02300ee 0xe243d688b50692 0xac5c88da90936 0x1ed4487870f1702) (w 0x18bc3d985590f7e 0x12c01380150182 0x15403b807b05c6 0x8c02a801d0046)) (q (w 0x76067802300a6 0x8e2658b250989 0x222013c01d10f1 0x2e94046402b803a) (w 0xbe00e802707da 0x7d416d89b70e49 0x32a018c01d026e 0x741e38381002a)))))) (q (q (q (q (q (w 0x249c3a588fe8097 0x233c24d884902c2 0xffc4b48023098a 0x5409b80310096) (w 0x9c017801d0702 0xf6404b840a802b 0x741d2812905a2 0x541f680628047)) (q (w 0x741778d14805f 0xfb4047807c8063 0x18d43df870f0097 0xb7400b402f805e) (w 0x16c2054017803a 0xe9409483d90b6a 0x5a02ac01d0c46 0x5440680178c46))) (q (q (w 0x1b4050405b805e 0x71c11c826d0fda 0x15dc4248117029e 0xac03a8cdb0712) (w 0x233c09e89a906b2 0x7d445080170046 0x356c524406d803a 0x1aac4bb870502f2)) (q (w 0x53c5f586f71242 0xc5c170884900eb 0x11fc036882b03ea 0x7400b8023119e) (w 0x1aa43d2800a80ef 0xb3c164850f0a0e 0x2afc1a1817905d2 0x2e23f814f00ea)))) (q (q (q (w 0x20ac03b80fd1092 0x11fc002856100da 0x5c467805b11fe 0x306a036c02f0046) (w 0x278c5098cd3004a 0x1c14384850f0a0e 0xdbc575860b0212 0x212423f80750016)) (q (w 0x1b41a483631056 0x2404002856111fe 0xbc02d8023119e 0x2302005c01d002e) (w 0x2a74018811701e2 0x1574166837b075a 0x129c01786270016 0x2e00e801703ea))) (q (q (w 0x5c00580b711e5 0x64026400b805e 0x54406801780aa 0xc944a74023805e) (w 0x216458a4025803a 0x20c11789bb0cfe 0x129c47f847f05a6 0x74313803f119e)) (q (w 0xf8c07486d08063 0x7418c889d03fe 0x11541148402809b 0x2c34549834d06a6) (w 0x26ec169823114de 0x2b6a02ac47f0106 0x3f402683491706 0xc944dd851700aa))))) (q (q (q (q (w 0x11fc012882b0062 0x22fc480801505a6 0xbc01f88cf0106 0x9600e80230016) (w 0x19c314836b11fd 0x386c09588c101da 0x233c01288f31366 0x2c253802f007e)) (q (w 0x2e00b801d0046 0x2c474803f0195 0x133a00bc01d005e 0x23fc1e0828908f2) (w 0x25541528dab02ae 0x1a4032811b1056 0x240400b88f3130e 0x203401f88cf117e))) (q (q (w 0xbc00588e9002a 0xc2c6bc4017803a 0x8e00e8969170a 0x2644d7896f1541) (w 0x6dc01780150ac2 0x5600b80230016 0x273a012c3df1085 0x322017c2dd057a)) (q (w 0x27b446540318282 0x3d2018c0190062 0x187c3308b7b05ba 0x2c0db80150062) (w 0x29201fc01d002e 0x23b4330847f004a 0x54018803f0c3e 0x5c00c81b70046)))) (q (q (q (w 0x234401400b8016 0x5843aa4015803a 0x18c425a83fc802f 0x960a78a068047) (w 0xf0420a40319072 0x90a026c6b1007f 0x203202dc1f7013e 0x2c16d80658002)) (q (w 0x35c22e4067803a 0x46c090811680db 0x7240d587c90472 0x46a03bc01d0042) (w 0x27c1c681ab0476 0x81403b81f700b6 0x26f40364077803a 0x6ac02c8db7081a))) (q (q (w 0x2ac3cc805b0392 0x7d410280af05a2 0x46c01d4059803a 0x6ac161823914fa) (w 0x81402d80210392 0x15243b3896b03ea 0x1f7c1d74021803a 0x197c09985370a6a)) (q (w 0x98411c85f303ee 0x17f430285e50586 0x7431381f5040a 0x14dc29a83ae8077) (w 0x16440fb865f0aae 0x89c11c82bb0be6 0x7d416185f704c2 0xec1b8801d0c4e)))))))) (q (q (q (q (q (q (q (w 0x1c3c10283490236 0x1e943b289e30ee2 0x97447f85490ed6 0x1074415850d0042) (w 0x7400588dd03ea 0x45c2e9803a80b7 0x12fc1c4885b0b0a 0x1f7418c82ed01fa)) (q (w 0x8412e805b0622 0x1dac3d2876712d6 0x1074415850d0a92 0x11fc00588dd03ea) (w 0x2b403b4021803a 0x157416680430082 0x16400088cf0042 0x19c0fa853b0016))) (q (q (w 0x2c032801d002a 0x861f58038802b 0x7dc0ad816709d1 0xee5d280148073) (w 0x1741eb8c610079 0x164201ec8ff0502 0x182c01485931c56 0x278c510831d01b2)) (q (w 0x1c240af81591242 0xdcc633867d0e0a 0x2124020c22f05a6 0x5400283eb007a) (w 0x20aa01ec03b11d2 0x15245d8850d06c6 0x1c343d28977003a 0x233c23f8a4d0e16)))) (q (q (q (w 0xec46e82d3007a 0x200ac00b002a 0x2c043803b8016 0x31940084015802a) (w 0x248c16182d7044e 0x306a01ec14f157e 0x7dc4bb80470302 0xbbc5f5895f0dee)) (q (w 0x44418b82e10c32 0xd8c424803d01fa 0x2c46e85050a16 0x7416881f51202) (w 0xf601e88488087 0x16600e82d103ea 0x45c16c82390021 0x85c05187ed03ee))) (q (q (w 0x1864177890912be 0xd641688363062e 0x16407e801d03ea 0xec00280150086) (w 0x10c18d803c8087 0x540b881f505a2 0x7401d800b11ba 0x2c2c2ca88fe807b)) (q (w 0x23a41f5814f0082 0x14016884905a6 0x5401e800b11ba 0x1a54687403d8076) (w 0x1dc40ec818100a2 0x248c35186ad0d6a 0x31a2021c14f02f2 0x3f418b861b05de))))) (q (q (q (q (w 0x193c2ed824b0086 0xb240a78cdf02e2 0x240400280bd06e6 0xf446788490c4e) (w 0x237401688e9002a 0x14600e803b0016 0x14452481430ed1 0xb3c16486fd0676)) (q (w 0x53c05e836f06e6 0x2c46e80051092 0x7d401e88cf1202 0xec1b181ad002a) (w 0x1c3c43e4051803a 0x1cc0a487710cea 0x3ec54983431492 0x144415831b0a1a))) (q (q (w 0x237400a8171000a 0x233c23f89010016 0x1cc2028c03b007a 0x186c188831303fe) (w 0x11fc1b18627067a 0x2c46e802d11d2 0xc9401e88cf0106 0x5401d817100a2)) (q (w 0xc6c02a4059803a 0x237400280591056 0xf446789010016 0xec00a817100a2) (w 0x2c4fe8c24802b 0x152201ec015003a 0x5645098977080a 0x179c384870d02be)))) (q (q (q (w 0x1ea41b98979140e 0x146117847f05a6 0x18ac01680eb0109 0x1fc201ec03d002a) (w 0x10441d40558082 0x5416e805e80b3 0x2c259405b803a 0xb40db405d80c2)) (q (w 0x24404e81f680bf 0x16c02f805c80cf 0x16e00a803d00c2 0x18402d805f11ad) (w 0x16e00a80190016 0xbe00e802f0029 0xc202ec0bd06dd 0xf402d802f06d6))) (q (q (w 0x235c075805e805f 0x5400c800b005e 0xbe00e8312802b 0xc62018c01d062d) (w 0x74091403d803a 0x18600e812a80b7 0xc2a036c01d0265 0x7409f4077803a)) (q (w 0x1f600e830e80f7 0xd82043c01d06c5 0x743924089803a 0x24600e873e811b) (w 0x1d0a04ec01d132d 0x743d7409f803a 0x28e00e811a8143 0x1bf2052c01d1031)))))) (q (q (q (q (q (w 0x7400640ad803a 0x2be00e8854801b 0x255a05fc01d0ebd 0x740a640c1803a) (w 0x33e00e86388197 0x173a068c01d0d41 0x744d340d3803a 0x35e00e8ca081ab)) (q (w 0x2e206cc01d0ee9 0x744d440b9803a 0x37600e879881b7 0x21ba06fc01d129d) (w 0x7400140e3803a 0x39e00e832a8007 0x4da074c01d025d 0x7409340ed803a))) (q (q (w 0x3c600e82dc81df 0x862079c01d05b5 0x7400740f5803a 0x3de00e8214801f) (w 0x1a207dc01d0719 0x187c001401d803a 0x1ffc05c88ce80d3 0x3f602f88708173)) (q (w 0x23ca080c00111b9 0x41e213807f80fe 0xee01d88e9002a 0xea085c01d00fd) (w 0x2e0058101005a 0x29c03f403b8192 0x1a0c52640a7900a 0x20c5358a4c8193)))) (q (q (q (w 0x43e0738c24821b 0x9447641118016 0x201401d800b0032 0x5441f80150222) (w 0x3ae075800a804b 0x3a5c404804d0171 0x214332861f0006 0x6401d80150132)) (q (w 0xe075800b0c56 0x23b411780c9107d 0x20f45bd8838802b 0x210a026c22f0192) (w 0x3ac02688cb021a 0x199430f8e970006 0x2c00c803b004a 0x2e00080fc8007))) (q (q (w 0x96030807b03ed 0x35a01dc0f30319 0xa2c056404d8d82 0x19d42b2804c81d7) (w 0x1bc48786e90cf2 0x29d43b38115020a 0x143424088610436 0x3d401e404d871e)) (q (w 0x364037c1f7007b 0x1ec01e40d981aa 0x3bc037403d83ee 0xf606a803c80df) (w 0x19e203dcd9102e5 0x203206ac3950baa 0x10bc47c404f809e 0x9409a40fd8006))))) (q (q (q (q (w 0x43610f8138820b 0x2314088c00300ad 0x3c4079880c8227 0x23e402980fc8233) (w 0x18c08c40fd8006 0x2fc40c7411b81e6 0x200c07680d305c2 0x46c01e809700a6)) (q (w 0x26742788d5c807b 0x11fc6628e4b19a6 0x14053803d0102 0x1be4387808f0ab2) (w 0x278c3da890f0f7e 0x18bc3de89770f66 0x22d41a4898701fa 0xf608d80df0152))) (q (q (w 0x9e04280271019 0x186c046403d807a 0x67a040c0f301a6 0x27404684cb073e) (w 0x31405d408d896a 0xb6404684230912 0x5bc04080a30112 0x2ac0c9803b03da)) (q (w 0x13340538017119e 0xfb442484b5013a 0x92407980df007a 0xf402783ed013a) (w 0x400bc003096a 0x197c01b84368077 0xb6413080af056e 0x3d4051808703da)))) (q (q (q (w 0x189c079821f01f6 0x30c4b140378156 0x73432780a30472 0x1b40f6815b03ee) (w 0x840c780e900b6 0x37400f80ab006e 0x3c037401f81e6 0x3e07980870182)) (q (w 0xf143b380d51421 0x29fc1de8549022a 0xe3c28681a714f2 0x3a4007402188fe) (w 0x20ac0108106801f 0x3f400f88cf001e 0x2c016803b1202 0x5e00b810100ca))) (q (q (w 0x1efc387804b0001 0x8600b801f8c5e 0x145c1f9877301f1 0xac2a383891906) (w 0x20ac394897701b6 0x2fac03a86f50dee 0x233c23f81711092 0x1fc1708003014a)) (q (w 0x174425380b70c3a 0x23a431380170b12 0x158a01bc0030042 0x5e40ec84210092) (w 0x148428d810303fa 0x24bc48786ab0d72 0x288c19d86f10dee 0x3aa01dc14f05d2))))))) (q (q (q (q (q (q (w 0xdbc1b9803b0592 0x2ecc1ea403b95ae 0x2a7c608810302f2 0x278c48786a712ee) (w 0x1c1c384870d1242 0x38403f803b0e0a 0x142c48849029e 0x23a448081710ab2)) (q (w 0x8400b80fd0202 0x2f401d403d806e 0x151c28289588077 0x12623f8a4908ea) (w 0x279c03d8bc50841 0x1d9c356896b121e 0x1261c780490ee2 0x124669872b02d9))) (q (q (w 0x41c1c785590076 0xdc080803d119e 0x5c07e800511d2 0x356a01bc0211202) (w 0x61462a82cb0e0a 0x236c006403b8a3e 0x315416586a318b6 0x360ab851f0076)) (q (w 0xb4144803b9092 0x840028017006e 0x98416c81ea807b 0x1f403b80970472) (w 0x41400e85010196 0x23cc4c382bf0cc6 0x21c400b8171007a 0xf60108037099a)))) (q (q (q (w 0x15c144803b11e5 0x1334016803d119e 0x1400b8021006e 0x11c1f040178006) (w 0x34c06c82e1063a 0xdcc2338349069a 0x1efc37c870f116a 0x23c06f80a90c5e)) (q (w 0x14c401811b002e 0x109400440218002 0xfb40104009800e 0xde04d80218002) (w 0x8401b80230001 0x35c47b80b28047 0x33fc01983cd07de 0x1c74190860b0c1a))) (q (q (w 0x2efc3368dd30d82 0x301446d80ff0ff6 0x55c011817902fa 0x1be43878005002e) (w 0x1ed448787bf0d5a 0xdc31887b3123a 0x2032010c0030042 0x134250400f801e)) (q (w 0xe3c007882b02aa 0x1423f80271392 0x23fc06388cf11f2 0x8440688e9002e) (w 0x8447481070006 0xbc1298030801f 0x33c474402381de 0x1864011402f8042))))) (q (q (q (q (w 0xf5c6a983770b42 0x8f4159402385aa 0x17840088b73000e 0x2b419b811701ee) (w 0xa2c16182c918ca 0x24041b783731ce6 0xf5c00781ad02e2 0x195432785ef05aa)) (q (w 0x21c01185ed013e 0x8400b88ff11d2 0x6044c18b768023 0x7f45e688db1766) (w 0x24843538977153e 0x4438287090e1a 0x24040028849029e 0xbc01080171392))) (q (q (w 0x3543b34011801e 0x1dc2011c50b1306 0xc60c0852117da 0xc42828c1b0085) (w 0x98c4e64033829e 0xcec018803314fe 0x1e403982c9015a 0x71c13683730516)) (q (w 0xe3c0a7805d017a 0x233c424802308fe 0x23e448080050022 0xbc4e481ad001e) (w 0x42c00180170042 0x1fc56b88488023 0x23fc04580131392 0x4441588e9002e)))) (q (q (q (w 0xc2009c00f0042 0x392017c4030366 0x1dc408480ff0d5a 0x1b6c0178a490686) (w 0xdcc1a9834d0592 0xbe0a7847f06de 0x1dec15780ff1ba5 0x1a9c54f817911b6)) (q (w 0xbc38287091242 0x2dc03f8849029e 0x20ac00b8901000a 0x3c00988cf0022) (w 0x1fa017c02111d2 0xc6c1c78a79082e 0x4c467802f1392 0x5c47f862511f2))) (q (q (w 0x20ac007817111d2 0x3e00180210022 0x37c0f68d9b0119 0x23fc16a80ab0326) (w 0x3b408c853b002e 0x37a008c021101a 0x2d4a009c0210232 0x18245c68db10052)) (q (w 0x13540cc839312b6 0x1e940ee837d126a 0x1aec487891d1426 0x1d9c3b287690ed6) (w 0x338c1dd83b50ee2 0xa623f81610a3e 0xe4c3b48a131bd9 0x21f46ae86750dca)))))) (q (q (q (q (q (w 0x141c287815d02c6 0x13444a48676805f 0x25dc37285470842 0xbc384870d1426) (w 0x58c23f850f0a0e 0xa4424402f82ba 0x20ac47c80051202 0x3c00888cf0026)) (q (w 0x2722008c0030042 0x5c00880138016 0x460078021099a 0x3154351869103f9) (w 0x2124006c51f001a 0x3c00884b50053 0x2722008c021000a 0x3c00b8011005a))) (q (q (w 0x262c00440118042 0x38c07682d50156 0xc602b88ce8013 0x5c47f880d0012) (w 0x44479800f099a 0x327a004c0030042 0x25c01a89bd033e 0xafc012823d07b6)) (q (w 0x23cc00b88ff05aa 0x8400481710022 0x3c26680310006 0xc010801111e6) (w 0x3c26680170026 0x3c461240098042 0x3e06680098012 0x2405f80050051)))) (q (q (q (w 0x6417940118006 0x40403488008027 0x1994179863a802f 0x2400180190c3e) (w 0x965d280088043 0x233c07380130c81 0x4e00480030ffe 0x2122014c6270116)) (q (w 0x2416988ff001e 0x28fc1c48c488063 0x183430b84db0142 0x206c5e085a70c16) (w 0x24744878227045a 0x1c143838b0b1242 0x16240b0851f06e6 0xf4c2f688490012))) (q (q (w 0x23422580310c4a 0xc00488f905a6 0xc608780850132 0x64404800f0fe1) (w 0x2141698031101a 0x4a014c0290012 0x9401488cf0c3e 0xc0a080be8027)) (q (w 0x9400840298012 0x6401488428023 0x4c05f800d0022 0x360018009000a) (w 0x44e4800500b1 0x20ea008c0090026 0x44e48011001e 0x3e00482d30026))))) (q (q (q (q (w 0x2441738aff1b7d 0xc3318275020a 0x22a407680628023 0x3c001866307da) (w 0x1dc5c2804e8027 0x198c4c388a901da 0x2e400d80850006 0x3c00b800f0026)) (q (w 0x23cc00c8014801f 0x24012800f001a 0xf6c033806a801b 0x7ac0b5823f0186) (w 0x18428080cb05ea 0x198c00e81050022 0xc004801b057e 0x261a008c171003e))) (q (q (w 0x445c289c300ee 0x2dc1f681128023 0x3c0088021119e 0x32441d400d801a) (w 0x3400089c9045e 0x9a006c009001e 0xbc62b400f804a 0x11fc5b8803f0f12)) (q (w 0xbc57740118012 0x4e004847f05a6 0x1ea458582290521 0x4c1dd800905a6) (w 0x46008834d06a6 0x340538569001d 0x641798aa0801f 0x341f5800f0027)))) (q (q (q (w 0x2fa007c0090006 0x2401288f30162 0xd1c46f40178006 0x6e0048003017e) (w 0x23d456d8011104d 0xdfc5bd815711da 0x344001800905a6 0x5c00c82f30036)) (q (w 0x341f58005001e 0x1fa007c0030012 0x460048003017e 0xfac00780130201) (w 0x3e0018009001a 0x3c00680b70221 0xfac01040138202 0x36009800f001a))) (q (q (w 0x8fc051400f896a 0x96432a864f0b4e 0x4340fb80390c2e 0x7343138c09016a) (w 0x1c000897d1d46 0x3c14083d718c2 0x2fcc04a80708027 0x7ec3c285e50a2e)) (q (w 0xac0aa80130fda 0x31847518007039a 0x25f414087a512ee 0x23fc385870d07ae) (w 0x203445f804106e6 0x416988e9119e 0x4424800f0012 0x44798011001e))))))))) (q (q (q (w 0x1e006802d001e 0x141450989770089 0x8c57787090e1a 0xb4c1c7837300a2) (w 0x46004800d08fe 0x23e445f89011092 0x23cc001800f0002 0xb400780070002)) (q (w 0x2a000c427001a 0x6000800d001e 0x1544044007821e 0x242668019017e) (w 0x54402400b8006 0x400480190016 0x1fc2005c007000a 0x2fc403880b0022))) (q (q (w 0x2400184cd000a 0x2ebc2fa8be2800b 0x243c4f18a53132a 0x93c36686cb0da6) (w 0x23b41698083045e 0x3400488eb100a 0x2c00c80050006 0x40498001000e)) (w 0x6800100be 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h52 h56 h58 h59 h62 h64 h79 h108 h110 h122 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3929,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,Z1851,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z160,Z4023,Z160,Z160⟩,(R u85 Z1068 85),Z2029,Z3339⟩,⟨⟨Z462,Z4156,Z462,Z462⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),Z3604⟩,⟨Z592,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122),Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121)⟩,⟨⟨Z182,Z4047,Z182,Z182⟩,(R u85 Z1112 85),(R u57 Z2074 57),Z3417⟩,⟨Z486,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2391,Z3651⟩,⟨Z663,Z1750,Z2643,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3973 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z983 u91 91),(R u101 Z1934 101),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z324 u5 5),Z4098,(R Z324 u5 5),(R Z324 u5 5)⟩,(R u85 Z1171 85),Z2152,Z3495⟩,⟨Z506,(R u85 Z1478 85),(R (R Z2457 u16 16) u44 44),Z3713⟩,⟨(R Z695 u16 16),Z1773,(R Z2696 u120 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1036,(R u101 Z1988 101),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,Z1235,Z2215,Z3525⟩,⟨(R u27 Z531 27),(R u126 Z1544 126),Z2541,Z3756⟩,⟨(R (R Z749 u16 16) u31 31),Z1810,(R u126 Z2799 126),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3933,(R u1 Z11 1),(R u1 Z11 1)⟩,Z899,Z1867,(R u57 Z2926 57)⟩,⟨⟨Z164,Z4027,Z164,Z164⟩,(R u21 Z1077 21),Z2044,Z3352⟩,⟨Z470,Z1325,Z2336,Z3616⟩,⟨Z612,Z1712,Z2594,Z3791⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z941 27),(R u101 Z1894 101),(R u121 Z3039 121)⟩,⟨⟨Z186,Z4082,Z186,Z186⟩,(R u21 Z1132 21),(R u121 Z2096 121),Z3436⟩,⟨Z492,Z1435,(R Z2408 u63 63),Z3656⟩,⟨(R Z669 u69 69),Z1754,Z2675,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3978 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z995,(R Z1957 u110 110),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2168 u110 110) u122 122),Z3506⟩,⟨(R u27 Z515 27),Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3719⟩,⟨Z705,Z1785,(R u37 (R u21 Z2719 21) 37),Z3872⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4001,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1040,(R u101 Z2000 101),Z3317⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2220 u108 108),Z3568⟩,⟨(R (R Z559 u79 79) u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2560,Z3760⟩,⟨Z821,Z1817,(R u56 Z2813 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,(R u37 Z1873 37),(R u121 Z2936 121)⟩,⟨⟨Z174,Z4037,Z174,Z174⟩,(R u21 Z1083 21),Z2052,Z3384⟩,⟨Z474,(R Z1336 u122 122),Z2347,Z3620⟩,⟨(R Z616 u108 108),Z1727,(R (R Z2616 u52 52) u59 59),Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3963 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,Z946,Z1905,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z284,Z4086,Z284,Z284⟩,(R u85 Z1156 85),(R u121 Z2109 121),Z3449⟩,⟨Z498,(R (R Z1442 u91 91) u96 96),(R u127 Z2414 127),Z3663⟩,⟨Z678,Z1758,Z2682,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1961 37),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R Z378 u16 16),Z4114,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1199 32),Z2188,Z3512⟩,⟨Z519,(R u32 Z1512 32),(R Z2485 u110 110),Z3745⟩,⟨(R Z721 u110 110),Z1796,(R u101 (R u85 Z2745 85) 101),Z3896⟩⟩,⟨⟨⟨Z149,Z4007,Z149,Z149⟩,(R u21 Z1048 21),(R u56 Z2017 56),Z3322⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3574⟩,⟨Z565,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2566 u58 58),Z3764⟩,⟨(R u21 (R u1 Z842 1) 21),Z1825,(R u127 Z2852 127),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,(R u37 Z1879 37),(R u121 Z2943 121)⟩,⟨⟨Z178,Z4041,Z178,Z178⟩,(R u85 Z1108 85),(R Z2061 u120 120),Z3399⟩,⟨Z479,(R Z1340 u122 122),Z2383,Z3639⟩,⟨Z621,Z1734,Z2626,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3969 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,(R u37 Z1910 37),Z3096⟩,⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),(R (R Z2138 u44 44) u58 58),Z3465⟩,⟨Z502,(R u21 Z1452 21),(R Z2430 u79 79),Z3670⟩,⟨Z690,Z1765,Z2689,Z3861⟩⟩,⟨⟨⟨Z113,Z3993,Z113,Z113⟩,Z1029,(R u37 Z1972 37),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,Z1214,(R (R Z2195 u44 44) u59 59),Z3519⟩,⟨(R u27 Z524 27),Z1532,(R u57 Z2490 57),Z3752⟩,⟨(R (R Z745 u16 16) u31 31),Z1800,(R Z2778 u62 62),Z3900⟩⟩,⟨⟨⟨Z156,Z4017,Z156,Z156⟩,(R u85 Z1061 85),Z2024,Z3328⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1296,(R u37 Z2287 37),Z3579⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2580,Z3776⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1843 u44 44) u52 52),(R u56 Z2869 56),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3930,(R u1 Z5 1),(R u1 Z5 1)⟩,Z896,Z1854,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z161,Z4024,Z161,Z161⟩,(R u85 Z1069 85),(R u56 Z2030 56),Z3341⟩,⟨⟨Z463,Z4157,Z463,Z463⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2325 u110 110) u125 125),Z3613⟩,⟨Z594,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3786⟩⟩,⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z930,(R u101 Z1889 101),(R u121 Z3028 121)⟩,⟨⟨Z183,Z4079,Z183,Z183⟩,Z1128,(R u57 Z2076 57),Z3432⟩,⟨Z488,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2395,Z3652⟩,⟨(R (R Z665 u69 69) u79 79),Z1751,Z2644,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z988 u91 91),(R u101 Z1937 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z332,Z4103,Z332,Z332⟩,Z1182,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3496⟩,⟨Z507,(R u85 Z1481 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3715⟩,⟨Z698,Z1774,(R Z2699 u120 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,(R u101 Z1995 101),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u57 (R u27 Z1239 27) 57),(R Z2217 u108 108),Z3563⟩,⟨(R u27 Z532 27),(R u126 Z1545 126),Z2547,Z3757⟩,⟨Z814,Z1811,(R Z2802 u120 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3934,(R u1 Z16 1),(R u1 Z16 1)⟩,Z901,(R Z1868 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z167,Z4028,Z167,Z167⟩,(R u21 Z1078 21),Z2046,Z3357⟩,⟨Z471,Z1326,Z2340,Z3617⟩,⟨(R Z613 u108 108),Z1723,Z2607,Z3792⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,(R u101 Z1895 101),Z3052⟩,⟨⟨Z187,Z4083,Z187,Z187⟩,(R u21 Z1133 21),(R u121 Z2100 121),Z3437⟩,⟨Z495,Z1436,Z2409,Z3658⟩,⟨(R (R Z670 u69 69) u79 79),Z1755,Z2676,Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3981,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1011 u28 28) u52 52),Z1958,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z359,Z4107,Z359,Z359⟩,(R u32 Z1193 32),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3508⟩,⟨Z516,(R u32 Z1501 32),(R (R Z2482 u108 108) u110 110),Z3721⟩,⟨Z709,Z1787,(R u37 (R u21 Z2720 21) 37),Z3875⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,Z1041,Z2009,Z3318⟩,⟨⟨(R u1 Z417 1),Z4133,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2221 u108 108),Z3569⟩,⟨(R (R Z561 u79 79) u91 91),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R (R Z2562 u52 52) u58 58),Z3761⟩,⟨(R (R Z824 u79 79) u96 96),Z1818,(R Z2832 u63 63),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,(R u37 Z1875 37),(R u121 Z2937 121)⟩,⟨⟨Z175,Z4038,Z175,Z175⟩,(R u21 Z1085 21),Z2055,Z3388⟩,⟨Z475,(R Z1337 u122 122),(R Z2353 u62 62),Z3632⟩,⟨(R Z617 u108 108),Z1728,(R (R Z2618 u52 52) u59 59),Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3964 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z954 27),(R u37 Z1906 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z287,Z4087,Z287,Z287⟩,(R u85 Z1157 85),Z2112,Z3458⟩,⟨Z499,(R (R Z1443 u91 91) u96 96),(R u127 Z2416 127),Z3665⟩,⟨Z681,Z1760,Z2683,Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3989,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1017,(R u37 Z1962 37),(R u127 Z3242 127)⟩,⟨⟨(R Z379 u16 16),Z4115,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2191 u44 44) u59 59),Z3514⟩,⟨(R u27 Z520 27),(R u32 Z1514 32),(R Z2486 u108 108),Z3746⟩,⟨(R Z722 u110 110),Z1797,Z2753,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z150,Z4008,Z150,Z150⟩,(R u21 Z1057 21),(R u56 Z2019 56),Z3323⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1282 u91 91),(R u37 Z2281 37),Z3575⟩,⟨Z567,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3773⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1839 u44 44) u52 52),(R Z2855 u120 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,(R u37 Z1880 37),(R u121 Z2944 121)⟩,⟨⟨Z179,Z4042,Z179,Z179⟩,(R u85 Z1109 85),Z2064,Z3408⟩,⟨Z480,(R u27 Z1355 27),Z2386,Z3641⟩,⟨(R Z643 u5 5),Z1735,Z2630,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3970 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u37 Z1911 37),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4091,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1168 85),(R (R Z2140 u44 44) u58 58),Z3467⟩,⟨Z503,(R u21 Z1455 21),Z2435,Z3707⟩,⟨Z691,Z1770,Z2693,Z3862⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1030,(R u101 Z1985 101),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,Z1220,(R Z2196 u59 59),Z3521⟩,⟨Z525,(R u126 Z1533 126),Z2511,Z3753⟩,⟨(R Z746 u16 16),Z1801,(R u126 Z2796 126),Z3901⟩⟩,⟨⟨⟨Z157,Z4020,Z157,Z157⟩,(R u85 Z1062 85),(R u56 Z2025 56),Z3331⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,Z1305,(R u37 Z2290 37),Z3599⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2583,Z3780⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1844 u44 44) u52 52),(R u56 Z2875 56),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3931,(R u1 Z7 1),(R u1 Z7 1)⟩,Z897,(R Z1865 u108 108),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z162,Z4025,Z162,Z162⟩,(R u85 Z1073 85),(R u56 Z2031 56),Z3345⟩,⟨Z466,Z1315,Z2330,Z3614⟩,⟨Z597,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3953,(R u1 Z36 1),(R u1 Z36 1)⟩,Z932,(R u101 Z1890 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z184,Z4080,Z184,Z184⟩,Z1129,(R u57 Z2080 57),Z3433⟩,⟨Z489,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2400,Z3653⟩,⟨(R (R Z666 u69 69) u79 79),Z1752,Z2645,Z3829⟩⟩,⟨⟨⟨Z87,(R Z3975 u79 79),Z87,Z87⟩,Z989,(R u101 Z1938 101),(R (R Z3129 u62 62) u63 63)⟩,⟨⟨Z336,Z4104,Z336,Z336⟩,(R u32 Z1187 32),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3500⟩,⟨Z512,(R u85 Z1487 85),(R (R Z2459 u16 16) u64 64),Z3716⟩,⟨Z699,Z1775,(R u37 (R u21 Z2710 21) 37),Z3870⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R u101 Z1996 101),(R u127 Z3296 127)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,(R u57 Z1242 57),(R Z2218 u108 108),Z3564⟩,⟨Z542,(R u126 Z1546 126),Z2548,Z3758⟩,⟨Z816,Z1813,Z2806,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3937,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R Z1869 u108 108),(R u57 Z2928 57)⟩,⟨⟨Z172,Z4031,Z172,Z172⟩,(R u21 Z1080 21),Z2048,Z3359⟩,⟨Z472,Z1328,Z2342,Z3618⟩,⟨(R Z614 u108 108),Z1724,Z2613,Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3961 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z944 27),(R u101 Z1898 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z190,Z4084,Z190,Z190⟩,(R u21 Z1141 21),(R u121 Z2102 121),Z3439⟩,⟨Z496,Z1440,(R u127 Z2411 127),Z3660⟩,⟨Z671,Z1756,Z2677,Z3833⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1959 37),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z363,Z4108,Z363,Z363⟩,(R u32 Z1196 32),Z2170,Z3509⟩,⟨Z517,(R u32 Z1503 32),(R (R Z2483 u108 108) u110 110),Z3722⟩,⟨(R Z719 u110 110),Z1788,(R u101 (R u85 Z2736 85) 101),Z3881⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,(R u21 Z1044 21),Z2011,Z3319⟩,⟨⟨Z429,Z4134,Z429,Z429⟩,(R u121 Z1268 121),Z2222,Z3570⟩,⟨(R (R Z563 u79 79) u91 91),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3762⟩,⟨(R (R Z827 u79 79) u96 96),Z1819,(R u127 Z2849 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,(R u37 Z1876 37),(R u121 Z2938 121)⟩,⟨⟨Z176,Z4039,Z176,Z176⟩,(R u85 Z1106 85),(R Z2058 u120 120),Z3390⟩,⟨Z477,(R Z1338 u122 122),(R Z2354 u62 62),Z3633⟩,⟨Z618,Z1729,(R (R Z2619 u52 52) u59 59),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3967 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z956 27),(R u37 Z1907 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z288,Z4088,Z288,Z288⟩,(R u85 Z1159 85),Z2117,Z3460⟩,⟨Z500,(R (R Z1445 u91 91) u96 96),(R u127 Z2420 127),Z3666⟩,⟨Z688,Z1761,Z2687,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1019,(R u37 Z1969 37),(R u127 Z3245 127)⟩,⟨⟨Z388,Z4116,Z388,Z388⟩,(R u56 Z1201 56),(R (R Z2193 u44 44) u59 59),Z3515⟩,⟨Z521,Z1517,(R (R Z2487 u108 108) u110 110),Z3747⟩,⟨(R Z723 u110 110),Z1798,(R u56 Z2765 56),Z3898⟩⟩,⟨⟨⟨Z151,Z4011,Z151,Z151⟩,(R u21 (R Z1059 u5 5) 21),Z2022,Z3325⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R u37 Z2284 37),Z3577⟩,⟨(R (R Z586 u16 16) u28 28),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2568,Z3774⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1841 u52 52),(R u56 Z2862 56),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,(R u37 Z1882 37),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z180,Z4043,Z180,Z180⟩,(R u85 Z1110 85),(R u57 Z2067 57),Z3412⟩,⟨Z481,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2387,Z3644⟩,⟨Z651,Z1737,Z2641,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3971 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R u37 Z1913 37),(R Z3100 u122 122)⟩,⟨⟨Z300,Z4092,Z300,Z300⟩,(R u85 Z1169 85),(R (R Z2141 u44 44) u58 58),Z3488⟩,⟨Z504,(R u21 Z1456 21),Z2437,Z3708⟩,⟨(R Z692 u16 16),Z1771,(R Z2694 u120 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1031,(R u101 Z1986 101),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z402,Z4121,Z402,Z402⟩,(R (R Z1230 u96 96) u120 120),Z2207,Z3522⟩,⟨(R u27 Z528 27),(R u126 Z1536 126),(R u121 Z2516 121),Z3754⟩,⟨(R (R Z747 u16 16) u31 31),Z1808,(R u126 Z2797 126),Z3904⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,(R u85 Z1065 85),Z2026,Z3333⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2291 37),Z3602⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2586,Z3782⟩,⟨(R u85 (R u65 Z875 65) 85),Z1845,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3932,(R u1 Z9 1),(R u1 Z9 1)⟩,Z898,(R Z1866 u108 108),(R u57 Z2923 57)⟩,⟨⟨Z163,Z4026,Z163,Z163⟩,(R u85 (R Z1075 u69 69) 85),Z2042,Z3351⟩,⟨Z469,Z1317,Z2333,Z3615⟩,⟨Z603,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122),Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,(R u101 Z1891 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z185,Z4081,Z185,Z185⟩,(R u21 Z1130 21),(R u121 Z2093 121),Z3434⟩,⟨Z491,Z1434,(R Z2406 u63 63),Z3654⟩,⟨(R (R Z668 u69 69) u79 79),Z1753,Z2646,Z3830⟩⟩,⟨⟨⟨Z88,(R Z3976 u79 79),Z88,Z88⟩,Z992,(R u101 Z1941 101),(R u126 Z3199 126)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4105,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1190 32),(R (R Z2167 u108 108) u122 122),Z3505⟩,⟨Z513,(R u85 Z1490 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3718⟩,⟨Z700,Z1782,(R u37 (R u21 Z2716 21) 37),Z3871⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,(R u101 Z1998 101),(R u126 Z3302 126)⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),(R Z2219 u108 108),Z3566⟩,⟨Z547,(R Z1547 u96 96),Z2551,Z3759⟩,⟨Z818,Z1814,(R u56 Z2812 56),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3940 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,(R Z1870 u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z173,Z4036,Z173,Z173⟩,(R u21 Z1081 21),Z2050,Z3378⟩,⟨Z473,Z1331,Z2344,Z3619⟩,⟨(R Z615 u108 108),Z1726,(R (R Z2615 u52 52) u59 59),Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3962 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z945 27),(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4085,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),(R u121 Z2106 121),Z3447⟩,⟨Z497,(R (R Z1441 u91 91) u96 96),Z2413,Z3661⟩,⟨Z677,Z1757,Z2681,Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1960 37),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R Z377 u16 16),Z4111,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u56 (R u32 Z1197 32) 56),Z2181,Z3510⟩,⟨(R u27 Z518 27),(R u32 Z1511 32),(R (R Z2484 u108 108) u110 110),Z3724⟩,⟨(R Z720 u110 110),Z1791,(R u101 (R u85 Z2742 85) 101),Z3895⟩⟩,⟨⟨⟨Z148,Z4004,Z148,Z148⟩,(R u21 Z1046 21),Z2016,Z3321⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),Z2276,Z3572⟩,⟨(R (R Z564 u79 79) u91 91),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,(R u127 Z2850 127),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R u37 Z1878 37),(R u121 Z2942 121)⟩,⟨⟨Z177,Z4040,Z177,Z177⟩,(R u85 Z1107 85),(R Z2060 u120 120),Z3395⟩,⟨Z478,(R Z1339 u122 122),Z2382,Z3635⟩,⟨Z619,Z1732,Z2625,Z3822⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3968 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z959,(R u37 Z1908 37),Z3085⟩,⟨⟨Z291,Z4089,Z291,Z291⟩,(R u85 Z1166 85),Z2135,Z3463⟩,⟨Z501,Z1447,(R u127 Z2425 127),Z3668⟩,⟨Z689,Z1763,Z2688,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1026,(R u37 Z1970 37),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z399,Z4117,Z399,Z399⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2194 u44 44) u59 59),Z3517⟩,⟨(R u27 Z522 27),(R Z1525 u62 62),Z2488,Z3749⟩,⟨Z742,Z1799,(R u56 Z2766 56),Z3899⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,(R u85 Z1060 85),(R u56 Z2023 56),Z3327⟩,⟨⟨(R u65 Z449 65),Z4142,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1294,(R u37 Z2285 37),Z3578⟩,⟨(R (R Z587 u16 16) u44 44),Z1659,Z2579,Z3775⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1842 u44 44) u52 52),(R u56 Z2863 56),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,(R u37 Z1885 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z181,Z4044,Z181,Z181⟩,(R u85 Z1111 85),(R u57 Z2070 57),Z3415⟩,⟨Z484,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2389,Z3645⟩,⟨Z654,Z1749,Z2642,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3972 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,(R u101 Z1932 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z323 u5 5),Z4097,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),Z3489⟩,⟨Z505,(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3712⟩,⟨(R Z693 u16 16),Z1772,(R Z2695 u120 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1033,(R u101 Z1987 101),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R (R Z1232 u96 96) u120 120),Z2214,Z3524⟩,⟨(R u27 Z529 27),Z1543,Z2537,Z3755⟩,⟨(R (R Z748 u16 16) u31 31),Z1809,Z2798,Z3905⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,(R u85 Z1066 85),(R u56 Z2028 56),Z3337⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),Z3603⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122),Z3783⟩,⟨Z883,Z1850,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
