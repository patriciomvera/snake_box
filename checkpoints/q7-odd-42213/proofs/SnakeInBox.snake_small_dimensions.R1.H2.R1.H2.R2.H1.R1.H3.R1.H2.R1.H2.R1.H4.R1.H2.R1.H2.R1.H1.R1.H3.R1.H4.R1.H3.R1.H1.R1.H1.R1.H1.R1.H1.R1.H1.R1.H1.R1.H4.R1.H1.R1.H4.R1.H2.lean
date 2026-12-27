import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2752872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653278580836) (lf 57349) (lf 57349)) (lf 1433763) (lf 1008927827197264028) (lf 3522871)) (node (lf 11342520455) (lf 565315) (lf 1892455) (lf 3539303)) (node (lf 17044108140563) (lf 1794255) (lf 1007699) (lf 123155503644696)) (node (lf 303139) (lf 14430134419) (lf 3162371) (lf 13087604776))) (node (node (lf 873787397950718084) (lf 11879702671) (lf 52232641437727) (lf 3342663)) (node (lf 25840603750407) (lf 15369674949) (lf 15638257893) (lf 3424633)) (node (lf 83573018345606) (lf 15906480325) (lf 1126035161941164210) (lf 15033663584)) (node (lf 125906229502117) (lf 120960574849172) (lf 3178761) (lf 15436513382))) (node (node (lf 13221798021) (lf 97318457409704) (lf 1585320401457348688) (lf 3359063)) (node (lf 10134659219) (lf 15503777927) (lf 1958123) (lf 3408255)) (node (lf 720660063086346376) (lf 14966972615) (lf 1153058410315186360) (lf 15301640222)) (node (lf 88859811084653856798556166) (lf 6376104027) (lf 3244315) (lf 1925187))) (node (node (lf 11208351879) (lf 170427658059798) (lf 106993846205060452603936802) (lf 3473761)) (node (lf 99516071190675) (lf 127556637982856) (lf 69826438291535) (lf 125353990062096)) (node (lf 720662262378037388) (lf 15101206733) (lf 1720444884832075870) (lf 14362632278)) (node (lf 101716168335497) (lf 53332555817045) (lf 3408169) (lf 125358687682646)))) (node (node (node (node (lf 548871) (lf 139653412798566) (lf 548871) (lf 548871)) (lf 1925307) (lf 69825498701915) (lf 3440961)) (node (lf 10268778629) (lf 1614019) (lf 1612345298024710182) (lf 3408241)) (node (lf 2080579607) (lf 1679437) (lf 679987) (lf 15771828248)) (node (lf 1351843) (lf 51132995510293) (lf 3252619) (lf 125355600674856))) (node (node (lf 4630585349) (lf 16040452263) (lf 105785658223678075989245982) (lf 3260747)) (node (lf 113261375774854) (lf 125908377182341) (lf 15638257833) (lf 3539321)) (node (lf 1253401) (lf 1695823) (lf 17114783975) (lf 1925276)) (node (lf 8412490009117514285188) (lf 1540282755446358038) (lf 3522835) (lf 17047126142))) (node (node (lf 1543577607) (lf 12148170899) (lf 141302345490641) (lf 3490135)) (node (lf 10403111059) (lf 8486466157489704943750) (lf 893029) (lf 3539327)) (node (lf 828750302635262088) (lf 8781650092566125265038) (lf 2056315) (lf 16643981342)) (node (lf 783718705347707014) (lf 104576584825608357357961242) (lf 3359007) (lf 16644595832))) (node (node (lf 7305658333200028598407) (lf 136901614280857) (lf 59930162520101) (lf 3342691)) (node (lf 117110136283283) (lf 745549) (lf 140203773452463) (lf 136349106503696)) (node (lf 990879889489035404) (lf 1008921229322190992) (lf 141304358985967) (lf 15302156388)) (node (lf 128105521225897) (lf 6510321749) (lf 3522857) (lf 136353804124246)))) (node (node (node (node (lf 1204357) (lf 17047576702) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 53332690001951) (lf 3547567)) (node (lf 11342585993) (lf 1613893) (lf 131407143297191) (lf 3506545)) (node (lf 5838675991) (lf 6241755205) (lf 2023635) (lf 1277987)) (node (lf 1351717) (lf 1531274456545656852) (lf 3326211) (lf 136350717116456))) (node (node (lf 9463472261) (lf 3288719401) (lf 140202833862871) (lf 3211601)) (node (lf 114910844690577) (lf 56630687883271) (lf 16712016041) (lf 3391869)) (node (lf 1261021641035644936) (lf 6375989319) (lf 3080313) (lf 1335326)) (node (lf 25841275035655) (lf 135804653068439) (lf 3293461) (lf 14362894422))) (node (node (lf 4764917767) (lf 101167217918116) (lf 141302345375905) (lf 3211615)) (node (lf 14161240211) (lf 15638077639) (lf 130307497500845) (lf 10939924496)) (node (lf 102814874558611) (lf 5436465169) (lf 17114816731) (lf 1474595)) (node (lf 26940786663461) (lf 14832853147) (lf 3227941) (lf 123159530176596))) (node (node (lf 22541666164741) (lf 136351858360472) (lf 13134568224772871192612) (lf 3457381)) (node (lf 99516071190661) (lf 745539) (lf 1144045712696787118) (lf 10200834072)) (node (lf 1288081172555022350) (lf 5704933395) (lf 9445881521099734106334) (lf 1335403)) (node (lf 8560118005452542083208) (lf 123709890978005) (lf 3260715) (lf 15033262176)))) (node (node (node (lf 1335431) (lf 3288719375) (lf 69825364451415) (lf 3162439)) (node (lf 95118293082253) (lf 11953940561512599404548) (lf 9076843046387410583718) (lf 3424627)) (node (lf 5838725143) (lf 14832771277) (lf 2056371) (lf 1278019)) (node (lf 125905692598437) (lf 120960574963908) (lf 3514795) (lf 14228553812))) (node (node (lf 11074117765) (lf 3288670225) (lf 1144037465621479630) (lf 3424597)) (node (lf 7674638256168252833928) (lf 15503843527) (lf 909419) (lf 3506557)) (node (lf 101715094462613) (lf 6375989263) (lf 3080313) (lf 1597470)) (node (lf 56627600613383) (lf 1108003719927611542) (lf 3424537) (lf 15302418532))) (node (node (lf 10134560903) (lf 101167217803412) (lf 1153045214564843680) (lf 3342687)) (node (lf 46730922074117) (lf 15638077577) (lf 7449927759) (lf 13087408144)) (node (lf 119859250954395) (lf 12396644407632502292496) (lf 1007725) (lf 1597603)) (node (lf 1333091880732508168) (lf 14698569883) (lf 3227943) (lf 15772319828))) (node (node (lf 84122371432583) (lf 1126004372998078618) (lf 1062977070778040484) (lf 3408231)) (node (lf 117108525670533) (lf 1679555) (lf 202317522370608) (lf 10201096216)) (node (lf 123705863905425) (lf 14430150867) (lf 141304358969569) (lf 17046683683)) (node (lf 1433773) (lf 123709890928797) (lf 3408183) (lf 126459138850916))))) (node (node (node (node (node (lf 155653) (lf 15435915366) (lf 155653) (lf 155653)) (lf 1532079) (lf 995415378645057692) (lf 3350935)) (node (lf 84122371432581) (lf 581699) (lf 61029808136231) (lf 3285391)) (node (lf 1677910035) (lf 1794243) (lf 1007667) (lf 125354526933016)) (node (lf 319523) (lf 14698569875) (lf 3187075) (lf 116559507521576))) (node (node (lf 1089541) (lf 16040468655) (lf 69825364418591) (lf 3162443)) (node (lf 9961593105863934074886) (lf 14295801989) (lf 128108608659625) (lf 3449251)) (node (lf 117657945956498) (lf 13758931085) (lf 17114800375) (lf 15302099044)) (node (lf 125905692565637) (lf 1761367) (lf 3227913) (lf 1474667))) (node (node (lf 7231862348606289805445) (lf 1466419) (lf 193520556818512) (lf 3408215)) (node (lf 10403094675) (lf 127008023109831) (lf 1925347) (lf 3441023)) (node (lf 828750302635278484) (lf 16040714439) (lf 140754200477880) (lf 15435874334)) (node (lf 127005338443943) (lf 6241869907) (lf 3277083) (lf 1597547))) (node (node (lf 11208417415) (lf 20804059158) (lf 15504023779) (lf 3490145)) (node (lf 117108257235091) (lf 127557309087880) (lf 69826438291503) (lf 126453501706256)) (node (lf 8117288054694580748428) (lf 14027432081) (lf 210015244730478) (lf 15033172003)) (node (lf 101716168319113) (lf 6510321755) (lf 3424553) (lf 126458199326806)))) (node (node (node (node (lf 548883) (lf 16643981419) (lf 548883) (lf 548883)) (lf 1053944579064430754) (lf 53332690034719) (lf 3473729)) (node (lf 11342520453) (lf 1630403) (lf 13208364209366475784230) (lf 3441009)) (node (lf 47830836387863) (lf 5436448837) (lf 1666398938913718322) (lf 136349643374616)) (node (lf 1368227) (lf 1531274456545771588) (lf 3260675) (lf 126455112319016))) (node (node (lf 2483200005) (lf 16040583343) (lf 123710025195735) (lf 3293515)) (node (lf 26939175854089) (lf 8412670172895966150788) (lf 16712016101) (lf 3187075)) (node (lf 1261021641035644936) (lf 5436465223) (lf 17114783959) (lf 16644276344)) (node (lf 8412526037914533249156) (lf 1540278906820018198) (lf 3178773) (lf 14227767363))) (node (node (lf 2617319431) (lf 837768498751226002) (lf 141302345490593) (lf 3539287)) (node (lf 12013723795) (lf 14027382981) (lf 7315693645) (lf 83572547584016)) (node (lf 1269787) (lf 1712209) (lf 1040507) (lf 17046683678)) (node (lf 1035923583082487970) (lf 14967087323) (lf 3490079) (lf 17046683715))) (node (node (lf 1122313) (lf 136901614182553) (lf 1603340847750594628) (lf 3375461)) (node (lf 86321931657349) (lf 647235) (lf 140203773255855) (lf 139647641436176)) (node (lf 1288046537603203086) (lf 1728595) (lf 141304358953199) (lf 15435874339)) (node (lf 6789194545579406164104) (lf 6510321741) (lf 3162411) (lf 139652339056726)))) (node (node (node (node (lf 1335429) (lf 139654620758136) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 69825498701903) (lf 3227973)) (node (lf 11342651529) (lf 55531042086981) (lf 9076870068535266394310) (lf 3539313)) (node (lf 2080563219) (lf 7315497029) (lf 2023603) (lf 1335452)) (node (lf 55528088969221) (lf 121510330785989) (lf 3350935) (lf 139649252048936))) (node (node (lf 10000343173) (lf 3288719401) (lf 140202833862863) (lf 3277139)) (node (lf 7674566190327676371080) (lf 12027664488512300269574) (lf 1117020816129425576) (lf 3416479)) (node (lf 153933305790472) (lf 7449731143) (lf 3080313) (lf 11274616862)) (node (lf 56628003282983) (lf 1108007568553951430) (lf 3326229) (lf 15033172035))) (node (node (lf 4765048839) (lf 101167217918100) (lf 1153045214564942032) (lf 3244383)) (node (lf 7748434236364146507923) (lf 14027382921) (lf 130307833036972) (lf 92368640737296)) (node (lf 120407060603027) (lf 6510223437) (lf 17114816699) (lf 1474723)) (node (lf 10920688686960707141640) (lf 14967070931) (lf 3309861) (lf 125358553464916))) (node (node (lf 22541666230281) (lf 12819325083) (lf 1603340847750348836) (lf 3506533)) (node (lf 117108257235077) (lf 876635) (lf 7449976881) (lf 10939990040)) (node (lf 88521223381137) (lf 6107619411) (lf 9445881521099734106302) (lf 1925283)) (node (lf 8560118009301034123400) (lf 123709890977949) (lf 3309867) (lf 15772418144)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 52232909938719) (lf 3211591)) (node (lf 112710479126669) (lf 14295867589) (lf 9076870068535266164902) (lf 3252619)) (node (lf 5838659591) (lf 15906513101) (lf 1859795) (lf 1597596)) (node (lf 99517145063557) (lf 120960574963860) (lf 3547567) (lf 14362771542))) (node (node (lf 13221601413) (lf 401449) (lf 1843297) (lf 3473749)) (node (lf 1812111379) (lf 13893165191) (lf 876643) (lf 3539325)) (node (lf 101715631349911) (lf 14027448519) (lf 136905775456441) (lf 14227767326)) (node (lf 3154436103) (lf 1108007568553853078) (lf 3473689) (lf 15435874371))) (node (node (lf 11208302727) (lf 3422871575) (lf 1153045214430625952) (lf 3375457)) (node (lf 1243006692703223812) (lf 127557309087940) (lf 7449927727) (lf 116557896908816)) (node (lf 119859250946194) (lf 15101206735) (lf 893021) (lf 14227767331)) (node (lf 1333091880732491784) (lf 16846119067) (lf 3309863) (lf 136353669906516))) (node (node (lf 9731907719) (lf 12819316910) (lf 1044961022799544484) (lf 3424615)) (node (lf 117110136348821) (lf 1794253) (lf 202317522141232) (lf 13087473688)) (node (lf 88521156264080) (lf 14698586323) (lf 17249059064) (lf 17046986878)) (node (lf 1417379) (lf 123709890863261) (lf 3424567) (lf 15301697636))))) (node (node (node (node (node (lf 548869) (lf 15772467302) (lf 548869) (lf 548869)) (lf 1925295) (lf 1826911) (lf 3375425)) (node (lf 9731907717) (lf 680003) (lf 1612349146651181126) (lf 3342703)) (node (lf 47830433718291) (lf 1925339) (lf 811091) (lf 126454038577176)) (node (lf 417827) (lf 8043744303020015894674) (lf 3195139) (lf 117659019165736))) (node (node (lf 1409359877) (lf 12819226791) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 113809185431687) (lf 15369543813) (lf 16712016103) (lf 3473785)) (node (lf 117657945956486) (lf 15906611405) (lf 16712130791) (lf 15436316774)) (node (lf 125906229436549) (lf 52232641372183) (lf 3326217) (lf 1925300))) (node (node (lf 1105927) (lf 417811) (lf 193520556802128) (lf 3424599)) (node (lf 12013707411) (lf 118211393151111) (lf 2056427) (lf 3473791)) (node (lf 828746454143238280) (lf 13893165199) (lf 136905708339384) (lf 876574)) (node (lf 127004935774343) (lf 6376087635) (lf 3293467) (lf 1925315))) (node (node (lf 13355901063) (lf 101716973658265) (lf 8634112179769926238370) (lf 3514795)) (node (lf 99516339626131) (lf 127557309071496) (lf 110621361574202983892762670) (lf 9664552976)) (node (lf 990879889489084564) (lf 123709085556881) (lf 210015244730462) (lf 15033720928)) (node (lf 128105521160357) (lf 6241869909) (lf 3457321) (lf 14362173526)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644923512) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 53332690001999) (lf 3506497)) (node (lf 92919001391241) (lf 1728707) (lf 128108608413863) (lf 3457393)) (node (lf 1677910023) (lf 6241787981) (lf 2056439) (lf 139648178307096)) (node (lf 1466531) (lf 1531274456545771540) (lf 3293443) (lf 11275165736))) (node (node (lf 4630683653) (lf 16040452239) (lf 140202833862875) (lf 3342667)) (node (lf 44533509398543) (lf 1630279) (lf 136904835899561) (lf 3219847)) (node (lf 1261021641035644936) (lf 6376005711) (lf 16577781975) (lf 17046929534)) (node (lf 1368103) (lf 1540282755446259734) (lf 3227925) (lf 14228676692))) (node (node (lf 4764803079) (lf 101716973740197) (lf 141302345474257) (lf 3391835)) (node (lf 14161207443) (lf 15637995717) (lf 893005) (lf 10470162448)) (node (lf 155037179559963) (lf 6510223439) (lf 1007707) (lf 11274616867)) (node (lf 1035923583015338118) (lf 14832853203) (lf 3522847) (lf 17047249022))) (node (node (lf 22541666164743) (lf 101716906541208) (lf 1603340847750594596) (lf 3391845)) (node (lf 99516339658901) (lf 745551) (lf 1144045712696983758) (lf 10470227992)) (node (lf 1288081172555055126) (lf 5839167571) (lf 141304358887647) (lf 15436374118)) (node (lf 8560118009301034123428) (lf 6241820749) (lf 3195179) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 1433647) (lf 53332689936415) (lf 3293509)) (node (lf 6198790635083801870468) (lf 55531042021381) (lf 9076870068535266394278) (lf 3359091)) (node (lf 5838659603) (lf 7315628109) (lf 2056419) (lf 11275567144)) (node (lf 1315073083908046852) (lf 121510330785941) (lf 3416479) (lf 1474627))) (node (node (lf 11074084997) (lf 3288719377) (lf 140202699612375) (lf 3375445)) (node (lf 7674638256168252850316) (lf 12027736546106338197510) (lf 1925227) (lf 3441021)) (node (lf 153933305774088) (lf 5302181903) (lf 3080313) (lf 1474590)) (node (lf 2751782919) (lf 999917328870719638) (lf 3375385) (lf 15033983072))) (node (node (lf 79187223900077411688054791) (lf 828761849185206420) (lf 1013431976714698912) (lf 3293535)) (node (lf 1220629) (lf 15637995657) (lf 1957999) (lf 12080775184)) (node (lf 102265051635858) (lf 53331750395921) (lf 1144052309766652090) (lf 548899)) (node (lf 1333091880732508196) (lf 16846151899) (lf 3326245) (lf 126458065109076))) (node (node (lf 9739988966106397196292) (lf 12550824091) (lf 128108474179749) (lf 3539301)) (node (lf 117110136316053) (lf 12175328519692063703106) (lf 7449747505) (lf 92369177608216)) (node (lf 123705863938201) (lf 5839151123) (lf 9445881521099733975230) (lf 16643981347)) (node (lf 8560118009301034107016) (lf 121510733455517) (lf 3326251) (lf 136354475212896)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 69825364451359) (lf 3227975)) (node (lf 112710479093893) (lf 15369609413) (lf 9076870067985174806694) (lf 3375481)) (node (lf 118207768879251) (lf 14027432077) (lf 1859763) (lf 14228357204)) (node (lf 125906229469349) (lf 117112082825364) (lf 3358983) (lf 15033860192))) (node (node (lf 11074183301) (lf 3288670225) (lf 53332690051153) (lf 3490133)) (node (lf 3422724115) (lf 15503909063) (lf 1007723) (lf 3359103)) (node (lf 101715094462601) (lf 14966989007) (lf 141303956185273) (lf 14362001438)) (node (lf 6912598055) (lf 9076798001593970114710) (lf 3490073) (lf 15436636262))) (node (node (lf 13355786375) (lf 20804157478) (lf 1859683) (lf 3408225)) (node (lf 1243039678052057092) (lf 114362498449544) (lf 8523735119) (lf 117657408552976)) (node (lf 121506840682651) (lf 14027448465) (lf 208915397443676) (lf 14228414548)) (node (lf 92919941079177) (lf 9224371956933029675162) (lf 3326247) (lf 139652204838996))) (node (node (lf 92919001325703) (lf 2621488) (lf 1062975421309026468) (lf 3457383)) (node (lf 117110136283269) (lf 1925325) (lf 202317387923504) (lf 116558433779736)) (node (lf 123156108116112) (lf 14295916691) (lf 17249059040) (lf 12080971816)) (node (lf 1532077) (lf 121510330736797) (lf 3473719) (lf 15772450916))))) (node (node (node (node (node (lf 155655) (lf 136354877866086) (lf 155655) (lf 155655)) (lf 1532067) (lf 53332690034775) (lf 3408193)) (node (lf 92919001325701) (lf 811075) (lf 1612349146651181094) (lf 3375473)) (node (lf 17044108140551) (lf 1053962173398220994) (lf 811059) (lf 10201423896)) (node (lf 811043) (lf 1744981) (lf 3227907) (lf 123156577386536))) (node (node (lf 2483101701) (lf 11745419407) (lf 105785658228184424664121374) (lf 3244363)) (node (lf 113811198713999) (lf 125908377247941) (lf 136904835915945) (lf 3506553)) (node (lf 117657878806662) (lf 15906480269) (lf 16712130775) (lf 1278059)) (node (lf 6641602578041397330052) (lf 1540282755446358086) (lf 3211535) (lf 16644472952))) (node (node (lf 1006706695) (lf 12550840499) (lf 141302345490653) (lf 3473751)) (node (lf 14161191059) (lf 127008023044231) (lf 1941613) (lf 3506559)) (node (lf 828750302635278472) (lf 16040845519) (lf 140754200363192) (lf 1925150)) (node (lf 127005338427527) (lf 8255168603) (lf 3326235) (lf 16643981379))) (node (node (lf 13356032135) (lf 136901614280873) (lf 1876069) (lf 3539297)) (node (lf 117108525670547) (lf 647245) (lf 140203773452495) (lf 15771762704)) (node (lf 990878240020267148) (lf 15101206673) (lf 210015244632158) (lf 15301640227)) (node (lf 128104447385737) (lf 53332555767885) (lf 3506473) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 17046683755) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 69825498701911) (lf 3522881)) (node (lf 10268844169) (lf 1859779) (lf 127008828350631) (lf 3482023)) (node (lf 47830433718279) (lf 7315529805) (lf 2023651) (lf 1277982)) (node (lf 1859747) (lf 1531270608053633044) (lf 3318163) (lf 15771959336))) (node (node (lf 4630814725) (lf 1450033) (lf 123710025162959) (lf 3178833)) (node (lf 44533509398537) (lf 56630687948871) (lf 15638241449) (lf 3375485)) (node (lf 153933305790484) (lf 7449747535) (lf 2039929) (lf 286750)) (node (lf 3154452519) (lf 12617996332616565440534) (lf 3277077) (lf 14362001475))) (node (node (lf 2617434119) (lf 101716973625493) (lf 141302345474209) (lf 3178845)) (node (lf 12013756563) (lf 13356277897) (lf 7315693645) (lf 9663922192)) (node (lf 155037179535378) (lf 53331750412305) (lf 8523833435) (lf 11275624488)) (node (lf 1384489) (lf 16846135515) (lf 3178789) (lf 117661971955796))) (node (node (lf 13745036271621) (lf 136351858458792) (lf 1603336999258325028) (lf 3424613)) (node (lf 117108525703317) (lf 876623) (lf 1076488969238724782) (lf 10200793112)) (node (lf 1288081172555055118) (lf 6107603027) (lf 141304358887615) (lf 1925155)) (node (lf 8560081976655523119240) (lf 12839366271999406669900) (lf 3244331) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 69825498701855) (lf 3342661)) (node (lf 86321394720901) (lf 11953868503918561476612) (lf 8781695141208057757862) (lf 3391859)) (node (lf 2080563207) (lf 14027432133) (lf 2056403) (lf 1474716)) (node (lf 99517413531813) (lf 121510330671253) (lf 3449251) (lf 1597620))) (node (node (lf 13221568645) (lf 401455) (lf 140202699579599) (lf 3391829)) (node (lf 7674638256168252850312) (lf 14430101703) (lf 893035) (lf 3473789)) (node (lf 84122774184073) (lf 7449862223) (lf 3080313) (lf 548894)) (node (lf 6912548903) (lf 1108007568553951382) (lf 3408153) (lf 15301640259))) (node (node (lf 9597689991) (lf 99517749035156) (lf 1153045214564941984) (lf 3318163)) (node (lf 46730922074131) (lf 15637979273) (lf 8523735143) (lf 9664225296)) (node (lf 119857237680274) (lf 6510223377) (lf 8255283293) (lf 1335363)) (node (lf 1333088032240467976) (lf 14967070875) (lf 3211559) (lf 14227955796))) (node (node (lf 9740061023700435124228) (lf 16845856923) (lf 1062977070778040516) (lf 3359079)) (node (lf 99516339626117) (lf 1695949) (lf 202317522370640) (lf 12080840728)) (node (lf 123705863938193) (lf 102157552558725185994768402) (lf 9408965512754617893054) (lf 16644333688)) (node (lf 163834346455074) (lf 123709890928845) (lf 3359031) (lf 139653010145376)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 69825364418639) (lf 3293511)) (node (lf 918828891648401540) (lf 13758931077) (lf 136904835916005) (lf 3408249)) (node (lf 118207768879239) (lf 14832738501) (lf 1728691) (lf 14362574934)) (node (lf 125905424130181) (lf 990909030104334484) (lf 3383707) (lf 15302295652))) (node (node (lf 13221666949) (lf 401425) (lf 193520556818524) (lf 3539285)) (node (lf 82814444134824463330082835) (lf 14430036103) (lf 1941739) (lf 3383707)) (node (lf 6789122479188201341064) (lf 16040730831) (lf 140754200477928) (lf 15033171998)) (node (lf 6912532487) (lf 1794139) (lf 3522841) (lf 876611))) (node (node (lf 10134610055) (lf 20804157462) (lf 6913040483) (lf 3440993)) (node (lf 86321931657363) (lf 1044949476048404616) (lf 8523735087) (lf 123154966773776)) (node (lf 121506840682645) (lf 123709085573265) (lf 2089087) (lf 14362001443)) (node (lf 101716705222823) (lf 1810525) (lf 3375401) (lf 123159664394326))) (node (node (lf 10268778631) (lf 1597507) (lf 1062977070777794724) (lf 3506535)) (node (lf 1237015) (lf 1695939) (lf 1007715) (lf 117657945423896)) (node (lf 123156108083344) (lf 14698602707) (lf 17249009888) (lf 11274838056)) (node (lf 1925293) (lf 1008927827197329612) (lf 3506487) (lf 136354743648356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2056157840d074d 0x16e440bc6a30cbd 0x3dc0cd82589033 0x20762a585649037) (w 0x58240fc36d0751 0x14041c54821841e 0x14042b248238aba 0x1fc0448020904b)) (q (w 0x20a6359866c904f 0xc8c04f482b8d12 0x14ac21b83b2813f 0x20be35f8640905b) (w 0x16d4418c6bf0bed 0x20d620b881c9067 0x197441bc6b30d61 0x3241cc43f0aba))) (q (q (w 0x4ba41dc06d00e2 0x135c2b1483d8222 0x144428b8570907f 0x210e41785b49083) (w 0x1594422c50304bd 0x166436185ff108f 0x212632286490b2e 0x82425c5090751)) (q (w 0xe641cd803f01ce 0x213e1b6838c909b 0x1af2428c52b076d 0x215635788538d7e) (w 0xea242bc1190755 0x46442cc4231092 0x14441dd485b86da 0x10bc15b83b5876a)))) (q (q (q (w 0x3f4151839c8777 0x217e41b868890bb 0x1512430c4f70aba 0x117c242486384ce) (w 0x1af435f869c90cb 0x3d41cd48678a6a 0x21ae258854690d3 0x1ab4312486d84d6)) (q (w 0x21c635f865a90df 0x1a5428548738d7a 0x9a43c846958b3e 0x1a3c323487584ca) (w 0x1acc31b48778cfa 0x11da43dc65d10f3 0x21c4320487d895e 0x21fe15e849890e3))) (q (q (w 0x1834440c6650cc5 0x221615e83b89107 0x158231cc6a30c71 0xa6c1cc48878a02) (w 0x1df413587a69113 0x183413e487590ea 0x6743fe820a9117 0xed2446c189032e)) (q (w 0x99c435488f857e 0x224e35f86049123 0x1c7244ac8310c09 0x1cd244bc71701ea) (w 0x144c129489981da 0x227614d83a09137 0x227e29185270fd5 0x22863c180f50ef9))))) (q (q (q (q (w 0x19dc451c6bf0d0d 0x229e44a827c914b 0x22a63d480f50fb9 0x1a9a455c82b09f9) (w 0x198e33185350b32 0xbd42f986570c55 0x149c2a148ad83ee 0x22c61248252915f)) (q (w 0x3a401048b381d2 0x22de2588544916b 0x17d245cc2bf0041 0x15122fac1f70b26) (w 0xde41cd48bb8a4e 0x22fe03381f0917b 0x225c07680ef0f31 0xfd41fe8306912f))) (q (q (w 0x230e441827c9183 0x2316170831705c5 0x1dde3bb87c90041 0x1f26338868f0c75) (w 0x1112463c46f071e 0x224c35e48c990f6 0x18f2465c27d1127 0x99c2a0463d8cca)) (q (w 0x22e614588b8919b 0x1a82467c1750e7d 0x14cc30488d18d46 0x1a7a46ac27d11a7) (w 0x14d41c788d790f2 0x236e215888e91b3 0x19da46ec1750281 0x237e33586778d7e)))) (q (q (q (w 0x7da470c54f0ac9 0x148c2a148e38be6 0x228e45186bc91cb 0x7140f948e78ac6) (w 0x54c1ee48e98952 0x235c29848eb8706 0x23be449883e91db 0x82478c8250751)) (q (w 0x982398c7310e72 0x213239cc59f0bee 0x1a8c35a484d9182 0x22d607e88b49183) (w 0xc64172803504ad 0x8414d83a111e7 0x147c1bd837d060e 0x23de1e7852091eb))) (q (q (w 0xa6c01083070492 0x23d41ce839b0546 0x3e41d048f5916a 0xc1c01083fd0536) (w 0x2136426837b06fa 0xe8247cc3fd1139 0x209c14d82e50632 0x209e1bd837d060e)) (q (w 0xf2c1e785770af9 0xe741cd829b060e 0x82413c28b104e 0xa2c41380f301c6) (w 0x23ee03582e4904f 0x9a43cc48fd8696 0x10142b248ff8dfa 0x240e07581489203)))))) (q (q (q (q (q (w 0x24162f186a30c11 0x209a483c32109a5 0x1234033818b0572 0xa8423d48278922) (w 0x242e0e7826c9213 0x1bb247ac18b11e9 0x62c14582b9109a 0x1bba486c70900ce)) (q (w 0x56c0b2490f8822 0x191635186449223 0x1a8c2fd49138d86 0x46437745fb8d86) (w 0x245e34d8586922b 0x134a48cc00d0bde 0x246e23b847b0422 0x134c106821103e9))) (q (q (w 0x247e35185e2923b 0xbd400689170c4d 0x248634d8626922f 0x9f2491c40f074d) (w 0x182413e49258c0a 0x972494c597124f 0x21cc2b2492b8a0e 0x16462c98590925b)) (q (w 0x241a2c9c24901a5 0x11e40fa847b041a 0x1482483c267033a 0x1414235492f8aa2) (w 0x165431b866d0716 0x24ce32e843e9263 0x17fc49ac6650c91 0x24e632d843e926f)))) (q (q (q (w 0x19041d3493b87d2 0x24ee1b6893b0b3e 0xaf437f890f055a 0x22c2486c90d0dfa) (w 0x206c01088b181ca 0x24f62a5855c921f 0x123449fc5250a7d 0x250e2ff82629283)) (q (w 0x25161f4887b087d 0x7224a3c23b04f9 0x82a4a4c21f03be 0x8ec0ec494b8aa6) (w 0x253e08883ac929b 0x16fa49bc93704c1 0xd5c22145bf8b36 0x254e303827c92a3))) (q (q (w 0xe444aac6390d69 0x11ec26382910aba 0x161c006495788f2 0x11dc3f049598b12) (w 0x15724adc4c70992 0x1324235495d8992 0x19b41c5850512bf 0x1cd2336c5950c6e)) (q (w 0x258e21f8961882e 0x9824b2c40f1275 0x1a124b3c55d0a06 0xc4c2ae49698bea) (w 0x25b606a839092d7 0x17a240bc8170bc5 0x166c30045e98b36 0x206c12480208c03))))) (q (q (q (q (w 0x10ec2be496f84a6 0x25ce35a855c92e3 0x7da48cc91903ed 0x140c12e49758bde) (w 0xe324bcc55d12ef 0x15724bdc55d12aa 0x1abc4bec38d0a02 0x14244bd497f8c6a)) (q (w 0x13fc23549818a06 0x189e31382f49307 0x218a4b7c26712dd 0x1a324c2c48d0a4a) (w 0x261e330868d8d1e 0x178a4c4c44509fa 0x17822f1c1d91252 0x166c34949299052))) (q (q (w 0x166e1ab860f09fa 0x1cd2125c0cf0495 0x140c2b2498b8212 0x17dc35e898d84ba) (w 0x25c0b446bd8b3e 0x26460848262931f 0x18144c9c59f0bee 0x4ca4cbc27d132b)) (q (w 0x266e13189999066 0x324cec8790b6d 0x243a2c0c5830b02 0x18dc1c6458384ce) (w 0x16644a1490f8b2a 0x166608883ab0c92 0x250e1b681ad055a 0xeaa4cfc68f0bc9)))) (q (q (q (w 0x2686088883d1086 0x24dc1d549a386da 0x26962088734926f 0x252a2ccc36d0b31) (w 0x2674097494b898a 0x101421f49a7871a 0x250c4c2879a9353 0x20ea4d5c90d057a)) (q (w 0x26b609781350206 0xe442ae829112b5 0x16dc2ca86370d62 0x17bc2c48587135a) (w 0x1d7c3d783e903ee 0x101449949ad8fca 0x1fac31b85770b2a 0x14042a4854b071a))) (q (q (w 0x85411283e9135a 0x14944d581c90f0a 0x124424680670316 0x243415e8943091e) (w 0x62c4b781c88923 0xdbc148838a9267 0x1ebc18782f512b6 0x111419c89670fca)) (q (w 0x17dc32f8055087e 0x16e42cf85970b3a 0x3408681330b6a 0x163c2c3862b1076) (w 0x7dc2f785f30b12 0x1ebc1f486370d62 0x4ca02ac7e50ebe 0x20ec0068339821a))))))) (q (q (q (q (q (q (w 0x7dc2f785890b0e 0x1e1402a85950b6e 0x1c7c49982150386 0x124406a80d701b2) (w 0x1ebc3af87e50f36 0x6b4156828b1286 0x2434247848d00ce 0x1a8c2dc4055857a)) (q (w 0x4bc2c4c6090923 0x243c303458f84fa 0x1424130459784fa 0x16e64c8873c8b3b) (w 0x17ce08881090e79 0xb9232fc18b1291 0xae447a490f8696 0x123403385250516))) (q (q (w 0x62c0e448f5891e 0x15124a1c0671267 0x16741d549498a4a 0x256e154847a8b3b) (w 0x16724b3c5090755 0x822cec5f70c82 0x147c1be82570082 0x17de45a839b0742)) (q (w 0x4ca320c20511e9 0x19040e448b58b12 0x1906033818b130a 0x160a4b7c1110b39) (w 0x167c49245838316 0xaf43e781110b3a 0x1c742c187830476 0x19c0d682ad0516)))) (q (q (q (w 0x160e02a8641121a 0x16562ca86b10ab9 0x15f22cfc383125d 0x1543cc46418abe) (w 0xa2c42640558b06 0x110a358c0670316 0x1c5a426c3ad10e2 0xae42c187a50d62)) (q (w 0x220c222405580aa 0x1ac604180b28b07 0xeda441c26b0a8d 0x21bc328490d86f2) (w 0x10a6214886f85ea 0x522358c0970d61 0x261613589258126 0x98a4d5c3570d9d))) (q (q (w 0x13243a049ad8bf2 0x26c61348544935f 0x209e3d2843b104d 0x209c3cc89a51275) (w 0x9ac3cd81c9044a 0xab4292818b04d2 0x15615e805500ce 0x151235cc6b912b9)) (q (w 0x156292848d00aa 0x209e2b088a309f1 0x207249dc4df0466 0x15429f49a5881e) (w 0x20f202ac525091a 0x1324235855d0712 0x9f444a82629367 0x98c419812e912b))))) (q (q (q (q (w 0x74e47d81d29067 0x26d623d832108f1 0x1fac1b68111126d 0xe824dbc2ad057a) (w 0x1afc2ce49b98522 0x1fac0ec81110bbe 0x26dc12282bd1076 0x16763e58779055a)) (q (w 0x16743ee83f90bed 0x1cb42f7869b0b0e 0x203c14581ad03ee 0x8544d8870d0ef2) (w 0x8ec033818b0392 0x14942a282670f26 0x1543fb87a9091a 0x16761fc872c8b0f))) (q (q (w 0x7522f7c9550715 0x26c43ce45f78bd2 0x15e402a848d0a4a 0x4ca41dc9410b0e) (w 0x17962f2868f0b76 0xc6c0e9495583b2 0x246c23d84770322 0xc1c2cf802083a7)) (q (w 0x1fb40e9829d054a 0x90c28185071366 0x177c335836d126e 0x1afc3e886af0b6a) (w 0x1f7c088896f11ea 0xa2c15685250316 0x1fcc247848d00ce 0xae441d87010476)))) (q (q (q (w 0x161c2bc879d035a 0xe720e9c0551282 0xaf40e9448f86f2 0x1494431879c83a7) (w 0x15e40e98787091a 0x74e02a89410b0e 0x123608489991321 0x15822c3c8e709f1)) (q (w 0x2674096459f89ae 0x20ee35186c2825b 0x149424f84630931 0x23d6274820a91cf) (w 0xeca4a0c8c10cdd 0x10ac1d9496f885e 0xe041dc499986fe 0x26de06a82529367))) (q (q (w 0x19e24ddc4ab0a89 0x64412c49bd8d66 0x100e2018452937f 0x22b24e0c34309e1) (w 0x12224e1c4e109c6 0x12942a249c58a0a 0x1a2e351868a938f 0x158a4e4c67b09f2)) (q (w 0x272e33d86a30d86 0x51a4e4c9c9090d 0xd412a49cd80b6 0x20724e7c0f10292) (w 0x20ac27c49d18846 0x12224eac46d13a7 0x192428386650cfe 0x275e27f84848c93)))))) (q (q (q (q (q (w 0x19261d58649126d 0x11aa337c6a30cdd 0x20ec33d47c98f92 0x19f6347867c9077) (w 0x115a31bc9bd0c6d 0x240a4dec42b07e6 0x1a3c33849038112 0x149424f85448ce3)) (q (w 0x6b415684988d1f 0x230646086a093b3 0x1a724e2c9c50755 0x14c41d489db905e) (w 0x219c40e49dd86da 0x14c446b838c93bf 0x89403181c891af 0x89626b87d48393))) (q (q (w 0x27863ea836d0fc5 0xe724f1c05d0931 0x217c27e49e581ea 0x1474128485f8aba) (w 0x27a628e825493cf 0x324f5c37913c9 0x10ac1da45918b22 0x27be2a5885e93db)) (q (w 0x159a4f8c4310769 0x117c24348939126 0x27d616082e293e7 0x2142345c68b0d41) (w 0x3c09346a18862 0x184430741278022 0x27de22f84888c1f 0x48a4fcc23d0d95)))) (q (q (q (w 0x159a091c125002e 0x1a8c33d41259076 0x27ee20284568cf7 0x17324fec0370739) (w 0x152c2b145cd8c22 0xbd4490861293ff 0x183c13e49218532 0x280e46589d09403)) (q (w 0x83e01c820f0351 0x72201dc03b013d 0x624107409f8316 0x72e0c581ca8393) (w 0x13b2107c4c50aa9 0xa2c16444ed8982 0x13be26084ee8593 0xe12232c28f08c9))) (q (q (w 0xa241554385851a 0x7360c581cc8557 0x134a278c4c109e1 0x6240d444d3897e) (w 0x69e0c481a68353 0x14fa0d5c1890355 0x9d412545558a4e 0x270626089c08497)) (q (w 0xdda0e0c1830381 0xa0414c4377850a 0xace14182b28533 0x65215ac2830569) (w 0xa0414b41958302 0x139625c84e4852f 0x23a2230c4bb08c1 0x5cc35848e98102))))) (q (q (q (q (w 0x271e29289c68d63 0x2472502c11904c5 0x12e44e1491d897e 0x16362c6800c9387) (w 0x322c2c5850019 0x16a405f400d8b16 0x162e2f581f6817f 0x7da2d4c5ed03ed)) (q (w 0x188c17a41f78be2 0x17b631282f48bd7 0xbd22f8c62905e9 0x18b417a46238c56) (w 0xdde319837685eb 0x11821e4c64d0791 0x1a5c28544618cd2 0x142e34c850a8c4b))) (q (q (w 0xf222e4c6bf0b91 0x1acc31243c98d66 0x142e351850a8c4b 0x172a2dec6650b79) (w 0x184405f45cb8cca 0x18463558618817f 0x17aa2c5c6ab0b15 0x1ab42c245eb8d56)) (q (w 0x16a635685a88b0b 0x168a2f6c6ad0bd9 0x1a6c2d645a38d36 0x174634d85d08b5b) (w 0x184a2ecc69b0bb1 0x1a6c30e46138d36 0x36341800c8c33 0x17c20fbc68303ed)))) (q (q (q (w 0x195c2d845f18d06 0x171632b85c48b63 0x187a30ac6570c29 0x195c32a461d8cae) (w 0x163632b858c8c3f 0x1752311c6570c45 0x180c2e345d58c06 0x177630185dc8b8f)) (q (w 0x16ca2d2c6030b49 0x1f1401045b38c06 0xbfe17f80208c07 0x82146c28d0041) (w 0x1f0c01042898512 0x9fe13f80208c53 0x82145c28b0041 0xbe4010428f851e))) (q (q (w 0xc0e181802085f3 0x82315c7810041 0x1eb4010462d8f72 0x19363e680208c67) (w 0x8232ac7b10041 0x1bec01046578f7a 0x19a63da80208ccb 0x82341c7970041)) (q (w 0x1c6c01046978db2 0x7e00f83068043 0xc1a34cc759060d 0x6c1834015802a) (w 0xc1e3b986988037 0x1192301c7730c05 0x6341254465831e 0x18a63b886288497)))))))) (q (q (q (q (q (q (q (w 0xa3a13fc75704fd 0x61c230428f831e 0x18ae3a7862a88c3 0x18ca316c7690c59) (w 0x1dec32646338eba 0x19563b086548c9b 0x199232bc76d0cad 0x1d9433446658de6)) (q (w 0x1a0e3a986828cd3 0x8234bc6d10d2d 0x12b448340218e26 0x1a6e263847c8d33) (w 0x5400d801f0eed 0x20a423646a3901a 0x1ab608c825e8d57 0x1b24359c60104bd))) (q (q (w 0x10b4219801a8d7f 0x1b6612482548da3 0x188a37dc2910739 0x1e8238dc4210836) (w 0x8fc46a475989ae 0x1e060cd82548edb 0x21a43cbc37d0511 0x212440f47ad8742)) (q (w 0x1ed608487488f63 0x7523dcc3df087d 0xf412847bd920a 0x9640e481688f87) (w 0x11b427f855c8f8b 0x254c3e6c829106e 0x245a483c23b0992 0xe4248bc37106de)))) (q (q (q (w 0xd4c4c44a07933a 0x12444934a098996 0x11ba505c135124f 0x35428282590322) (w 0x21e441483910716 0x1b448b8596941b 0x165e11d8a0b00e2 0x121a505c10312b1)) (q (w 0x283e22f84d7036e 0x1aa4508c60f128d 0x10244704a138a72 0xd341a982f491c3) (w 0x285e0db89f2942b 0x13e250cc40b087d 0x75250dc4b70972 0x164250ec1830302))) (q (q (w 0x4cc06c80d7021a 0x35c0974a1f826a 0x1b42c84a218206 0x287e5108a1f00e2) (w 0x110c1f3841305e9 0x288650f8a15088a 0x10244708873087d 0x137417a4a2387c2)) (q (w 0x1a3427e84fb0996 0x287c5108a150cc2 0x2896122825e8997 0x267c3524a278206) (w 0x1a2c29c4a298a72 0x28ae1f0838a8d17 0x28b61f08409087d 0x4ba1f0c3e11431))))) (q (q (q (q (w 0x97a50cc0d70202 0x20c41c68a2f8a12 0x4bc2db85b510f2 0x64412b4a318212) (w 0x132a51ac0d51467 0x9f451186090922 0x28261f38a088997 0x124409a8a3503b5)) (q (w 0x342d74a23923e 0x28d607d839a801b 0x117c51bc1b70911 0x28ee20b85669473) (w 0x28f607480fd04fd 0xee420280ff108d 0xadc4164a3f8766 0x290e26b84849483))) (q (q (w 0x6c3264a4588be 0x2e2523c811002a 0x1112524c097010a 0x41c0994a4b86a6) (w 0x11b43b34a4d80da 0x282a527c181030e 0x42412f4a0b821a 0x294e2e6816c94a3)) (q (w 0x214c4234a558d92 0x199c32d860114af 0xa1c4af87b694b3 0xfa42224a5b8502) (w 0x15342fa8a1494bb 0x1f3252fc55d088a 0x110a530c4c907d2 0x285417a84fb066e)))) (q (q (q (w 0x12f42ae4a639436 0x15da52fca5f14cb 0x1bec2354a678a56 0x201c3bb845f01d2) (w 0xde442e82bd057e 0x354035812a8df7 0x1a8c14d839d05ba 0xecc1dc843501fe)) (q (w 0x29a6409852b1482 0x354535c27104b1 0x4a448385970322 0x1f1c4058775039e) (w 0x13244c4834d1412 0xfd41fe86a2920f 0x3ec1bc839b1482 0x136c0d989c894db))) (q (q (w 0x29b43954a6f89fe 0x1fa42ae854b1026 0x1d22536c7db0992 0x13f41a58a69106a) (w 0x214c337868d0df6 0x1abc35a86b70b7e 0x1f6c1bc8a6d0d76 0x1ffc26487e9120e)) (q (w 0x28d237dc23b1426 0x1f6c395890786f2 0x1fa437d83df07d2 0x86c2b146fb9426) (w 0xa14140838a94d3 0x29c610d856694db 0x29ce25e84b90ac5 0x25de10b897714d1)))))) (q (q (q (q (q (w 0x29a629682bd0765 0x122253ac4bb08d9 0x85c1314a778a0e 0x299625b8a6494f3) (w 0x29ee26782931261 0xc2c4c1c9830ab9 0x3406e4a7d899e 0x29fe0288488801b)) (q (w 0x86e10d821713e5 0x2a0603880d90269 0x11b4541c6710d49 0x29fa542c45f0a6e) (w 0x16fc354404f809e 0x2a1e29b813314ff 0xa5a544c50704bd 0x117c23542978616))) (q (q (w 0x2a360a7816e9517 0x2a3e188831508e5 0x11aa548c21902e1 0x29fc29c4315862a) (w 0x2a5615e84929527 0x29d2027c45f009d 0x11a434a4a75896e 0x10414444698aae)) (q (w 0x1cec483870e8aaf 0x2a3610c8a8c952f 0xce254cc0d504ad 0x6c316433980da) (w 0x15d254dc015003e 0x1c40ed4a9d8afe 0xde44424a9f8326 0x2a8e1c4812e9543)))) (q (q (q (w 0xaaa552c5bd025d 0x28a40ed4aa78646 0xde407d839e9453 0x155e0c48556873f) (w 0xed2554c0ff0769 0x2ab607f8aab880a 0x1592555c2ad1555 0x12ec2354aaf8826)) (q (w 0xc7c2004ab1896e 0x19f43524ab3873a 0x90c1294ab58a6e 0x6c00f8730956f) (w 0x2aee00f828a9573 0xc3e185830f1045 0x10fa411c6190c4d 0x4ca55ec3e91186))) (q (q (w 0x8c44714abf9032 0x5400d86549583 0x178a561c7e7003e 0x18041314ac5835e) (w 0x2b261b7838a958f 0x28a449c89304f9 0x20c452b4acb8b4e 0x9f4566c60514af)) (q (w 0x15744a0846a959f 0x1222568c4cf0616 0x6dc22f8a170666 0x29a61bc8a6895a7) (w 0x2b4c24486210565 0x196c2df8677143e 0x2b4e0db845f0cce 0xed256ac6790911))))) (q (q (q (q (w 0xce256bc0ff055a 0x2b4e3338ad30b7e 0xedc1d980650241 0x2864540895895b3) (w 0x6c2ab4a4d949a 0x15c428a849295b7 0x2b7e300868095bb 0x189a118c2311589)) (q (w 0x28aa562c4130812 0x7c5234a2b86de 0x214c4c64a479022 0x22d608488b4931b) (w 0x1112570c3e9087d 0x624128435586aa 0x147c1294ae3831a 0x19b61f4866c95cb))) (q (q (w 0x2b9e07d80fd0041 0x2aea574c82908d5 0x2ae255dc2b7057e 0x29041ce831f07ea) (w 0xde442e80fb152e 0x2a5e3878747070e 0x24c43a186791471 0xb8c14882ad057a)) (q (w 0x288c4b94ab985ca 0x1cc445682490a9a 0x1ac03d80850462 0x26241a5834d1572) (w 0x2a5c39d83e91412 0x1cbc3a287370992 0xde451f42318476 0x1d0c51082bd0e76)))) (q (q (q (w 0x12444408a0f11c2 0x1834418867710a6 0x1d2c13e86050c12 0x1d04293823b0462) (w 0x1b3c39787450e6e 0x20dc4c142318a7a 0x9f430389739052 0xa441ef823b0992)) (q (w 0xde407d839d117a 0xd344b484e49307 0x13f427c81b7035e 0x20c4346826312d3) (w 0x132413e86050c16 0x260c39387110476 0xfd454d47118212 0x3ec1ce88bd0536))) (q (q (w 0x290438887fd0e46 0x190421d857d06f2 0x286c4b449838876 0x20a43468263149e) (w 0x1814303860b1062 0x25a611d84c904fa 0xf845314a218212 0x12443468881143e)) (q (w 0x2824304860b0c1a 0x1112511c23b04fa 0x220450f8a3f942a 0x1824306840b0922) (w 0x8ec1f4827d157a 0x1fec3b387b70fa6 0x200250fc55f1442 0x1f743e587791446))))))) (q (q (q (q (q (q (w 0x105c11d8ace9447 0x288e5118a638212 0x1bec1188983143e 0x2a6e418825e8463) (w 0xaf4534856d0935 0x2bae074828a9573 0x261e27e89870881 0x1572576c37910b9)) (q (w 0xa444874aef8a9a 0x2bc60db8894921f 0xecc07f82bd0ff2 0xb8a579c23b076e) (w 0x2bde15f8af580f6 0x2be646282ab05c1 0x24ca573c0e915cd 0x2bee24c84930452))) (q (q (w 0x2a5a57ec23b0995 0xcf417149839306 0x1196261846495ff 0x260e21d89830af9) (w 0x2c06171803705b5 0x2622581c2ab05b5 0x8e41ab84c907d2 0x2c1650f87410e76)) (q (w 0x1d2c39d82390995 0x1d0439b87450e5e 0x8c44c18b051446 0xfa4569843e8463) (w 0x2b3c57888088997 0x3a41ce4b058476 0x10fc43d838c960f 0x1ad455b850a90f7)))) (q (q (q (w 0x297c1b7854d01aa 0x136c21f84290b2e 0x27245698a0909b2 0x6dc22f83e90992) (w 0x1cbc3a1873b0476 0x287c3a087370e8a 0x149c1188545094a 0x8c637d855f1306)) (q (w 0x1cea285c7c304a5 0x1d14397874b15fa 0x165e51187410e6e 0x2a5a118c9830462) (w 0x2bc2388c55f0e22 0x1d043fc87c38212 0x1c46252823b0e22 0xafc1668b070515))) (q (q (w 0x14fa4c1caed06f2 0x13ba388c5270e22 0x16416e4a098456 0x1cbc2658742943f) (w 0x132e510873b0e6e 0x132e2658abd0fa5 0x3fc579855f12d1 0x157c265840510a2)) (q (w 0x1bec25285270476 0x8c438885270a7e 0x6dc3fc4a238df6 0x20c407f896904c6) (w 0x9f415b8605076a 0x21042ba822b09de 0x145c2af84cb080a 0x14fc2528a230476))))) (q (q (q (q (w 0x1bec11887110a4e 0x260c00e81208457 0xde448683b300ca 0x152c477827c8997) (w 0x1d2c0848b048e23 0x42426b874291df 0x10144778acf1126 0x165c11d81290996)) (q (w 0x8c429f84a50456 0x13e2115c6fb0a4e 0x1a3423689f303a2 0x165e1c0828c8997) (w 0x1bee21f88730ac1 0x1582439c2ab05b9 0x105c44948ef8a96 0x157c510873c92d3))) (q (q (w 0x1cf2510c22b0fc2 0x28843f5822b14c6 0x92412b4a218456 0x3ec288839a9447) (w 0xcfc2784a5f8a8a 0xde44c183b294c7 0x2a5e11a827c9307 0x111255bc663087d)) (q (w 0x2af61a586638cc6 0x1eaa10dc21b04f9 0x12343a44acf94da 0x2b4e02982b2891b) (w 0x2bce339863d0715 0x7ca57ec10902e1 0x2c1603581ad045e 0x110a584c19104a9)))) (q (q (q (w 0x10d41d94b0b882a 0x2c3e4768a6c961b 0x124c588c1d30929 0x56a589c5230abe) (w 0xa840d44b158192 0x2c661ad8458962f 0x2c6e26b854b10c1 0x209e26b854b104d)) (q (w 0x161a472c57911c9 0x235a2c3c4c90a96 0x3c40a448d786da 0x1a3427b4b1d8112) (w 0x1b1c2b34b1f8c8e 0x2c8e34684fa9643 0xea24f1c05b13c5 0x522438c43f10e2))) (q (q (w 0x1743154b258106 0x2ca61ab84fc964f 0x21c2595c07f0519 0x135c2b34b2d8822) (w 0x2852598c417165f 0x65422283e10baa 0x11d40d445d5852a 0x1640a44b338082)) (q (w 0xa8c58b4b358286 0x2cde4f4847a962f 0x2ce606f80eb0c55 0x15624980550929) (w 0x135c590c9351641 0x2cf620884429677 0xea259fc69d0a61 0x118c23b4b41905e)))))) (q (q (q (q (q (w 0xde41dc4b43893e 0x2d1e072862a968b 0x10fa5a4cb170741 0x118c02a492d925a) (w 0x257a5a5c525093e 0x21dc244495f88be 0x2d3615e82da90ef 0x167c451c8a309ed)) (q (w 0xde41cc4b4f89ae 0x2d4e150839896a3 0xeaa5aac7c9071d 0x117c2364b57905e) (w 0x2d1e07b8b4696b3 0xf8c203837310e1 0x152c433856296b7 0x289c0de891896bb))) (q (q (w 0x287c1dd4b5f84c6 0xe5c1fb801b06b6 0xe325b0c2bf07e2 0x9725b1c3c1078a) (w 0xeaa5b2c183030a 0x17140a74b678222 0x9f4055816b11c6 0x1d540bb81330dae)) (q (w 0x276c29a45c58e32 0xa0c5b4cb6713b7 0x2a0c2984b6b850a 0x1a725b7ca5b16db) (w 0x2dce29a8b719062 0x118c2904b7584be 0x2de633e8a3696ef 0xf641eb8121076d)))) (q (q (q (w 0x3241db4b7b8a4e 0x2df629383d707b2 0x2dfe1cc803f0735 0x1e541348b7d16f5) (w 0x281e503812e96f7 0xedc06481290241 0x2df61ec852707ae 0x2e0638c81751205)) (q (w 0x3ac0a4803102d1 0x2e0e43c838a8063 0x1b5c11c827d0c0e 0xa141f4803102e6) (w 0x2952018c7190502 0x1eca52ac835082e 0x2df437c8b810062 0x32413f8b7f0f56))) (q (q (w 0xf441eb83d9076e 0x482018cb7b0a4e 0x149c45b4b7d8192 0xc6018877f16f6) (w 0x155a5bdc3e914d9 0x2e0612c82530492 0x192a5abcb570c09 0x8fc5b38b859402)) (q (w 0xeba5c3c2850506 0x1f2c5c4c4231092 0xd9c22987370af2 0xa141418b870dae) (w 0x2e1e08883d107ae 0xe6c5c5c0c304fd 0x2e361e883d916fe 0x1eaa5c7c40f1091))))) (q (q (q (q (w 0x190c43c8b8d16f6 0xa0c5c387b316ce 0x1cda5c3c7af050a 0xa0c5c8c3ab0232) (w 0x20bc5c84b93850a 0xa141418b7b0c6a 0x2e5613487949723 0x2c745cbc1750e31)) (q (w 0x1eca5ccc79504d2 0x1eac3d78b991722 0xc45c386f9171a 0x9fc47587188063) (w 0xf5c1e883db0062 0xa0c08c8b888063 0x2e2639b8b87850a 0x2e36142828316cd))) (q (q (w 0xebc529ca530c95 0x2e2e0798b8a9733 0x2dea5cdc0f104fd 0x46459648ed91da) (w 0x3e415183a0973b 0x2e860848736973f 0x2e8e2998a8308d5 0xe6a5d2c19d04ad)) (q (w 0x2e2e1e883d91716 0x97c3d780ff076d 0x2b0446a4ba78d5a 0x273c2d882650efe) (w 0x21a43d5838f01b6 0x2e9c13f82430f2a 0x180443c815302ea 0x14d4354869f0e32)))) (q (q (q (w 0x1efc3aa82850252 0xf64140800b000a 0x1639b83d107ae 0x5ac2d480ab1595) (w 0x16fc2e68a790266 0x14d446a86a90c02 0x243df875505d6 0x1437c80ab8212)) (q (w 0xc43e3814b0e6e 0xa141418856800b 0x1ebc295857a8b63 0x5d439b84570b62) (w 0x14d434e882f0e32 0x215e3e383d107ae 0x2ae0a580ab0e6d 0x1442b89cf8df2))) (q (q (w 0x2e4a002c0310f8e 0x215e29a869d105e 0x2e2c37c4acb8f5e 0x1ecc47687ab0156) (w 0x1601887c7000a 0x95a018c9db0755 0xae42494b8b834a 0x9625d3c52909ce)) (q (w 0x294a5d4c265033a 0x16c62d884110232 0x169a529c14b0e6e 0x110c05680a30b52) (w 0xbac29a86a71102 0x86400487bf0eaa 0x9f40a585cd02de 0x1aa429a40098c1e))))))))) (q (q (q (q (q (q (q (q (w 0x2a72056c0090147 0x214458a827704e6 0x5be295852f06f2 0x5bc10cc8ed0f55) (w 0x2b420284170f96 0x294c3d787b30e6e 0x290a056c0050f66 0x1eec29a869d0cee)) (q (w 0xa0c295852d0f96 0x2740b4416f850e 0x9fc0ab8015013b 0x5d40ab42eb8f82) (w 0x1d5606a88d88b4f 0x2366217835b08a9 0x9fc0ab80eb05d5 0x8e446a42eb91b2))) (q (q (w 0x23c3bf86d7153b 0x30c06481410126 0x2e62175cb9705d6 0x1eba5cbc2850506) (w 0x2b41758b939726 0x9fa175c9db000a 0x1a7a5d5c01f002a 0x2c3a5c1c5351706)) (q (w 0x2eb63d58b0f87be 0x2c3c3d583f90e31 0x11ba056c0ad05d6 0xee2175c5371506) (w 0x8440d34a838a5a 0x2ebe0498144961f 0x28da442c52d1109 0x2e6a5d8c2870506)))) (q (q (q (w 0xa841ce4b9b8186 0x2ed615e82e09767 0x2c0a5dbc82f16cd 0x3e413f4b039602) (w 0x2b44e740c38186 0x1ace359864a815b 0x22da4e7c4631211 0x12943dd4bb984d6)) (q (w 0x17de2fb86749777 0x116213ac27502b5 0xd041dc4bbd86be 0x149c1db4bbf876e) (w 0x42452c843e9783 0x2ba657486429787 0x1f2a5e2c26904a5 0x99c3bf4b899712))) (q (q (w 0x2f26252893e978f 0x2f2e1cd831f0739 0x1eba559cab30735 0x2f361bc8a5394a6) (w 0x57401b8b950291 0x1f1c5e6839b073a 0x2f3613f80c3015a 0x155c3ca827504ad)) (q (w 0x1438c80c3073a 0x1eec5d8877e84eb 0xb9415c84b1179f 0x111400a834b05ba) (w 0xa8c1d083df07fa 0x19f432d813300d6 0x192c323882f0b7e 0xde43d7811116ce))))) (q (q (q (q (w 0xa143e0828304ea 0x2f3437c827f0186 0x1405687c70e32 0x10dc5e042758f66) (w 0x29542d887cb0f5e 0x1e545e286f90212 0x33c39b8bcb003e 0x30c13a80d10192)) (q (w 0x140a587c10e32 0x30e3d980ad0f8e 0x1cda067c43710a1 0x2dec31a8853106a) (w 0x1f2a067c0cf0f96 0x52c520873714aa 0x1eac3d980cf01fe 0x21e45bd40cf8186))) (q (q (w 0x288407b8b8a84eb 0x99c37c877f0e32 0xa343ca850b04d2 0x1d5c067851f0702) (w 0x1ebc3d980ad0f8e 0xecc5808596819f 0x11141a582bd094a 0x9dc139857709de)) (q (w 0x13be29387570406 0x56c58a80d110a1 0x1cdc41a87cb09de 0x18d442987af07d2) (w 0x1ecc5bd88790cba 0x25145bd44ef8f56 0x1eac27784050f66 0x142e11c827c89df)))) (q (q (q (w 0x16c615e84a51189 0x1f1c00280cf09dd 0x1eac5c880c3015a 0x15d2002c7b30186) (w 0x2392061c27704e6 0x2b43e38005172a 0x20fc41d8484819f 0xa1c141827389ae)) (q (w 0x1a541218bc484ef 0x1eec3478a5b0cd6 0x152c3ca8b9b04ee 0xa1c14280cf0f96) (w 0x33e05687c7172a 0x1eea277c423172d 0xa1c14189c704e6 0x127c49f42738a96))) (q (q (w 0x29565008674928b 0x14fc24f8b1594b6 0x1eba5c5c23b0a4a 0x20c41318111057a) (w 0x12540d6827d0c0a 0x2804364856309aa 0x14f458a846315f6 0x14943bf823b1716)) (q (w 0x9dc3ca87bb04ce 0x152c06786f904e6 0x1dfa139c0ad0f8e 0x1b24133860f128e) (w 0x2806202881d0f2a 0x14fa5c5c3f70741 0x2ec25c8c5790a46 0x1dfc46fca5b11be)))))) (q (q (q (q (q (w 0x2e5e13688e4972b 0x1dfc25288df0f75 0x119c2bc88af04ce 0x296c5db866a91bf) (w 0x119c14282831737 0x148c29f88df0f5e 0x12ac29f48df8af2 0x1e5446f87b7176f)) (q (w 0x9cc3e585230af2 0x1f1c00280cf0df2 0x264439b4005815a 0x2ec40db86810c02) (w 0xecc03283b6815b 0x9ce1eb815a819f 0x2e523dbc11f111d 0x12ac5dd88df8962))) (q (q (w 0xb1616283b4972b 0x2f362938379019d 0x2ec25e8c54b04ed 0x1ecc1f48acf0c6e) (w 0x1dfc5e887cb0af2 0x151429f879504ce 0x18de5e687ab0a4e 0x149c567c9b10f29)) (q (w 0x172e2e585fe97a7 0x4244c88bd582da 0x1be25ebc4050e6e 0x2f4e0db8bd717a6) (w 0x2f560848bd514a1 0x149c5ebc8630f29 0x18dc0a58bd30efe 0x13c231bcb95000a)))) (q (q (q (w 0x126424981c7068e 0xcf41bf801a97a7 0xb8c46283b9076a 0x2f6602d80630a4e) (w 0x126c2b683470871 0xee4067806307ae 0x146c16385270a7e 0x15e450087ca97b7)) (q (w 0x2f6c29f8545019e 0xed2500c5270a36 0x126403189f117a6 0x14fa5edc527058e) (w 0x18c1da8bd30ada 0xb1c50084990926 0x145ca86370f76 0x18c1dc46378a4e))) (q (q (w 0x15d4274827a9403 0x30c0ad83db0ae2 0x15e42928005002e 0x1cdc08c8b988187) (w 0x52c1428283080a 0x18dc3d780c31733 0x11ac41584f68187 0x2b3c5cd86f89057)) (q (w 0x69a5cdc2850506 0x294a268c47b09a2 0x30e06187b30c6e 0xb8a529c23b1629) (w 0x124c0e38a6394c6 0x294c23188e713c6 0xb044e382670efe 0x1dfa58ac525094a))))) (q (q (q (q (w 0x1e525e9c4a714a6 0x30e00280c3162a 0x15d62b88a090ae9 0x13bc3e54a098a46) (w 0xd6c00d83db1412 0x1f045cc845306c2 0x1cdc08c87b30296 0x2e1c3e543db8f5e)) (q (w 0xd6c22c86d109df 0x55c1fd815d0036 0x5c3e083db07a2 0x5763d787370f66) (w 0x1cdc0ae857909dd 0x9720aec7b30f5e 0x140c34083db8c02 0xa0c26b82770916))) (q (q (w 0x1dfc13bc1b7050e 0x1b4625588de89df 0x30c31b815d0009 0x237e2078b2e82bb) (w 0x2f5a504c2670f29 0x2e1e2918b158962 0x1f2c491891311bd 0x244e1428283170e)) (q (w 0x1f2c29186d1159d 0x24d45c689230df2 0x244c3bf8bb10cfe 0x1ebc06187bb02ba) (w 0x30e14282830c6e 0x1f1a034c1cb00d1 0x1cda0aec0c310ae 0x6c52087cb082e)))) (q (q (q (w 0xe6c1ef83d1087e 0x8641bc87c11796 0x1429a86a71102 0x4bc06a815d0f5e) (w 0x1be406187c70b7e 0x28e06187c70146 0x28a0e5c50316e9 0x1cda051c6f91742)) (q (w 0xafc1da84050012 0x28c08f85350d52 0x1f1c002815d0f5e 0x2b2c3e340098186) (w 0xf641e8839a8147 0x866121852082bb 0x79612981e504ad 0x29420abc3d702ad))) (q (q (w 0x145c06746378c02 0x5bc067467f8a1a 0xf5c1ec87c70146 0x55c07687948147) (w 0x47c15f8141076a 0x169c565807f002e 0x5c3e380ab0df2 0x30c00487b30146)) (q (w 0xd8422a4005800a 0xd8414e82dc8013 0x2ae0ce82548147 0x3d4061c2a10741) (w 0x42454b85c482af 0x1c640bb87370dae 0x1aa430785bf0b9a 0x5be178800b0f7e))))))) (q (q (q (q (q (q (w 0x1eec3bf8ab51761 0x9241c080d285e3 0x6a069c11d01c2 0xe6a2d3c3bb11b6) (w 0x6c5d545c586fa 0x47c16246d18f82 0xafc05185a691b7 0xbc2051c07f023e)) (q (w 0x2b2a178c4a1095e 0x134a2d3c7c10146 0xbc423f49138426 0xbc417249239226) (w 0x10a5c3c35b156b 0x9fc07881a51246 0x248e2d3800501a6 0x248c16484631235))) (q (q (w 0x2e1c3e082f105c2 0xd8455a49238b4e 0x34c56549239246 0x248c1528ab584fe) (w 0x2eca491c5a7000a 0x22455a4acb86fa 0x169e00285a71246 0x14d40b781650e31)) (q (w 0x5be1c38bad000a 0x1be238cc46308f5 0xa143aa85a702de 0x2d841cc416f8502) (w 0x26843d7475586f2 0xa0c06a8a3d0eaa 0x246a3aac2850f82 0x2ecc1fb851b05e2)))) (q (q (q (w 0x1eac15087550742 0x1f042d386f902de 0xb8a0b7c79516de 0x22416e45a78126) (w 0x19dc5d88bba8eab 0x1dfa491c16f0f8e 0x150c49189a19412 0x1eea491c16f0f8e)) (q (w 0x148c29287cb1486 0x1f1c14382831246 0x2682491c67702de 0x1eec26b848b036e) (w 0xa0c29185250f96 0x248c2a3853f050e 0x248e0b787c70cee 0x26860b7893f0f8d))) (q (q (w 0x13ba504c11104bd 0x1f1c2a3879504ce 0x26864d087bb02de 0x14fc4d085230f95) (w 0x1dfa4d0c16f0f8e 0x9a413386f9015a 0x1f1c3e588e50f2a 0x12b452d40ad82de)) (q (w 0x5bc3e389230cd6 0x2eec05684ef1342 0x2b60b787c71342 0x2e22277c49f17a5) (w 0x5bc3e380ad0af2 0x268600881209247 0x118c5ed82bd15f5 0x1514133877f14a6))))) (q (q (q (q (w 0x2f443dd852509de 0x1f2c49187af0f2a 0x5bc3e380ad0af2 0x5be1bf80ce815b) (w 0x2f3a277c4a70a89 0x248e33e84b1094a 0x9a437c8b8d1441 0x1f2a521c0ad0f66)) (q (w 0x290c2a1852304ee 0x12ac3bf87bb0f2a 0x248c32384b1094a 0x103c5908b8c9247) (w 0x1f2c26b80ad0f66 0x14fc29287bb0a46 0x220c37c4a439246 0x1eea521c9231486))) (q (q (w 0x148c29287cb04ee 0x290c3bf89230a7e 0x290e11d84fa84ef 0x248c13b85550f5d) (w 0x9dc056864084ef 0x31c4f1827e9247 0x2d241cc82e5007a 0x246c10883250636)) (q (w 0x1eac15089091686 0x118c3e08b7b162a 0x148c05687b31736 0x190c43c89230f96) (w 0xa1414184a5074e 0x1dfc33e8bb094a7 0xa0c1d38b150c8e 0x248c3e58523050a)))) (q (q (q (w 0x1cda491ca530f76 0x2b43d989230822 0x1cdc45d87ae8e6f 0xc9421a86d09247) (w 0x93c51e847f019e 0xa845208bb30732 0x23245bd46d186f2 0x149c36887ab07d2)) (q (w 0x248c2be87b30f2a 0x9dc05687370f5e 0x1e541188bc69193 0x248c4648acf0df2) (w 0x149c13b80ad0f66 0x8c65ca87370f5e 0x12243d582750cf1 0x1be411581b70da2))) (q (q (w 0xa0c13389b10efe 0x248c2be8527050e 0x1ecc39b87af172a 0x1eec3ca8277015a) (w 0x2bec231822a84eb 0x1ec3bf86f904da 0xaf41718091011e 0x1b5c5ca892304ea)) (q (w 0x1ecc118834b06ae 0x1cdc3d78527015a 0x8c61c088848457 0x149c57d8bd90931) (w 0x22ea13ac4a5057a 0x3fc12f427784ce 0x1b5e23182748da3 0x22f213bc4b104ed)))))) (q (q (q (q (q (w 0x26c05c473781de 0x19fe33f83dc8f77 0x1112464c1ad03d9 0x3541ef813511fa) (w 0x16fc4408bb30732 0x1aa435382a106f2 0x14d417887ab0f5e 0x2b43d988ed16d6)) (q (w 0x1f1c5b7822b0f8e 0xa8416d42f18456 0x248e15c82e291fb 0xed403f833d05b9) (w 0x47413f4a3d823e 0x10fc3d94a53823e 0x1fc0a04a5b815a 0x294c447827e956b))) (q (q (w 0x141bc80d310ba 0x296c20282f10df2 0x1f1c29a86a71102 0x1a744178b930456) (w 0x1e5411587c70a6a 0x104421f400587be 0x145c187aa94a7 0x1f1c140828507be)) (q (w 0x7140f840058456 0xbc40ab86f894b7 0x23b43d94005800a 0x2b611587c7015a) (w 0x141158b6f0f8d 0x163ca80ad0f56 0x2d42056c0f51179 0xdfc1db422b8542)))) (q (q (q (w 0x11ec587847685e3 0x38c56546f98a36 0x23b603f81468f67 0x224a567c1750285) (w 0x952587c23b09ae 0xbec21c4b1581ea 0x67407082549643 0x2d8604981469693)) (q (w 0x4fa5b5c22f11a9 0x21416e413f82ea 0x2dee425826096df 0x6c00a801f0c65) (w 0xb1c2cb4b878fb2 0x165e29683b5076e 0xc2111c22309e1 0x14b4550403186da))) (q (q (w 0x2e262648ba29543 0x1bee1f4854b0df5 0x5400d801f0cc9 0x3a42c94b8d8e12) (w 0xd8400d4b9386fa 0x212c12f4b9586b6 0x20bc41881111733 0x14ac1bf8b0c9737)) (q (w 0x22261fb8888961b 0xcac15a4ba18a36 0x20c44c8872e9747 0x60c11d8a1d0bbe) (w 0x99c3a682690de2 0x17fc49a881e8e5f 0x8fc46189509757 0x6140c183da9187))))) (q (q (q (q (w 0x229e4538a0492a3 0x8ec13e89051439 0x219c41249058e9a 0x209621189db0752) (w 0x28724edca93025d 0x2eb62f48a938476 0x293a5d8c57d0a81 0x8ec2648a1d1252)) (q (w 0x129c24f874d0ece 0x293e26b8486943b 0x4d23c0c0fd0f01 0x1a7a53fc53514fe) (w 0x42c4124bbb8f9a 0x2f1e06a89da904b 0x972443c8870751 0x1dd40c2818316e6))) (q (q (w 0x61c0c18a4e8eeb 0x2dce28f8254949f 0x2a4a5e7c11104c1 0x2eca4cfc5fd133e) (w 0x118c54a4bd186f2 0x25464a88674952b 0x22ba092c125090d 0x17ec2b14bd384d2)) (q (w 0x1cbe39788ba8bf7 0x1d9c264895108d9 0x1cbc0c38181095a 0x3544ab472f920a) (w 0x25465e786f0920b 0x1dac52788e50ef1 0x15e42a04957943a 0x25243b545418a46)))) (q (q (q (w 0x1de42a5856309ae 0x19f436489570a82 0x25265b285fd0c02 0x1bc4088899f04c1) (w 0x252413382690e9a 0x1cbc3af81850306 0x11b45d686749293 0x12ac3a687670992)) (q (w 0x255e0c381810962 0x150a355c6ab0bc1 0x237c3b5499f84d2 0x1dae29185250ef2) (w 0x214c3b58bb912a1 0x11b433a866b0c02 0x6040c281830992 0x1d8c397875f030e))) (q (q (w 0xa4459b41819292 0x61e1c6838b01aa 0x60e0c28183179d 0x1dac0c18bb90de1) (w 0x18fc31a860110a6 0x1d7c1f4836d030e 0x25243b189570e5e 0x6043b3819d04ce)) (q (w 0x15142898b14830b 0x1ac4f48698830f 0x16f4097813301aa 0x99c3b781830bfe) (w 0x1cbc3af8111033a 0x6143ad81870de2 0x1d9c4ab8267033a 0x2eb436441818302)))))))) (q (q (q (q (q (q (q (w 0x1bc20c2c1810e9a 0x177c41881831362 0x6043a689571526 0x25243b181850ed6) (w 0x213a0c0c72f0ebe 0x6043ba418387d2 0x13245dd85328303 0x6060c08750830b)) (q (w 0xb92378c7390bbd 0x11da397c4770636 0xf9c52547398636 0xab41a582da87cf) (w 0xcf422d474d8522 0x8c608e82308ea3 0x29223adc83b0b3d 0x11823afc17706ce))) (q (q (w 0xc9c4894287850e 0x11861bc8bc0864f 0x2dda02ac52500a9 0x9945a447638a4a) (w 0x61e13481868ecf 0x1eb23b5c3ed14f5 0xc34568476f81ea 0x8ce1198a6e8eeb)) (q (w 0x126a3bcc52d1571 0x1d9a24bc4970a1e 0xc3453e449b8492 0xc3e1f6830e8ecf) (w 0x1eb6170803f15f1 0x213e3c880910dd1 0x2b6a46fc0c11365 0x226c2a14913803e)))) (q (q (q (w 0x2dea2a1c26901ea 0xeaa4a4c831105e 0x207a4a8c375020a 0x121a421c12f1086) (w 0x444098492b9256 0x26ce08283a892af 0x27a608f811d0c99 0x28762f68651084d)) (q (w 0xe6c524c0fd15d5 0x45412282609497 0xfb44b5838a949f 0x24624b5c83710f2) (w 0x21e41c6838b005a 0x16ac06d49198302 0x2c922d5c1810b02 0x3840a14a6f81e2))) (q (q (w 0x3d41294a7d823a 0x105c20887ea9527 0x1cf4207874a9573 0x15a42904ab99572) (w 0x108c478456b8ad6 0x130447a48f18232 0x115a47ac529093a 0x46c2d547518ea2)) (q (w 0x13ea568c111022a 0xdda56dc217043a 0x19c1da4377878a 0x1741da43c580c6) (w 0xc4c4564aeb80b2 0x2c960c0846f08da 0x266629682bd1331 0xea259bc2a316dd))))) (q (q (q (q (w 0x158a5a4c10b0836 0x188415a4b658396 0x106420f88ac96df 0x42c0994b778302) (w 0x110c186843e96f7 0x270e0c089c2975b 0x16122c0c1810b01 0x60448b45858302)) (q (w 0x16460c08590922f 0x16324acc18112b1 0x604471458d8302 0x17d60c085f491c7) (w 0x162a4bac18112e9 0x6042d4458b8302 0x7de0c081f68b53 0x2b02456c1811159))) (q (q (w 0x6045264ac18302 0x360c0800c949b 0x2d7a505c1811415 0x176c0e041818302) (w 0xf2c21c4b5f8b1a 0x1f844e787e29777 0x2a562508a94939f 0x7d25e0c58d11c5)) (q (w 0x7aa5e7c4b10126 0x135c09241eb835a 0x16042d04bd788be 0x1704546458180ee) (w 0x16862c6895911c6 0x170629185251011 0x19a2546c1111085 0x1fcc00f80150036)))) (q (q (q (w 0x1bee20786fa97b3 0x121a5edc59105e9 0x180433b82610a0e 0x2f7e18c82dc97bb) (w 0xa6c5e58b7f0066 0x2f8e26788ac97c3 0x2f9608f8aeb0281 0xfbe2f5864f07dd)) (q (w 0x1262327c10b1085 0x210e29681c5058e 0x2f9e20684070c4d 0x2fa615180f30741) (w 0x158c0ea891f0d85 0x2fae2a584d7036e 0x2fb6211810b0751 0x94c5c0851f13c9))) (q (q (w 0x124a5f7c0f5166a 0x130c260849500ce 0x189c30c82b497e3 0x2fd6076872897e7) (w 0x2fde0a380c10291 0x161a5fcc54b107d 0x12ac23c4bfb89ae 0x130c25f81d50322)) (q (w 0x51c08f860297fb 0x149c4dd460397ee 0x3006255854697ff 0x11b2601c1b703b1) (w 0xf0445645f78bee 0x301e1f487d8980b 0x2522604c2ad092d 0x1cc0ec4c0b8222)))))) (q (q (q (q (q (w 0x303e51087a4981b 0x2d9a5b7c59116dd 0x24ca608c2610a12 0x18c4e64c1380c6) (w 0xe2c0168ad0939b 0x305e2088746982b 0x50407580df0515 0x7fc1204c1982e6)) (q (w 0x23544064c1b840a 0x1ff44468478983b 0x130c25f8209040a 0x1a74300898c983f) (w 0x308629a898d8d52 0x18040888a2f16cd 0x28be34e882f0d52 0x129c24a81df0a89))) (q (q (w 0x13045b5880d0a4a 0xb220efcc1b0986 0x10c42bb4c1b80ca 0x652611c4c1098a) (w 0x218c3d2402b8056 0x2dae5b5880d0a46 0x8bc3d28bfb183d 0x2dac40881df100a)) (q (w 0x2dae04782e283bf 0x18040db8a7704b9 0x29de34e86770d52 0xccc15985910c41) (w 0xac408d89c4983f 0x7fc0ef8240938b 0x12c460e41df840a 0x7fc0ef8241045e)))) (q (q (q (w 0xf942ae41df840a 0xa5e14b82418a9a 0x14ca612c4c909f1 0x144c1284c2794ee) (w 0x81413d8c229853 0x2802615c52b0412 0x17d43424a0180ce 0x30b626d88ac8d0b)) (q (w 0x11e2617c5230ae1 0x24ca618c4c3097e 0x1304292849517e2 0x1e925f8c4c3040a) (w 0x4445104c3384ce 0x20c448f826317fa 0x8ec13e86050c12 0x44444f853e97fb))) (q (q (w 0x20c4429826317f2 0x1c2411d827d0c0a 0x20140db87a504d2 0x151c619878f17e2) (w 0x212c35f8566986b 0x135c2078111171e 0x2ff60db8bfc971f 0x151261bc2670f1e)) (q (w 0x6440f64c398a46 0x144c5fa8bc49877 0x26c43d24c3d8f4a 0x30ec2364c3d987a) (w 0x13245fd823b0f1e 0x1b0441481df08be 0x30c20efc54b107e 0x1ff43d2878f033a))))) (q (q (q (q (w 0x98c0d681df036e 0x44441f86c90c02 0x149429388050fce 0x30e4408854b0a8a) (w 0x30dc0efcc3d0e12 0x30f438485790fe6 0x130c2608b13100a 0x2fea61ac7a5186a)) (q (w 0x1e3c4028c378476 0x20440ef826717e2 0x2faa61cc7a5186a 0x2fc43c788050476) (w 0x30d440881df04ce 0x30e43fe8c310322 0x19bc26541df8f4a 0x1abc35a86b70cee))) (q (q (w 0x1cdc39444cb88be 0x1cde1ef83e90fb2 0x207a5f5c36d0715 0x23943f94ae995d2) (w 0x19f4362883e97e3 0x105c3a34c318a96 0x77c258878e986b 0x30e45fe87a49873)) (q (w 0x2ff60ef84a5100a 0xd342a682331159 0x12d44c3883906a6 0x2d02119c4c90f82) (w 0x11ac0a2866b01fe 0xe6c14882d706d6 0x1ca460380ef0742 0x132422f823307be)))) (q (q (q (w 0x301e121825c9683 0x2ff43848c171681 0x12ac3fe8c390476 0x77c25288050fce) (w 0x5cc1ff87c49683 0x1e94394898301da 0x262420283570dce 0x303c38487370466)) (q (w 0xc1417e87730992 0x10ec61c823b039e 0x12ac3fe84a5100a 0x2d0429383a303be) (w 0xbf62be88ae8467 0x2dea119c23317e1 0x1afa182c27d0b12 0x162640e88491096))) (q (q (w 0x30c452246bf8222 0x1f165fd88048e6f 0x1f144c1c4a503bd 0x8cc4088c390476) (w 0x8ec38847c58ffa 0x8cc4088c391683 0x77c3e2849f100a 0x824102827a8467)) (q (w 0x14f429d88110ae6 0x130426281df0466 0x8ce61982328a77 0x8cc3c78c370a75) (w 0x1ff2119c983100a 0x77e0ef82330956 0x4ba119c40f129d 0x13842b0453b8206))))))) (q (q (q (q (q (q (w 0x174c0ca44e18826 0x15ce1f28ac88ac3 0x15723e2c0d70261 0xd9c22a494f87da) (w 0x25d40da89589307 0x2ff611d84fc97e3 0x1d1a607c111103d 0x14ac6114c338216)) (q (w 0x30e60db88049847 0x30ee2a683c10ab9 0x285260ec1df1839 0x30f621f844307c6) (w 0x416082810f0b21 0x307261fc1b704c5 0x1a7260ec78f0476 0x203438485351736))) (q (q (w 0x86412f4c4183be 0x13141bc890d01fe 0x223423e42198986 0x9ec61147fd8ffa) (w 0x214c40e888d9022 0x82410285350d3a 0x203462087e70fe6 0x241c3d24c2383be)) (q (w 0x10fc3ec83df0e52 0x220462087e715c2 0x203461185390d4e 0x1344ac4c2383be) (w 0x1340258c109883 0x305c6114c118222 0x132414887fc982f 0x8141e08c3b1592)))) (q (q (q (w 0x307426184bf0412 0x72c4b544bf9846 0xcc460889590c4e 0x3640888b670266) (w 0x308c3e084b501ae 0x20bc35485bf0c02 0x1e9425f836d0d3a 0x14e434f8879106e)) (q (w 0x72e0ef880d0e12 0x16fc0e58c33025d 0x1c243f385390d52 0x175a0e5c1df101a) (w 0x289c00645a98b52 0x4bc09980251822 0x16fc30087c10222 0x14e434e882f0d52))) (q (q (w 0x72c0ef880d0e12 0xc3427b41cb8fce 0x1a7c41b84cd0aba 0x2d722ebc6a50d1a) (w 0x253c456470989ae 0x12fc46a823709e6 0x77c40687c1096a 0x12d410c87d8896b)) (q (w 0x2fe426e88050a5a 0x152c61184050ac6 0x180443c883710a6 0x14cc354869f0d3a) (w 0x22340e581df101a 0x72c3f98209040a 0x8662d481c08397 0x308a0e5c1cb0f49))))) (q (q (q (q (w 0x72a25ac1cb186a 0x15fc2b844bf982e 0x12fc3f3852b09e7 0x130426284b51022) (w 0x72c21d8c23080a 0x275c41f41cb83be 0x12fe52b8b3e896b 0x20343a384230232)) (q (w 0x29bc30145a983be 0x1e3c0bc808d04ca 0x20343b6823b0dce 0x183c13e81cb03be) (w 0x16a43f385330d52 0x25aa2d4c1df101a 0x2fd40e5460386da 0x1ff601b83a08f83))) (q (q (w 0x16a63f985a90f49 0x1e3c0d6806b1299 0x25360d68262911b 0x201447a82d50929) (w 0x23c37382391806 0x8243b984c103fe 0x7fe03581cb0986 0x75a373c1750e51)) (q (w 0x14a440281b71466 0x1ac44681ff0a26 0x14cc35485e90f82 0x75e3c781df101a) (w 0x5020ffc6e70395 0x7fc3e081cb03ae 0x98c24e8c3883af 0x13042628577013e)))) (q (q (q (w 0x1b9e07f878f0986 0x1b9c2948c3f1009 0x27740188405055a 0x1aa430085a91022) (w 0x1e3c0ef880d0a66 0xfe4394403181fe 0x125416683a10dcf 0x130e26184c1093a)) (q (w 0x20140db8a050e8d 0x1b9c1cd44c38986 0x1f6460984c30a22 0x8143c781d70062) (w 0x14cc35486010f82 0x16a440881df101a 0x99449240318fe6 0x1f040ff803103af))) (q (q (w 0xc63d287f30396 0x20440188c2b0fcd 0x22b2018c7f30b52 0x212c35641ff865e) (w 0xd52261c4110232 0x130c3a3435587d6 0x1aa434e8601105e 0x77c40680310a72)) (q (w 0x1b9e0df89c48b53 0x1a9c4408ae10061 0x1f643dc80ac8e53 0x16a43f381cb0e52) (w 0x1e9435388810062 0x72e0ef880d0a72 0xb720efc34f1159 0x1314533434f8696)))))) (q (q (q (q (q (w 0x10142d487e70982 0x105c408827b0396 0x72c10482050e8e 0x8fc13e40318062) (w 0x1b408781308397 0x13402981d8840b 0xcb427d4209856a 0x1342c0427b866e)) (q (w 0x131608589da8983 0x4142c882b10755 0xa4c18a838a820b 0x43c0368132862b) (w 0x1ca608889dc8b53 0x76a3a3c11113b5 0xa449047738476 0x2d8c1d581310662))) (q (q (w 0xe341c78311103e 0x120c131478f86da 0x2dbc328842716ca 0xbd2328c3310b0a) (w 0x106420f854b0c06 0x7460e889f28f4b 0x286a3dcc3331485 0x12ec34a47c18476)) (q (w 0x5e43674695897a 0xcac19984f68fb3 0x1fce26f85668fcf 0x20161f683e50c4d) (w 0x1572406c1b704b9 0x17a43b948118a06 0xbd418984fc8ee7 0xc2c2224313942a)))) (q (q (q (w 0x23d608a8a24911b 0x203624485071019 0x1a62105c0310415 0xc448d46998062) (w 0x5601880149237 0x7a00dc0310035 0xc455d401f8062 0x28e01880a2929f)) (q (w 0x1b5a13ac03104e9 0xc45ca46d78062 0xc60188912938b 0x1f32489c0150d05) (w 0x132423949d7937e 0x28ce21186ee944b 0x290e1b0835b148d 0x5400f801b0cad))) (q (q (w 0x2aee25482da94cf 0x1a7a5cac19514c1 0x275e264853113ae 0x7c489c01b1225) (w 0x6340c4825497eb 0x11ec28e8256982f 0x5400f862a983b 0x256408d8a789847)) (q (w 0x30ae47188f511aa 0x1cca619c0970085 0x1341d54c359426 0x18046154c398b22) (w 0xe2c0168a6d0d52 0xdb4298869f10f2 0x10345f3862311ae 0x1a7c43c8a6d080e))))) (q (q (q (q (w 0x1a9c440888d0a62 0x14c434f88790716 0x30e45bd488d86da 0x29b61b680d70216) (w 0x16cc53688f501b5 0x36e0028a1d05ea 0x10842d9cb670ddd 0xe2c01680db0662)) (q (w 0x18042df869f10f2 0x1a74417888d0d52 0x36e46b836d0a62 0x3044536c18116dd) (w 0x35c099836d0756 0x18040028ad10dde 0x1a7441786a90b7e 0x1a7c43c838b005a))) (q (q (w 0xbb446b836d0a62 0x98a06dc0db0836 0xeac47a85ab00a6 0x1aa4300800515a2) (w 0xe2c016869d105e 0xdb4298869f10f2 0x36e06d812911ae 0x109c329861f1855)) (q (w 0xb430185030d5a 0x21e41c582e905ce 0x223406d800506da 0x14c434f86a90c02) (w 0x5d449240db91ae 0xba6356874a85cf 0x1c3a213c76d0da9 0x5cc36745ab919e)))) (q (q (q (w 0x36a30fc3570e1e 0xdb45b4465387d2 0x20bc1b685b2911b 0x287419885370d3a) (w 0x36c1f683c1000a 0x8742ad84f88b67 0x233e50288ad14f2 0x1aa435286010d1a)) (q (w 0x1421081190a62 0x16cc06d83c107da 0x75c61a45b38ca6 0x194c38785ab01da) (w 0x1db43ec41d78b66 0x5cc3b686de8ca7 0x10841e088ce8fb3 0x1aa4300811907da))) (q (q (w 0x75c29b86a50d1a 0x1e220ebc0db000a 0x46439a48cf852a 0xbd456d85f491af) (w 0xd2c39a8421140a 0x1a94300868d08aa 0x1c5c0ba85370d52 0x10141f483ed0f3a)) (q (w 0x1e5406d83c107be 0x4ba06dc5b303ae 0xf0450e81d78216 0x1b4a2d9c3ed07d2) (w 0x1ac1a749259306 0x27721a7c1350886 0x245606d8729122a 0x82568c3e9156d)))))))))) (q (q (q (q (w 0x2b6e00a801f0036 0x1bb407280f70cc9 0xf262a683c896d3 0x2eba615c51d08f1) (w 0x3b43874c3981fe 0x30d608c8c351872 0x46461a82650e65 0x277446b89dd1426)) (q (w 0x1b3206dc0db122a 0x308a366c17502f2 0x8dc46a48d78036 0x7042ee87a4922b) (w 0x98c241821d00a6 0x17761b683ab16ca 0x36c611c4230e65 0x27443994c359426))) (q (q (w 0x176c30e82b49873 0xccc241821d0382 0x214c5098567131a 0x20bc1b683a700a2) (w 0x36c4ee85310d3a 0x164210ecc3500a3 0x17722edc0d701b2 0x214c417869f1426)) (q (w 0x1aa430088570d3a 0x36a2eec0db0a62 0x215e2ee81111466 0x51a519c4df0ac5) (w 0x3fc39f80930ca6 0x108c42b82650bba 0x87610e80db081e 0x1422eec19d0e31)))) (q (q (q (w 0x23c439a4051843a 0x1a74417885300a2 0x13e2028c0db0a62 0x214c2b140db89be) (w 0xb9e07682e6843b 0xfa439387f10246 0x1e3425b83a30aba 0x1a7c41b87a31426)) (q (w 0x194e02884bd0a62 0xe3c3fd80d50155 0x3b45d740ab9562 0x1c9c3a284c50e0e) (w 0x20dc25b855d0712 0x12f431282430156 0x1a7c43c88290976 0x14c41b68a130f1a))) (q (q (w 0x194e32980510f46 0xe245588ba50ff5 0xa4328471981aa 0xe3c09884c51822) (w 0x12dc2ae83e90e32 0x223408887bf05e6 0x1e343d182650e0e 0x1aa42df86011426)) (q (w 0x20bc41b882910f2 0x914121869d10a6 0x194c29b869f0c4a 0x14425d836d097a) (w 0x5e7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1013431976714674336),(6,3099350253504691224580),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,85771705958532),(21,160531382312981),(24,981897982156251301),(29,108313439240333),(39,1612345298225651719),(40,66527567732821),(42,9187550532977523703905),(52,569512266319569475458969960583),(78,8117490718327281188997),(79,105014636109975),(81,1031448024155627655),(85,59157542287310642830323116788148748356),(86,990910129817165977),(95,130869245464505973024653331),(97,125908847075476),(103,1108007568553951367),(105,968373436022988947),(109,1657394489108856879),(130,8296352310013454361379438493581316),(145,14362542231),(146,4685968447312663134246),(147,14362534021),(150,1535741218305245192),(159,68008866462291280396451976),(171,1031445275242569881),(174,120410818699412),(183,1108007568822427783),(192,767554864691482088615532609540),(193,1531277205459083284),(194,66527232229412),(195,9187523500931043066009),(202,160531382312964),(211,810742502202318980),(212,1026915284316102788),(213,1026919682362613892),(224,10847144907794660253702),(228,125355601207437),(229,2621457),(230,126455515504774),(232,108202919603131817482592293),(233,1121523314164293758),(235,1261055726500126740),(239,262472608100405039659508678673),(242,1049438230926401684),(245,6789194545579271716903),(251,26911522862),(255,33551602609418087808122926),(258,10330568516986596392967),(260,98538375230493961503506473),(261,102266259734690),(263,139654822838458),(268,3911169136079868846086),(269,1612464595372122159),(270,227057674961006),(273,139654017433777),(274,1035944471051493460),(277,125908847091925),(280,127008022667411),(281,12618144956902162350105),(288,208914457780309),(293,12081062043),(313,122608030015634),(314,1121523315976626344),(315,136903627546793),(317,202316515500080),(319,80273342496835),(323,224307217989731),(324,887298196832829572),(325,896305396087570564),(326,950348591616016516),(327,124804368744580),(331,114859906839988328357994500),(332,1459221259950268420),(341,1026937276964839556),(345,1468220762757849094),(346,1468229558850871302),(354,999917328668999815),(356,1035945575865442438),(371,8301863595017879396505),(372,1396255530918010930),(373,544991086826258468),(376,1108007568822427798),(377,66526829535317),(378,15053020595190753755202),(380,923326993851793540),(382,1144051209583911096),(383,932334193106534532),(385,986377388634980484),(386,391839557940879368),(387,119860593524899),(391,1711554781082427469),(393,8276134274198908866357629110730800),(394,107606942186589563183054925),(403,1941645),(412,153934379556871),(423,871594419770074149619782328340),(426,193520556679185),(443,14757823148216879308818),(450,981902380739747986),(463,8117535783463230546077),(474,122060220711062),(477,123709488226454),(482,122060220457095),(484,15385007946422381330458),(493,29058547750),(496,1585320401255964703),(499,193520556744781),(503,262472305979671137239970709570),(513,633893310382804293647429370012),(531,12080775289),(532,2555846082063747991168796903096350),(560,1121518367436087446),(562,15436906723),(564,124825612720333226129113125),(582,1116958680835891208),(583,118211795779732),(584,3449113),(587,1071984270166769830),(589,1031423831812808851),(602,14094924830807067254854),(607,69827109306390),(608,21460868448531279285133316),(609,1540401503373287455),(610,544983385748217876),(613,14056914439506230026281),(616,4807505549463016331527576549130372),(617,15906472108),(624,14093884496543895789647),(626,13503584176538181550126),(630,139654017630414),(631,1121531562649125033),(632,139654017433774),(633,77078245489497428155171038),(645,21475172369),(669,153933305774099),(672,1148554809748234424),(673,1153058408100176025),(682,140754200363223),(683,108312969494662),(688,222104033468420),(693,9482775003198496850098),(697,186923084324932),(698,77380661420849021262217422),(704,19948751844240868136501252),(705,176478126571600),(706,1769950938648330244),(707,69826371166256),(708,69825297309718),(709,26106216494),(710,1823994134176776196),(711,26389956968468),(712,1842008532686258180),(713,7748447747163028619411),(714,229256362557532),(715,8523395679379461947524),(716,391859901523345433),(717,1445714860523782161),(718,1144038015243034750),(719,1720444884832018526),(720,47522051017488660185159772806165086212),(721,3252489),(722,3350793),(723,1044949476048183449),(724,1261055727171215367),(725,88520954478622),(726,3252501),(728,1121523315238346888),(729,381137188442555346209254504833226765443092),(732,1396233538000699417),(734,3514649),(735,3547417),(736,136905774579814),(738,120960574455955),(739,3350811),(740,3383583),(741,2547999),(742,3547423),(744,3252517),(746,479135186944389064836617607713143665238047),(747,207266130018381),(748,3252519),(749,15089819494548301324294),(750,8560329707622390735017),(753,26391030841352),(754,163279154626568),(756,3547433),(757,14352044320389790793794),(758,14499618272979467206722),(759,1715922041267961924),(760,14794766178158820032578),(761,14361501719),(762,27448393774),(763,32644723813277031559643172),(765,170982581944430),(768,3547447),(769,1878068120661958733),(775,3547457),(776,3187015),(777,3252549),(778,3318085),(780,3252551),(782,3318087),(783,725163659156398110),(785,14942340130748496445506),(786,1878068121400131634),(787,14610298737421724516418),(788,80273342496875),(789,756685010740740136),(790,1026900988382969956),(793,954843394345042004),(795,238047623110681),(796,3449173),(798,3514709),(800,17248813183),(802,3449175),(804,3800421137436423536662),(806,1143994578694602878),(807,3468379745756301697044),(810,963850593599782998),(811,1035908187637710950),(815,101716705206406),(817,66526963794000),(818,684627416702812184),(820,1008886589873487968),(822,1878056576460955716),(823,3449189),(824,3481957),(827,3383655),(829,3449191),(830,3481959),(831,67103500542410881387151495),(833,98965845491844),(834,24629821486),(837,3022969),(838,3481969),(839,136904701681848),(842,227056332455986),(843,657604719426961424),(844,9187509997278986576008),(845,1031448572636463213),(848,1148541614467727510),(849,1117012568181407864),(853,1337628469735735332),(854,170430141186079),(856,7674552683927042113669),(857,23018749974),(860,235303676452956),(862,227057674731558),(863,69825297309721),(870,123705863905296),(872,20804984882),(875,1121523316177952936),(876,828761848245551251),(883,1612476689999912967),(888,163280832479254),(892,70126147096801536703266948),(893,572017632325853269),(900,8523817063),(904,8523669552),(909,122407650373614628820762655),(916,544987237797503001),(919,8560320698774472654984),(920,80273342496798),(923,69825901404230),(924,8560320698774741164228),(931,66526292156436),(934,127548785221701),(936,1153045214430617760),(938,936857587298803845),(940,126455917830255),(941,1616862093402497118),(943,1013406683718885509),(945,9224493560170953719986),(947,1711563578249191501),(949,229254953082957),(950,991249),(951,66498779207020608142491780),(953,238047019171848),(954,549494686453735501),(955,1116972980930379896),(956,77682892794679637919309990),(960,7859141737249454235781),(967,465562775817001839479646700767038520082452),(971,7859263343234412232836),(978,1032565307883558269957058502722),(982,8560316187477793742984),(984,572008835561725974),(985,125908376821907),(986,136347495112727),(987,122060220342407),(988,1657368648639635497),(989,62871706577752443885592712),(990,1445681871416770596),(992,24696938537),(993,463897152649945113),(994,10330559500991047294984),(996,1535786853340037188),(998,1878060425020145700),(1004,8264866510883817201760),(1011,202317387915335),(1017,210015244501039),(1022,990909025943101573),(1026,14610298739071461736514),(1030,13209264929290070597670),(1032,208914457788467),(1034,12618036870511105556559),(1035,2892073),(1036,2892057),(1037,828761848581169285),(1038,25636626526),(1039,1540282755446382614),(1040,6383316631413488566420),(1041,12064648055249806393410),(1042,572023678968258585),(1043,572016533216935984),(1044,3416421),(1045,4058770140507771895876),(1046,1148536116574019782),(1047,3383639),(1048,3383607),(1049,20892398829588),(1050,210015244525599),(1051,3416445),(1052,549498534677430364),(1053,3137895),(1054,153937466564628),(1055,210015244730471),(1056,1153061708313116883),(1057,8560329705974398263431),(1058,20804755478),(1059,1720545490481430550),(1060,188574767759382),(1061,1540282755446104086),(1062,3579091736498750930966),(1063,1116968032187777040),(1064,1148539965200285846),(1065,3383679),(1066,3137917),(1068,572004986935042070),(1069,69824827531295),(1070,117112082702469),(1071,549498534341771312),(1072,549499634927239248),(1073,1121531562716209321),(1074,1612349146651205702),(1075,3137657),(1076,990909030104211609),(1077,140754199969961),(1078,140754199847065),(1079,12950091770787864870978),(1080,3579091739247999860758),(1081,68916594074382001775902852),(1082,101715094208552),(1083,1544791303614152742),(1084,3416405),(1085,3579091739247865643028),(1086,1062975421309026473),(1087,9076843046387410722982),(1088,3514721),(1089,1153058409375146137),(1090,127008023134358),(1091,115465033918161135642271766),(1092,123709354033357),(1093,3506224),(1095,122060220317831),(1096,140754199945385),(1097,69826371108912),(1098,3221536790),(1099,10268876884),(1100,86321931657246),(1101,135802035544212),(1102,120960574922900),(1103,136905774579798),(1104,756688860037677096),(1105,210563859578960),(1106,3023207),(1107,47831977345055),(1108,1143998427991883860),(1109,196270073970736),(1110,3911115110478942584878),(1111,140754200223928),(1112,101167217746067),(1113,117110337872019),(1114,176473696837640),(1115,136905707946153),(1116,968383332164452484),(1117,136904768676024),(1118,120960709206164),(1119,70125040170545079710187655),(1120,3121529),(1121,6510329873),(1122,127557107761288),(1123,30528992889958886600376340),(1124,8560118009301034106919),(1125,3137584),(1126,9445854497302006636713),(1127,8412471949082828800005),(1128,3449209),(1129,2629753),(1130,991280),(1131,981897982156013608),(1132,1013430876867518624),(1133,999917328669024391),(1134,8301741982433502462088),(1135,1108003719121903763),(1136,210015244525659),(1137,27112849454),(1138,140204444491960),(1139,1121523316177813670),(1140,1040432680804884615),(1141,9224371956933029240979),(1142,828750302635278471),(1143,210015244632158),(1145,574470978943998031080725840005),(1146,20804460563),(1147,9076816019291618558130),(1148,117111746961556),(1149,127557309071369),(1150,1044961021927227590),(1151,1121512867863625752),(1152,210021687222394),(1153,828750302903738501),(1154,574473397570256378650855964757),(1155,990910129817165981),(1156,1044961022799683748),(1157,101716906410025),(1158,1108007568553975958),(1159,127552476291141),(1160,66498963696978244131782802),(1161,981897982156112018),(1162,991279),(1163,262468981064678267941168398340),(1164,8458027275819505234364740457873414),(1165,1044961022799610052),(1166,8744801638214412869768),(1167,3449129),(1168,262473514794756239832709087236),(1169,1044962121103302792),(1170,68010268698575905854128144),(1171,2302000),(1172,2924841),(1173,1612459098283761702),(1174,572024229395677276),(1175,9408947487359716966578),(1176,15385071001765033975876),(1177,95668787273862),(1178,3514711),(1179,3210102802481169088534),(1180,226505905651804),(1181,4686022493256701829161),(1182,208915732987996),(1183,140754200363239),(1184,3121509),(1185,109413085282471),(1186,140754200355045),(1187,2621481),(1188,1860038328989302806),(1189,1148555905367113890),(1190,20805115926),(1191,8043748802220791185540),(1192,1540278906014343187),(1193,3407920),(1194,1771072099553237975048),(1195,1261055726097432584),(1196,1787965337157812228),(1197,8560320698775009263749),(1198,208915397386332),(1199,195719982784580),(1200,98964570120287),(1201,1585366033404534876),(1202,572010484829167686),(1203,1540278906014556182),(1204,572017632325533727),(1205,1878068120527716429),(1206,1531305793096949828),(1207,9076811512392852299974),(1208,17249058913),(1209,1878060425020145732),(1210,26575978542),(1211,1720545490481061935),(1212,1711538289951604774),(1213,4501491993328126410772),(1214,14021056779272367808532),(1215,1855542426279256084),(1216,486439342995562516),(1217,1013431976714305681),(1218,1121489226686472340),(1219,3984933620768339263536),(1220,486442092244631600),(1221,12079800343),(1222,207266465431590),(1223,8117288054694178070661),(1224,170426852696089),(1225,227051701526553),(1226,176474166648857),(1227,26390829457433),(1228,127008694296791),(1229,20892398829576),(1230,2793753),(1231,1153058410314768537),(1232,83573018247301),(1233,391859901523238932),(1234,210015244525655),(1235,3394583760612538630164),(1236,193529012559964),(1237,79171347423262),(1238,27917598742),(1239,15301713950),(1240,1121531562716209305),(1241,12617996332616565071891),(1242,1044961022799618212),(1243,101167217917973),(1244,120960574455877),(1245,136905708314808),(1246,9445746396066401747101),(1247,101167217672229),(1248,139654017376430),(1249,4685972950911753486402),(1250,123709689569415),(1251,16711999672),(1252,4058770141607283261478),(1253,197370861011054),(1254,828754151395762311),(1255,70125593703468927250366550),(1256,210015244443679),(1257,196270208417840),(1258,4058770140507771633700),(1259,6789217052029650509916),(1260,9076843046387409543207),(1261,66522131382292),(1262,544987237797502998),(1263,8523817054),(1264,1035945576267300947),(1265,9076843046387410083975),(1266,959382182505652377),(1267,124806919266468),(1268,9371914347487110922366),(1269,968391031027835033),(1270,1013430327111630998),(1271,572016532478623792),(1272,1148541614467629206),(1273,1612349146651205670),(1274,1044962121102721159),(1275,1612345298226036774),(1276,684626311486185496),(1277,1153045214430232671),(1278,959382179284066437),(1279,25636626542),(1280,1108003719927357575),(1281,69824827228191),(1282,170430141087775),(1283,3394583752915957235732),(1284,170430141186073),(1285,1787965337627713540),(1286,126037305911851280644087876),(1287,1612358492500041769),(1288,3547177),(1289,991273),(1290,15053020599039849799746),(1291,1612349146651205673),(1292,1261054626988498963),(1293,24696938544),(1294,2555846082366163931527589801771038),(1295,936857587298787463),(1296,8412530502476195242009),(1297,99516809379987),(1298,195719848296484),(1299,20803952659),(1300,544961945942654984),(1301,1531277205727518788),(1302,1585336894333083733),(1303,207263780880409),(1304,414377897042845716),(1305,210015244730415),(1306,990909030104211613),(1307,1612345298024710185),(1308,1612345298226036777),(1309,1720444884026662943),(1310,7933032305682778628231),(1311,123323420585954960334340162),(1312,140202162667727),(1313,1144038015041675390),(1314,1612358492500041798),(1315,1144034165945630846),(1316,7859209291242790887558),(1317,66498779337645340180627590),(1318,119996218156275477900419097),(1319,170430141087763),(1320,170427658002457),(1321,1585320401323089951),(1322,2924592),(1323,227057674731542),(1324,194072325898262),(1325,70126220762165797121491079),(1326,193520556744784),(1327,75264192551169895716790429),(1328,1878056576460955684),(1329,9372022477312031572104),(1330,25502244956),(1331,1035947774888738918),(1332,127008492937429),(1333,9150400304462475493524),(1334,51509734965223584148987764362795073540),(1335,6789217058628868120709),(1336,1720444882952527919),(1337,25636626539),(1338,195720251220004),(1339,207264854622249),(1340,170427591024662),(1341,1878056576125411405),(1342,7932928713543084351635),(1343,66522131365896),(1344,1261054627659587589),(1345,1040449725517054102),(1346,544994935452770340),(1347,66522131382280),(1348,20804558870),(1349,1603340847884836932),(1350,423386199433093140),(1351,1603336998922854436),(1352,10551960975468025602070),(1353,959367887847833753),(1354,1108016365720871127),(1355,21475221521),(1356,99517749035029),(1357,27716370454),(1358,8120508433),(1359,10920927381589449711621),(1360,127008023158934),(1361,10330595562776569258006),(1362,235846922059796),(1363,1026937276494618756),(1364,122060220710935),(1365,118207567093831),(1366,118210788319255),(1367,1720444884831969359),(1368,195720251220036),(1369,8265123246852728389780),(1370,720660063086346375),(1371,66526963810396),(1372,139652338819167),(1373,1040445876421034153),(1374,114907086069852),(1375,194065480204296),(1376,222108462751785),(1377,981902380337037398),(1378,119688342092277903713206338),(1379,29058449430),(1380,1531274456948449348),(1381,125908376780947),(1382,176480139853846),(1383,8301863581822666064020),(1384,66526963810389),(1385,1468220762757849127),(1386,1873554076412198950),(1387,122060219670551),(1388,9076798001593969737874),(1389,119860593524892),(1390,633902378211985201893505482950),(1391,2941239),(1392,193520556818517),(1393,12349513891),(1394,116010826244244),(1395,117110136283270),(1396,267425577478572633411377725462),(1397,122060220211335),(1398,118211795656837),(1399,208914457788507),(1400,56628070391830),(1401,1607835650211070020),(1402,1044949476047986823),(1403,1044953325009772679),(1404,8560316187477793636484),(1405,74357498236005667501834374),(1406,1288081172555046926),(1407,1044957722989609096),(1408,127557309087877),(1409,8560316187478465282246),(1410,8560118005444689321993),(1411,959382182505652371),(1412,828761849185075237),(1413,1585320400517718047),(1414,140202431144134),(1415,69825901346857),(1416,616568497283720817802066059390),(1417,9408961004756541432034),(1418,7859141737249454194841),(1419,959375034069352613),(1420,1153045214564835488),(1421,572016533216919632),(1422,828761847977156741),(1423,188573627023440),(1424,1144037465621381325),(1425,233653603532848),(1426,7220800292717316084018185651994660),(1427,7342560826347343609896),(1428,1657384043010195473),(1429,7785255666367503343748),(1430,3579082729299630088214),(1431,210015244574814),(1432,1720444883556900895),(1433,1049447026616762533),(1434,828750302635262087),(1435,959381083127947397),(1436,6198813158030546354216),(1437,188574767833182),(1438,1585320400987488287),(1439,3375225),(1440,8523669545),(1441,1121526065091354820),(1442,1108003720128938134),(1443,6678478045741919027240),(1444,12617982821817683009561),(1445,1121527164602982497),(1446,1044962121573073092),(1447,4686022493257306194000),(1448,120960709206212),(1449,125908847075538),(1450,32644723813297375276466196),(1451,1445703314645237782),(1452,1603340847884836900),(1453,53332421566486),(1454,8523817070),(1455,252559716987521837668862312452),(1456,828755250907390102),(1457,1531276106215890964),(1458,1720444884764966934),(1459,1540278906820018201),(1460,815235105438089240),(1461,1044949476048052369),(1462,2924665),(1463,30830486412040401280090116),(1464,3088695),(1465,950360688592978068),(1466,8120582166),(1467,38387305910397901178683438),(1468,1914086473058533417),(1469,1261055726500126728),(1470,85222352937094),(1471,120960574963845),(1472,887310293809660038),(1473,544986138151632964),(1474,2809904),(1475,981901280825409620),(1476,66527232278596),(1477,1013427027905642644),(1478,981897982155882520),(1479,572013784035155993),(1480,140204444549345),(1481,959366236768223379),(1482,126041290048281032224210948),(1483,9408960997606225674392),(1484,1540401503171960854),(1485,227055460081689),(1486,436899747228958751),(1487,120960574529669),(1488,124809670992077),(1489,1468229559052197894),(1491,1148545463832297679),(1492,1031423831812808852),(1493,1400671166997897238),(1494,193520556818509),(1496,9372067521007168782520),(1497,125908377288852),(1498,1044962121572974728),(1499,140754200477925),(1500,136905707823257),(1501,1144037465621504206),(1502,9445746397715132317841),(1503,1108003719927685270),(1504,3911007006491806842884),(1505,4685909895569301823513),(1506,1121495824964198548),(1507,81921736646678),(1508,17181909223),(1509,117112082899092),(1510,1121518367436087431),(1511,9187307307807158861977),(1512,125908511531156),(1513,1153058408234393753),(1514,423365854844108825),(1515,572013784303648806),(1516,1008926177124515936),(1517,262470492037476332790507159556),(1518,15976740414958627766294),(1519,995408230879887496),(1520,959382183109771397),(1521,32947139749155317058388014),(1522,8191322730618124664967),(1523,119687567288493311217205314),(1524,120960574496901),(1525,1531274456680013892),(1526,12618144951404268347417),(1527,959367887847686297),(1528,32038969397193528255332356),(1529,262474119257666047147430658054),(1530,119860593524916),(1531,828750302635253896),(1532,25636626535),(1533,69825901404208),(1534,202317387923497),(1535,136904567349432),(1536,140754200338616),(1537,1333122117772058632),(1538,32040039520039329344274478),(1539,20805214246),(1540,1071984270166507591),(1541,1860038328989302809),(1542,10920688686960707051537),(1543,1540282755446382617),(1544,12618969110132251762695),(1545,95668787273879),(1546,841827035218026043280617299989),(1547,101167217795220),(1548,492749102924242514252317917318),(1549,1035945575865442455),(1550,8560320682280187363476),(1551,33550864654078496276004868),(1552,69827109306406),(1553,756674562762661928),(1554,202317522313264),(1555,66527366266921),(1556,135802035544228),(1557,1062977070777655460),(1558,33551602667969830900564034),(1559,9445881521099935432926),(1560,24093122663),(1561,59243416400319521383055493),(1563,69825901404201),(1564,1720467425155801128),(1565,208914457813083),(1566,15054128489496455135298),(1568,14647034586384019038212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752872,get4 s2752872 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752872 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a414a85dd0ff5 0x121c148880316de 0x90c12d83a70156 0x20a4312882f0cee) (w 0x1a7408a811b10f2 0xdb429889dd0d3e 0x12ec25c82ef097a 0x1ca438382650f7e)) (q (w 0x1443c687a305e6 0xa7c16e40519426 0x42c42c40ab86c2 0xa7e2bc886a84b7) (w 0x21e432e8a530e69 0xbce42d874885df 0x231a1d3c40f0f61 0x944129819101aa))) (q (q (w 0x8fc42781f28977 0x1a8a328c1cf045e 0x267441e465387e6 0x2d9a38cc36d071e) (w 0xcc41968337163e 0x2c145024729943a 0x16d4300827d16f6 0x207c5cd864b0c0a)) (q (w 0x6045f947bf8222 0xa542da80451062 0x20f44d1877707da 0x3540728a310e32) (w 0x1c6620d84210222 0x85c0df80251781 0x281447a8b7b025e 0x183c30085bf04fa)))) (q (q (q (w 0x85e0888b590cea 0x6b4236865114a9 0x19465288a050a0e 0x1f342de8aa31449) (w 0x19442fc85ff1052 0x14410b88070952 0x193a10bc4c90222 0x64412c80d50e32)) (q (w 0x1c2c3a4881b042e 0x85e028800505ce 0x1d22327c87716cd 0x2e743a44651965a) (w 0x1fd438cc3e906da 0x1caa10bc21700a2 0x96210bc21700a2 0x1ffc0ce885781da))) (q (q (w 0xbcc40948598e56 0x16f449a878e911b 0x23c62fc85ff10f2 0x90c4788a510e91) (w 0x1c2c12c825101aa 0x1ffc0ce800510b2 0x3544d3485980a2 0x216408c8748933b)) (q (w 0xdb4328485980a2 0x85c42c465187d2 0x21662548a5a842f 0x2c4a4eec89b0a89) (w 0x164252ac4a709d2 0x296e40a82f50dce 0x1abc551c85317f1 0x2c4e42d8740960b))))) (q (q (q (q (w 0x15f258fc2ab05c9 0x19c0e64ba585ce 0x7c412a821f0f5a 0x144c04984b1179e) (w 0x2c7a5d7cbb90a4a 0x2c7e57c82f70676 0x17045e7c85b0e85 0xb9414888c708be)) (q (w 0x15f4292836d08a2 0x51c06a87230a46 0x2c7c164806504a6 0x2ebc0c8819b15f2) (w 0x14942a38699174a 0x24c28785130a46 0xe8c1c384b11772 0x183c3494ba5842e))) (q (q (w 0x11be579846e975f 0x2912579c4d50929 0x35412c4c358cee 0x310e2ed82f4987f) (w 0x135c5ac821d0cd5 0x2d9c0298b6e988b 0x19ac300882f04c6 0x97a623c1110cea)) (q (w 0xe2428387cd0bf2 0x3646238a2508da 0x311e088836d01ae 0x11ba552c1111549) (w 0x256417a88050526 0x312606b80d90bb6 0x17d2277c52509dd 0x6444644c4b837a)))) (q (q (q (w 0x311424388c9845e 0x117c2648c310b0e 0x1c34382854b09ae 0x2c246234c458e06) (w 0x2022584c4c901aa 0x6fc3244bcf979e 0x140c2b146498562 0x18044298c4d84be)) (q (w 0x2c9433a866b189f 0x4443d8841f0832 0x98c56f89f298a3 0x30a40c88c51037a) (w 0x22dc26b845f0222 0xe3415785b298a3 0x20bc31e8b67103e 0x19d433586730b7e))) (q (q (w 0x26dc614819116b2 0x144c1b68c510992 0x4122d9c111116e 0x1914513878f01b2) (w 0x18042df88790f4a 0x1b2436086c30d7e 0x4442d9880117f2 0xa7c4e38c45179e)) (q (w 0x12c45d2800506da 0xa5450645b3842e 0x207419986c116de 0x45420783e912ca) (w 0x1b02199c6fb0236 0xccc271881d1232 0x103c37d81150236 0x1c0c002836d074e)))))) (q (q (q (q (q (w 0x16cc5d2870107d2 0x82c0cb82588237 0x94c28e824714aa 0x20442c43338de6) (w 0x19c4236819116d2 0x25ec1c684ff0c76 0xfa41b6833301aa 0x85410543338992)) (q (w 0x153412988ad048e 0xa4c40a86b712ba 0x2d6423786430ce2 0x30fc0c8819714c2) (w 0xfa4379836d01aa 0xccc382845f0992 0x11be5d28005042e 0x17c459685c30299))) (q (q (w 0x296c40a8115017e 0x20bc33b8293052a 0x26045aa854d0c7e 0x11bc4bd838d12fe) (w 0x1324199870508be 0xdb41f4811b0e1a 0x16cc3808217000a 0x82a05fcba50e06)) (q (w 0x94c12c8247032e 0x2a942ff8a26822b 0x90c234411b8b22 0x231c5aa84bb0c6a) (w 0xbd408d8295071e 0x1cfa0a6c36d07da 0x16cc08883a710b6 0x1ca45744197817e)))) (q (q (q (w 0xdb41f683e50712 0x1632199c4c90222 0x206c4718669008a 0x36406b89b70492) (w 0x1d9406a8115042a 0x10840a642158e42 0x13245aa82930e52 0x1cfa0a6c3e506da)) (q (w 0x5344d344698f7e 0x22c4334804508d2 0xdb422f87211036 0x13544ea414d8222) (w 0x126424b819108ba 0x23a41608859045e 0x22c43348081038a 0x5343f787211036))) (q (q (w 0x1fdc29184c9042a 0x53625880050fda 0x19242c685611891 0x2d6c06c80d708be) (w 0xdb41f48871081a 0x147458442158222 0x12c4466857d14aa 0x11be608813288d3)) (q (w 0x17043a184690229 0x305c00281cf042a 0x21c42068b2d01aa 0x534088836d07d2) (w 0x85c2d980bf032e 0xdb41f48b2d0e82 0x16cc0cb814d0222 0x21da08ac217017e))))) (q (q (q (q (w 0x41608282b1037e 0x10341a682af1099 0x11a61f489a6842b 0x65c0a6836d022a) (w 0x2fc08882170b66 0x45608883a6817f 0x5360ce8c29116d 0x65e26d81bd090d)) (q (w 0x85a25dc4cd1159 0x1cd205fc0bf029a 0x138e3d4821790b6 0x15861f983fb003d) (w 0x1c5a14fc29f09c5 0x216c07f81451132 0x1f241c544e3874e 0x18f427f86b88b67))) (q (q (w 0x13242d9c38b0b66 0x1ea42918bb88b87 0x24c14f879d09c6 0x138e05f80510f4e) (w 0x1e9a2f8cbaf04f9 0xa7e05f8051053e 0xa7c3ce83e90b85 0x41231dc0bf06da)) (q (w 0x190c237410588be 0x25645ca85f90b6e 0x18ec1498be70ba2 0x21c423480d701b2) (w 0xfa400281cf06da 0x1bdc088829f0f3a 0x2fca31dc0bf09c6 0x2d9c1f38c1114b6)))) (q (q (q (w 0x20bc33b865d0266 0x18d443c86010b7e 0x1bee088836d0c7e 0x18043d086490301) (w 0xf9c48d866708c6 0xe2c14889210612 0x35c06c840d0df6 0x11a45ad88710f3e)) (q (w 0xa7c3ce83e90c76 0x12c427186f70222 0x1443d3800506da 0x2fdc34140bf817e) (w 0x4b214fc1751206 0xa54463838f004e 0xfb417a85db0236 0xdb4088864908be))) (q (q (w 0x2fc13382f28237 0x354546412d80a2 0xe3c06c818085e7 0x192c321860110f2) (w 0x192408d82af16ce 0x46e1f2811106da 0xccc40f85070d65 0x1324088836d0e52)) (q (w 0x311a0c0c3e507da 0x1c6c21085d3032a 0x1682199c0d90992 0x9f45bd82630096) (w 0x18142da86010b9a 0xccc40f8b9b0c96 0x3641c4811b0302 0xf941f6811101ae))))))) (q (q (q (q (q (q (w 0x16f411b888a8303 0x108417a812f0bea 0xdb40c08a8d0e52 0xf941f684c90222) (w 0x29b20c0c0510e16 0x20bc1318b6700a6 0x30ec35d86af0c02 0xbb6088872905da)) (q (w 0x1804271c84512b9 0x207c5cd864b0d5e 0x4142ed45a18222 0x106c21082f50666) (w 0x13241b680d705da 0x260454d897e820b 0x132408885a1020a 0xdb42e182950526))) (q (q (w 0x1443a870b0302 0x14405f8267039e 0x13f419784f88303 0x1ffc0968180852b) (w 0x4b605f826700a2 0x1c2c0c0c1110ca1 0x99c0e7805110ea 0x16ca096c12d017e)) (q (w 0x1dda176c4cf0526 0x201c2ee82a51446 0x20144ac80450c92 0x36425787490842) (w 0x4441b680d501ae 0x144133870b033a 0x14c6258bf28667 0x1d2421089a305ea)))) (q (q (q (w 0x1419988f104c6 0x99c38584670222 0xcce1f283ed00a2 0x4c420dc029071d) (w 0x90c17982568b67 0x207c325860104be 0x1c2c0ce83330222 0x4ca199c05104ce)) (q (w 0x90c12b45c3924e 0x30722e9c60104be 0x174c31f838b0522 0xdb44ce84af033a) (w 0xccc133870b0222 0x8dc13e433380a2 0x4b22eec5f50ba7 0x14405f88750666))) (q (q (w 0x216c082412d839e 0x3641f681058e6a 0x2fc02888750dee 0xcce09681cf000a) (w 0x98c53c804b16bd 0x16d4300827d0266 0x207c5cd864b0c0a 0x3641c4811b0666)) (q (w 0x1bdc088800501ae 0x2fc02881cf10ea 0x174c456411b825a 0xcc42e9c60d0667) (w 0x4bc4d18a8d0b7a 0x141f683e50236 0x73c43a86f70222 0x4b43cf80bf00a2))))) (q (q (q (q (w 0xdb417681048237 0x2fc43a86f701b2 0x14409681cf000a 0x73c43a86f70b42) (w 0x269c09680bf00a2 0x1bdc088836d0236 0x2fc02881cf10ea 0x85a082c12d0f3e)) (q (w 0x2e443d4411b825a 0x46c02887a7095a 0x416082812d0f3a 0x2cb439a411b87d2) (w 0x444082836d0236 0x73c05f88750dee 0x194a05fc12d00a2 0x10cc351410587f6))) (q (q (w 0x1584489411b885a 0x8dc06d412d87e6 0xb9419d82c881b7 0x135424b421785c2) (w 0x67c152847e85db 0xd8435145a1895e 0x19264e589f28c77 0x7c40e6c21f0399)) (q (w 0x6b4130421f83ea 0xfb41f288ac8ca3 0x1ace25685448ca7 0x2f6a37dc3570889) (w 0x2f02394c2b1055e 0xab4176478f837e 0x10445d586ac85db 0x8fc59447a58232)))) (q (q (q (w 0x1f2603f87768f7f 0x205615281a508f5 0x1f2240dc0630931 0x6b417647c98112) (w 0x21164e98b5885db 0xd601b803508f5 0xf6a426cb9d0e69 0x159c09286c90a0e)) (q (w 0xf6e0ba845a824b 0x16d22b3c17513f5 0x136461648599736 0x222e075898e90ef) (w 0x34606883d90709 0xb9a1c2c52d1529 0x5e44c142e784ca 0x22661358b6087b3))) (q (q (w 0x2d22142c285122d 0xa0c5b7437386e6 0x231e14089209163 0x12ea466c28317e5) (w 0x12dc5f144bb896e 0xa0e1418728896f 0xc4a394c4b910ed 0x29d459242818502)) (q (w 0x536133814c8627 0x1cca140ca1b0501 0x135c09248e9973a 0x244e40780be824b) (w 0x5248bc4ab1001 0x122248cc36106b6 0x1a14272492195be 0x1a162198b1889cb)))))) (q (q (q (q (q (w 0x170a0f5c22f03d5 0x24da493c06d0222 0x193e088864f0a0e 0x71e16081c711cd) (w 0x2cb24b2c0730b85 0x160c0e5497f86da 0x2e14425458386ae 0x1e963d284110232)) (q (w 0x11ba3dec7bd04f9 0x1824418882f0922 0x306c57c446f8c0a 0x8dc2fa4981963e) (w 0x2676356873e931f 0xe8240cc819025d 0xaa44ad89b7807a 0x275619888b093a7))) (q (q (w 0x27ee23184a11211 0x14d426a8c09145d 0x2534088885316ca 0x283659f81111062) (w 0x8cc4a482ed110d 0xbb607386828467 0x44441788530465 0x7c1444233881e)) (q (w 0xaa415383070036 0x2096412873a910f 0x24e24a4c04d1161 0xc1c1454939881e) (w 0xa8c14d837d06f6 0xb941cd82b90582 0xa32511c4a505c6 0xdf424c89e30316)))) (q (q (q (w 0xe8401b82cf0a36 0x14942528a230736 0x2956475801e9447 0xea41d5840d1291) (w 0x8ec11f86d29293 0xc5c19f801a94b7 0x29d613584ee94db 0x2e62546c37b0731)) (q (w 0x1aa434e8601105e 0x20bc2614a958a6e 0xdec2904a9b9062 0x91405d8bd4954b) (w 0x98428289208177 0x194424c4921926e 0x193c28489208ca3 0x248608c8a948c9f))) (q (q (w 0x14dc35486011339 0x193e088864e926f 0xd6c229499d836e 0x2ba6183828c952b) (w 0x11620ebc85903ad 0x3ec37648598866 0x162608c85889613 0x294a592c1d116b1)) (q (w 0x1d4a596ca9b0cb6 0x2a6c3994ae395c6 0x21925a4c5350d3a 0xb925aac4d9055e) (w 0x3bc1d04b5f8942 0xd8c1ae88d696c3 0x2dbe54d874a96d3 0xa8404984af05c9))))) (q (q (q (q (w 0x2e16025895896f7 0xe9615683a50ca1 0x1bba328c35d1245 0x248e29c869d1536) (w 0x11ca484c4af1211 0x1a72239c0270052 0x541464b959536 0x2e9607986f89733)) (q (w 0x1992454c8a90e19 0xdd44d94bab81fa 0x260e0bb89829367 0x3545d7c5bf1079) (w 0x1d1e06a8746979f 0x2f560d282a908f9 0xeca2c4c4230b11 0x23042994be38862))) (q (q (w 0x2fce1bc83b29183 0x124a4b4c23b12d1 0x10542204c09894a 0x30761348716982f) (w 0xe625f8c1af17e1 0x19225d2c3a1174a 0x250c2494649837a 0x81c0aa4943892a)) (q (w 0x30b608489da840f 0x114c1b3817b08ad 0x2db65b68a8a987f 0xeca103c01d040d) (w 0x20a45454c45856e 0x31162178c44988f 0x127258cc42f1631 0x14b41d98c498a36)))) (q (q (q (w 0x314628d83b29897 0x2ef2591cb230d49 0x14ac5f14bbd885e 0xee41e9843897c7) (w 0xa41c843d3876a 0x199c2df80d9026a 0x4ba629c65d10f2 0x193a62ac133004a)) (q (w 0x1642327c1bf0562 0x20c42488a2718aa 0x28122c8c6050c12 0x11c0258afd0b96) (w 0x4cc570800d008f 0x16d432d80bb18aa 0x4442088a9b03ae 0x4cc05784428b97))) (q (q (w 0x4445cd85b50cb6 0x31545c28132815f 0x18042df8a2704c6 0x103417a83550cce) (w 0x8d44ba85f5015e 0x2be0888b5b04fa 0x4cc1aa804b17b5 0x289c131840d18aa)) (q (w 0x20c45cd84911102 0x2bc30286090c1a 0x124a057c11116b6 0x8d62928463093e) (w 0x20a433d81d108d9 0x135c41386c10d86 0x746264845f165e 0xe621aac08f0da9)))))))) (q (q (q (q (q (q (q (w 0x22b257ec88707ee 0x2e1611d84fd061a 0xe3402480290509 0xa609781350722) (w 0x4cc025804d0911 0x2dc453c404f809e 0x2f02142c8d50a6a 0x98c62a81330096)) (q (w 0x180451385bf050a 0x25da5b8c5350d52 0xa341d9497790ce 0xe7c0104bdb8516) (w 0x861ef83e90c66 0x11ea1cfc89704a5 0x10d45fa4c57893e 0xfcc1834c59886e))) (q (q (w 0x317630c897498b7 0x109262dc3fb18b5 0x3b412b486f90de 0x6240c687130ea6) (w 0x2aac4c646f38de6 0x1c4e0db8c270a66 0x95a004c3fb0011 0x144319875315ce)) (q (w 0x64009818d003a 0x6244da4c278312 0x7ec23c84d3031e 0xef20fdc18f0312) (w 0x214c59743bd8242 0x317e29989b58d3a 0x2b4e2438ad30909 0x6240c682570ea5)))) (q (q (q (w 0xf8c5774c6181aa 0x2f44613876095df 0x6400e80130eee 0xa4434d855c984f) (w 0xfa41c683910a02 0x309a34dc18f0312 0x20dc34d863315ce 0x1ddc298869f10f2)) (q (w 0x318400c801d0026 0x21e441b897c8d37 0x1a0a4bec5350d3e 0x6400e80130d36) (w 0x2ebc510469b8ed2 0x18ac29c87530d52 0x318434d86f308ce 0x6400e80130eee))) (q (q (w 0x1efc08185808ed3 0x4bc09a804908e6 0x1a942df88290d1a 0x1d5c29c86a90d3e) (w 0x318434d84c90de6 0x6400e80130eee 0x7ea024c769039e 0x12c4431469b8956)) (q (w 0x195451085270e9e 0x1da600c8013003a 0x4443ae836d08d1 0x95c3b480d515ce) (w 0x6240c6869b0ea6 0x12637980190092 0x270234dc3f90741 0x62c24a84991722))))) (q (q (q (q (w 0x1d942928201031e 0x1cc2024c4a50092 0x7413e86051326 0x6dc37980190026) (w 0x2b8c133862b0476 0x4c00e80490cae 0x4c00e86830032 0x12bc13840498032)) (q (w 0x1240fd8ae30252 0x40c2398bc08317 0x276c09a8915021a 0x1aa42df87710eae) (w 0x1ddc29c869f1052 0x6400e80130092 0x6240c68a990992 0x64009801d0c5a))) (q (q (w 0xfe448340498316 0x12602486f2826b 0x1a0a0c4c04b0261 0x6400e80130092) (w 0x6629383b28027 0x760d6849d0cad 0x14ac009843117b5 0x62e08487308093)) (q (w 0xef20c6c09105c1 0x10145ed418f880a 0x5cc0a5816483f7 0x2b6c1ff816d01da) (w 0x48433389eb0b9a 0x101407f843f0e62 0x8429583b30772 0x842c1869717b2)))) (q (q (q (w 0x2f64146828b0512 0xbe418182ff0092 0x28fa010c6830026 0x13342ae404987c2) (w 0x2cbc26a801c82db 0xa2c14788930d7a 0x9f430288530026 0x4c11d81fb003b)) (q (w 0x7ee010864d0a4e 0x4c146828b031d 0x6320c7c5270252 0x7411f86970962) (w 0x149c0fd862b031e 0x1934009828b0512 0x62c5b8401d8042 0x743bb827f0c52))) (q (q (w 0x8425f864c803b 0x1a0c0768ada8317 0x2340bc826b0292 0x8fc11d86970c56) (w 0xc0c52b860504fa 0x1a8c00982f905fe 0xee407f84390316 0x84326828d0516)) (q (w 0xbfc17c801d171a 0x7620280130606 0x14b43bb8c5f0cad 0x1934202801d0a4e) (w 0x2aa412f401d8042 0x20fc35485030c02 0x4c14588670a66 0x86010864d003a)))))) (q (q (q (q (q (w 0x195c01085270d45 0xbe400e8bdb0a5a 0x76009830305fe 0x8606b80d90b19) (w 0x13c20c5c4bb0ab9 0x63624c84930452 0x2bea0c7c61915a5 0x12ac48d41fb894a)) (q (w 0xef61b386968403 0xb6c170809106d1 0xe6405f86328873 0x224416d8439089a) (w 0xa3414582890c52 0xc0c258801d1586 0x1a0c00982f905fe 0x173c0cb858a8873))) (q (q (w 0x1992239c02f032a 0x18cc4f2839d0e8e 0x18a421c8777017e 0x74561828d0512) (w 0x4c17c82ff0606 0xef416e44398d06 0x255c200806b00e6 0xe7433280d501f6)) (q (w 0x1aa42df89e50732 0xa2402886330a6e 0x74561828d0516 0x4c17c82ff0606) (w 0xef621c862b0d06 0x6dc32b84a50931 0x2ff2332c28f035a 0x11ac50b87290616)))) (q (q (q (w 0x17f4414867d0d1a 0x1af6264827f0bf2 0x148c315866504b9 0x1af4009828b0872) (w 0x18b428184ff0a9a 0x195c31582890402 0xef4351852303f6 0xbe417f83030872)) (q (w 0x1af614780130516 0xac40c98a4f1781 0x19bc26d848908da 0x1ad426586010cee) (w 0x117c4ae86bb0d5e 0x19940fd86570d7a 0xa2c13f86290a46 0x18b426484390c56))) (q (q (w 0xa241de86a30402 0xbfc00e8ac3051e 0x132e009830305f2 0x195c35ec52503f5) (w 0x25743578677141e 0xa2c265864d0a96 0x80431684390c56 0xbfc18183bd0d46)) (q (w 0xa3c009828905f2 0x18a443b89c8877b 0xf941f684c904fe 0xa341ef83990c66) (w 0x804316845f077a 0xa3c009828905f2 0x7ec33286570476 0x10e4315828b051e))))) (q (q (q (q (w 0x30dc32641fb8026 0x7ec29285230cae 0x80431684390c56 0x4c14482f9051e) (w 0x1441cc863283f7 0xef41ef81fb0eee 0x74561828d0512 0x4c17c82ff0606)) (q (w 0x9fe13384ee83f7 0x33a17cc4ad1235 0x10ac0674303885e 0x10e628083aa877b) (w 0xb7a265c5511549 0x1ce448d44ef86c6 0x9f2316c2db0c53 0x3c432a46339582))) (q (q (w 0x3b409f465781c2 0x1f40438654827f 0x1447a800c8ccb 0x1d9c5fe81948e63) (w 0x162c45685590b9e 0x11b2001c0030016 0xf1c10d80030ab2 0x276c05e86250d2a)) (q (w 0x20a4354860f08be 0x1a7433b869f106e 0xe29b86a50d1a 0x7c005c01503f5) (w 0x10b405ec361138a 0x15e422b875108b6 0x2e1c2bc86848437 0xfec1fc83f30fba)))) (q (q (q (w 0x129415c8b028ab3 0x21a4227857c8e73 0x9a45f78a930a3e 0x1d1e3d487dd0a86) (w 0x1d5e13384b113b9 0x1d5c3aec0fb0e59 0x1d5e40987a90fba 0x11120edc5e503b5)) (q (w 0x315400645e587d6 0x16d405d83390ed3 0x1f2c2088b9b03ae 0x15f429f47718212) (w 0xde40d0839d1666 0x1dc43f5889f1442 0x1e4c3a3870d0fba 0x1dc63d4824f0876))) (q (q (w 0x16f4527800d025d 0x1c42ef85e71062 0x8ec32781db03aa 0x1d2a0edc1b70222) (w 0x1f2c0ed45df8ee2 0x76c4e3880883b7 0x28820edc7931026 0x6440ed87eb17fe)) (q (w 0x1d5c2ef87930e1a 0x76e40987a90e8e 0x177e0db845f0bed 0x245c4e384c91012) (w 0x177a3a3c7930476 0x2f24404823b0992 0x6443a3853d122e 0xdec52147478f26))))))) (q (q (q (q (q (q (w 0x20242ce839b1446 0x1dc611d84c90bbe 0x1dc4400859d0185 0x16763c98191049e) (w 0x16742a2875d1135 0x1d5c0ed87f70e8e 0x76e3ee88130f52 0x1be22cec041136d)) (q (w 0x75237ccbb30542 0xf41ce41d58476 0xde43abc0410e8f 0x30402c81208ebb) (w 0x291c52183bb05ba 0x1dec44483f1129e 0x14d40ed477186f2 0xd3c556812e90c7))) (q (q (w 0x1f744548bd0869f 0x193415f834e90cf 0x1dc43fb87a901d2 0x16fc44088670252) (w 0xa8443186a90d4e 0x2f4401e80d50456 0xd04443422b8fba 0xde42cb83b90796)) (q (w 0xd1c1d943418a5a 0x2bea1a7c52d0926 0xb0c4b747719036 0x2f1c5e5481b8a5a) (w 0x1932431c0ff06f2 0x241c06081550cfe 0xde421583f10736 0x3114138889a8cff)))) (q (q (q (w 0x218c33f8a47178e 0x6ac0d4870d03fa 0x3fc1bc852f13d2 0x1c3233fc3790eae) (w 0x1d744f481ab1442 0x1e4c1d1867f0fee 0x202422f82ea8cff 0x27ac148888505d7)) (q (w 0x6440d58a210e1a 0x1e4c40083790746 0x1f740ed822b0cfe 0x1d1a3abc7dd0eba) (w 0x10bc162474786f2 0xfc40748a470c9a 0x6ac1cc839d07ee 0xc2162c3790e8e))) (q (q (w 0x223c217842b1112 0x6ac1bc80e90c9a 0x1d5c3fb82c50082 0x1f7411581db0cfe) (w 0xfc41dd80308357 0xb140d5839b1796 0x76c33f87570fee 0x6ae11587dd06f2)) (q (w 0x20041e58a6905d5 0x20040c882ea858b 0xb8c0ee84968cff 0x29a4254833d068e) (w 0xb144a780310cfe 0x6443bd829b0736 0xc6020829106f2 0xee41638a490f51))))) (q (q (q (q (w 0xc41bc877b0a5a 0xa44400819105d6 0x1f740ed822b0356 0x1c345e3803083bb) (w 0x1040ee80ff13d2 0x6ac11581db0fba 0xe641ef81848063 0x1f7401883790322)) (q (w 0xc60ed822b1002 0x58606080c902c1 0xb7a0c2c37d160d 0x23320d5c2c100f6) (w 0x1b439841dd8662 0x9ec104406d80e2 0x76a115c3a90756 0xa14456427b9426))) (q (q (w 0x20442388c3b0622 0x20dc41487cb101e 0x1ea40ce88010d3e 0x141c13d87930322) (w 0x212c28483ab0662 0x14d434e882f0222 0xa160ed80310fd6 0x14d435486011411)) (q (w 0xb160ed80310fd6 0x200416284c90509 0x9ec3c987a9033a 0x14d43b986a884f7) (w 0x1ac0c8808d0f26 0x1e4c11c8a28850b 0xa14375809300d6 0x2e5429a42858322)))) (q (q (q (w 0x1fdc17387a8858b 0x1c343f5874b058a 0x1cb40ed803104f6 0x202423a877085d7) (w 0x146c0b481b70392 0x21a450280650a22 0xe84137874b0ede 0x1dec1fc81490282)) (q (w 0x1faa0e4c79301de 0x1fac0e487f716de 0x2a5c1f181de8393 0x1bac5298b3d175a) (w 0x5cc3fb874b1572 0x1fac3e5880f02ea 0x294c1ef816883bf 0x14d435388810e96))) (q (q (w 0xfe42ce40398072 0x77c0e480390fee 0x1a9c30786011102 0xbac29a86a90d3a) (w 0x14bc39680ef050a 0xc43f5827b0e1a 0xbc2018c1db0fba 0x118c62b40398856)) (q (w 0x76e1fa839a8393 0x11520efc0ef0d35 0x3a41cd427b87f2 0x2c4411a428586fa) (w 0xb22175c4630b82 0xb26007808916be 0x1e5a238c821034d 0x2cd40a4839b006e)))))) (q (q (q (q (q (w 0x11d60ba83f903be 0x25fa2cec6230c65 0xc3c331467f8216 0x4741dc469b87d2) (w 0xbdc18084008e8f 0x1d7625588fc8eaf 0xda23b7c0910da9 0xadc00a4773867a)) (q (w 0x1dbc172477b929e 0xbdc19f87388edf 0x2fd239ccc09031a 0x1e5e1e5833d0632) (w 0xeb2410c56d0af9 0x4444178c0b13b2 0xf7c44b839a875b 0x3bc38b484b870e))) (q (q (w 0xf6e1ed871690c7 0x2fd2153c2a71715 0x220a433c36506be 0x108c0924877895a) (w 0x149c3d4879b0e6a 0x6dc255853f1722 0x251443b87a10efa 0x135c0db892a90ef)) (q (w 0x222415082009107 0x2fc3cc85110a1e 0x1514293879b0f46 0x1df4256852f10ea) (w 0x1804361867b1106 0x15e43d48bf90d92 0xfec04e488390ee 0x118c152891a813b)))) (q (q (q (w 0xc9c0b0488f813a 0x1a0c064847108f2 0x1dc409c8065111e 0x127c2318a750a4a) (w 0x1e843478c1d02ea 0xb3c57d44719106 0xcfc0c6488f93c6 0x71c160894305c6)) (q (w 0x223c0a080df0d06 0x29d429285791236 0x30740ba849f08c6 0x21dc44187a10d1e) (w 0x13445a1487788e2 0x127c53a8877053a 0x134644187a108c6 0x134407580350281))) (q (q (w 0x1a3c60e817508e2 0x220c3d0849f08c6 0x3ac0448140806b 0x20741e08b8488e3) (w 0x20dc34686c912ba 0x98c2fc85fd0c02 0x137426f84c90a96 0xfba268c23b0b0e)) (q (w 0x25741b883c30622 0x20a441b862508d6 0x91422e825f0bf2 0x13440d68bf1092a) (w 0x135426e847101fe 0x5d42c3854b0992 0x1ea43be8c1d0476 0x1e545c88a750a8a))))) (q (q (q (q (w 0xd43cf843b0f46 0x522011c5250046 0x7d436a803d02f2 0xdc6043822f047e) (w 0x21d43ac89cb142d 0x1e8401a879f0a5e 0x2e443d4854b0046 0x1e7c6188a168787)) (q (w 0x64442243ef806a 0x1df4043837103e2 0x30c44f981ad07de 0x1ea41e187590992) (w 0x1e8401a879f1722 0x4ec1dd40238046 0xfe438b413b9632 0xf0e0ba871686e3))) (q (q (w 0x4b6075809d0259 0x152c40e885512b9 0x3c14f871687df 0x4ec093429f8112) (w 0x5d4075812d0282 0x22414f853d0e2e 0x14f4481412d8046 0x74420284570e2e)) (q (w 0x1e841e1821b0f52 0x8c25884a50efa 0x8e09680350f3e 0x1ea42bc836107b5) (w 0x4ee1fd8716825b 0x10b42198bf5025a 0x207c3cc412d8f52 0x1b0c1fc81190c8a)))) (q (q (q (w 0x101440e87170e6a 0x4ec5fa429f825a 0xf2c14f879b085e 0x1abc42989008277) (w 0x1e7c096854b12ba 0x288c3d0429f806a 0x21d434189c503a2 0xe6c23a837d06f6)) (q (w 0x1e7c297875301de 0x4ec2028023006a 0x194a09dc717025a 0x21de2c383db89ba) (w 0x223e11d88839276 0x13242a5852f10ea 0x21de11d887691fb 0x1e64264854b111d))) (q (q (w 0x1014096829f0276 0x1e543d180350f3e 0x1b541aa87ba911f 0x13dc117823f0696) (w 0x36c32984dd09f2 0x2fd440e86c50d1a 0x2fc3cd842f0856 0x132420287a30f2a)) (q (w 0x1e64447877d02ea 0xd43cf87170276 0x280a096c29f025a 0xf0c22b413b8472) (w 0x8ec3be429f825a 0x27bc58d87a1094e 0x11641a588e50f52 0xf7c09685470786))))))))) (q (q (q (q (q (q (q (q (w 0xd43cf84c9053e 0x1ea419f8c2e894f 0x217c4f78bf50a92 0x1c5c1a5831907e6) (w 0x21d41e1823b08b2 0x4b429784c9094e 0xa7c1ef80350f3e 0x47c08e8682853f)) (q (w 0xab439b87a08787 0x1d4c1e183b50b2e 0x14bc5078874894f 0x24c507877c8f77) (w 0x15e43d487a11862 0x223e01a879f053e 0x1df411784b103e5 0x1eec44781b717f6))) (q (q (w 0x1d6461889f3035a 0x1ea401a879f0f42 0x271c3ddc29f0af2 0x1e641ef85c4911f) (w 0x1cd4211885b07de 0x129c3cd868301be 0x1ea460e8023025a 0xd43cf888f0af2)) (q (w 0x3bc57c40df853e 0x37c160807f156a 0x14f43dd8023006a 0xa7c4478c1d02ea) (w 0xf7c1cd879881bf 0x12541f788fd0a36 0x134439a81ad0846 0x135406f80ff0272)))) (q (q (q (w 0x21d429e823b0b0e 0x1e6c3dd8525111e 0xa7c2bc87a9094e 0xd43cf8023025a) (w 0x8e29787a30f2a 0x14fa01ac41707dd 0x72c2c040df8962 0x424513813318aa)) (q (w 0x1e543be8bb90dee 0x153c2cf412d8a4e 0x186c30c85ed158a 0x63e0c789748273) (w 0xa7e235892903b1 0x129e300867b1255 0x115c22d842b10cd 0x2ef41fd8bf48a9f))) (q (q (w 0x153e0bb854f07e6 0xde44448c4517e9 0x5840fd45ed8a4e 0x2aec58080810646) (w 0x112422588c50e2e 0x311444283b317ea 0x119c39c851b0a7e 0x17b415e84a50a4e)) (q (w 0x78453141619332 0x2ffc47383850386 0xaf425281610f3e 0x58413689c682c3) (w 0x2d043d041618046 0xfa43cc45ed8efa 0xaf452287a08c37 0x2f7435747bb855a))))) (q (q (q (q (w 0x1aac54f488f8d76 0xd3421446ab8326 0x240611e8c0c91fb 0x158c36484a70d85) (w 0x4e609c8ad2894f 0x1afa48bc67710a6 0x25743cf4929881e 0x24ee57e8bf49257)) (q (w 0x3141db83d50a41 0x32c29040c58182 0xe741e7834107ab 0x14b41bc80c50736) (w 0x206422240c588c6 0x31600880c48683 0x92e290824b07b9 0x24f21e7cc5910a1))) (q (q (w 0xf7c55e48c19182 0xdb4426494f8f3a 0xd6c4cc8bf4909b 0x25be331879c92af) (w 0xf7c1a58bf506b6 0xfc44b7497f8632 0x25fe1ef834b12fe 0x1443cd895712dd)) (q (w 0xf7c1a5897f0f32 0xfcc38b49578632 0x26de3ac8b5c9327 0x253a4e5cb0d0f52) (w 0xc643a9877b1326 0xd6c4e58bf4929f 0x25bc4ab894f0632 0x20b24a7c3df0696)))) (q (q (q (w 0x25fc3cc482d9082 0x253e4a7879b00a2 0x1e724abc35b17e9 0x1e7418c89571326) (w 0xcfc19d882c92af 0xf7c5968734905b 0x149c5f9496f92ae 0x148c4d287a892ff)) (q (w 0x272e2648bfc9327 0x2ecc150851b0401 0xcec4bf83fe8403 0x25aa4ecc3190602) (w 0x97c4e1896b8a12 0x1c5a4e1c54b0ac6 0x12c09649dd87ea 0x21d437b89910266))) (q (q (w 0x18043d3827d0476 0x199c52e412d8b7e 0x220452e49ef825a 0x27be4f7860d1413) (w 0x2a2c507c2930e51 0x181c33b8829090a 0x1df2514c45f0c0a 0x9f4117823b03e6)) (q (w 0x13da51fc489035a 0x20a43438a8b141e 0x28a451f86790cee 0x2ffc3cf84c908be) (w 0x283e3d3879513de 0x1cd450789dd0f31 0xb4c15e80ff0f42 0xecc17882ad05a2)))))) (q (q (q (q (q (w 0x27645fa83bf079a 0x10ec4b7879b0a4e 0xc644a787a712ae 0x22aa168c34b0f2e) (w 0xb4e2648a8b047e 0x12d21e6c45f1711 0x12d626b867710a6 0x12fa3cbcc5f0f41)) (q (w 0xf0c44244bf8212 0x253e01688c69157 0x255e26a83850eb1 0x12124b7c3e10e69) (w 0xab424249d99512 0x27761b585050766 0x118c25082290931 0x13b4278852d057a))) (q (q (w 0x155e2ab82e089db 0x2caa486c4051219 0x105c25f4a0f8112 0x28a617b8b20897f) (w 0x19fa163c2c71505 0x277c3d3467f87d2 0x14ac29384050f52 0xde415f83b9076a)) (q (w 0x1ea44db87a6947f 0x26de29585270a5a 0x2a444718c550b19 0x18042e6827d144e) (w 0x295c36486050b6a 0x1143d18795103a 0x28fc39a80ff0dee 0xde44db80cf080a)))) (q (q (q (w 0xb741688398808b 0x1143d48c590536 0x28fc02c89b7019e 0x1e9a022c379057e) (w 0x149c20287a90f2e 0x47c1dc83b50a56 0x3c15f80451156 0xdc41cd404586f2)) (q (w 0x27f23cbc68301c6 0xde43cb88ab81e6 0xf0c09b87fc8f2f 0x1df438987a08ffb) (w 0x1e5c08f807d058e 0xdc43fe471386f2 0xde438987a90d42 0x4dc01b848e8e27))) (q (q (w 0x26a442840378786 0x214c44088350f52 0xde4298869d0d4e 0x22f401b873507be) (w 0x114044868301c6 0x4dc389879c826f 0x38c167848e826f 0x22ac1dc805d0d06)) (q (w 0xde409b87a70a4e 0x311c3444037806e 0x3cc151848e826f 0x229427b47138786) (w 0x38c022801c8f2f 0xde41e78bcb01e6 0x3bc46e47fd8e26 0xde38980370e2e))))) (q (q (q (q (w 0xdc3ce841713bd 0xde39a87fd0f52 0x214c25a8aab165d 0xf3c44b8bca896b) (w 0xde438983870f52 0x20dc4a2892a8ffb 0x207458786c10f42 0x10142be88af10ea)) (q (w 0xde4425871308c2 0x1ff42a5855f0046 0x219201bc0370f4e 0x1d643cf87139862) (w 0x15545e484ab0f42 0x1df23fec97f055a 0x12ac06f879f03a2 0x74425287a083a3))) (q (q (w 0x149c2aa87fd080a 0x7440b0857c83a3 0x19ec4ec45558abe 0x158c36486c30c02) (w 0x6423082ad01fe 0x1e843ac854b06f2 0x20a44af40198aaa 0xe64360879f0522)) (q (w 0x10bc2238b2f1276 0x1e8400c84050856 0x157c1bc857d0aaa 0x3e4176401983a2) (w 0x1184060828a81f3 0x258a0e8c97f179a 0x14cc353888107be 0x22f400c87a70f3a)))) (q (q (q (w 0xbb61bc839b06e2 0xdc6215842f17e9 0x276c01b81090ded 0xdc06a87a70dee) (w 0x6617680190e6a 0xe6a176c5510ae9 0x15561bc804501f2 0xde45bf81d11179)) (q (w 0x1ff60bb845483a3 0x155638b83df0aa9 0x27209bc13709f1 0x58a452c17501d6) (w 0xe0446f83b90192 0x2cbc41d8a448193 0xacc308862e82c7 0x14c195823f06b2))) (q (q (w 0x121c3898b4f104e 0x152c22f84d71862 0xb3c0e446118992 0x12ac0f081e30932) (w 0x155a0f0c52508c6 0x25622abc231057a 0x23da080c101020e 0x68412b47138706)) (q (w 0x20ee4e8873e8343 0x22ae23d895b0511 0x22ae45581a503f5 0x224a46ec8cb0ac5) (w 0x132c00d48f78846 0x3dc0fd44cb89ce 0x80c10740e581ca 0x28cc5bb40f79382))))))) (q (q (q (q (q (q (w 0x190c49a86030d8e 0xf941e4420f8a96 0x3cc17f436f86de 0xfdc46b40f381c6) (w 0x3a45d543c987e2 0x69e16481a68d8f 0x7ea164c49f05d5 0x9640d282530492)) (q (w 0x3154029873085d7 0x444517883d04c6 0x24ae35485bf0c02 0x256406e818904c5) (w 0x26c20c4c5ad1416 0x120416445ad8a4e 0x3e607d80f88593 0x222a363c0f50d8d))) (q (q (w 0xdfc1de488b82e6 0x1d1e1c08746877b 0xd3a416c4371059 0x8e44b2434f8586) (w 0x256e53289749277 0x2a239cc5250e71 0x2a605c80b30442 0x253a01dc03b02d1)) (q (w 0x2ce1c5838d14ca 0x88621d85ab08a9 0x21c2059c6030165 0x21e460a46038222) (w 0x2b8443d88710cba 0x2572438c3e906da 0xa9423d487b8a96 0x128443f494f8942)))) (q (q (q (w 0x246a43fc52d08c6 0x118c1d08963864a 0x135c2a584a692cb 0x26de2bd87509353) (w 0xea22e2c0e70b89 0x4445b381dd83ba 0x2766526862693a3 0x8431949fd943a)) (q (w 0x183c2d4883d143b 0x3640984a2f8b7e 0x9145f8413180e2 0x21de43b887a947f) (w 0x5b2526c36108a5 0x28fc1314a538622 0x313251fc00504be 0x1a0433e86010d8a))) (q (q (w 0x64411781ec8d03 0x7b625b831309f2 0x2fc2189c2ad16d5 0x2a0e11d8a75953e) (w 0xc7e16d831f1605 0x2e7a544c07312a9 0x243bd4a9187f2 0xdec1f88b52952f)) (q (w 0x13be14e84ee9533 0x21ac552c5230af9 0x147c42e486b916e 0xaf45b547818f02) (w 0xdec1f888689553 0x23b608f88ec9557 0x2ab608e83810d41 0x22b425d83eb0ab9))))) (q (q (q (q (w 0x20dc002854b155e 0x238430089770d3e 0x183c13e869d10a6 0xb8a4bbc5390d52) (w 0x243421f4aaf8576 0x1e9c29c86a71102 0x1ea4295855501fe 0x1c5a486c7990032)) (q (w 0x1165e5804501f2 0x1ea4486846118b2 0x3fc3cc83790032 0x101c206859c88c3) (w 0x16fc2d48a1c8b3b 0x297433385a98c1e 0xbbc1c6838b0616 0x1e6c1b687950f46))) (q (q (w 0x1e8c2d442ef8f32 0x1e641b6838d0f2a 0x2b0449345a98f36 0x101c5f3862312b2) (w 0x16a43338ae1081a 0x35c17787950f46 0x1e6c1b6838d01b2 0x167457045a98f32)) (q (w 0x18fc43c860f0cba 0x1e8c3cc82ef0b52 0x1792177c79b0f2a 0x103420382f5142a) (w 0x2f2c3bd459d987a 0x285406a897f077e 0x10fc222812f080a 0x183444086090922)))) (q (q (q (w 0x15543a987a706f2 0x1834440859d0f36 0x234c3cc87a30f2a 0x22042ce879b08c2) (w 0x11863d187950c1a 0xf1c515895d0531 0x2b8452e83e7142a 0x1e8c23083e91502)) (q (w 0x20dc43c86170f2a 0x220430484910c0e 0x2a6c39a43c78c1a 0x16a6077814888c3) (w 0x17961de88db17e9 0x185e3cd8a030e69 0x1ea411d87990aaa 0x146c26580548c47))) (q (q (w 0x225c42588f90a3e 0x1a0c13684a50a4a 0x73c5cf89c70b8a 0x132e38b83df0f32) (w 0x1e7444bc5791791 0x1e9c3d086230996 0x73c5cb44cb9426 0x185a311c7a70046)) (q (w 0x8ec31187a90032 0x15f45e446178f32 0xa6c0d580f88c47 0xb0457a48d391f2) (w 0x1ac148829e921b 0xb8c16d845d035a 0x139c15c8ba7092e 0x3e451183f517ea)))))) (q (q (q (q (q (w 0x1b5425288d3121a 0x1e9c264834b06ae 0x188c38b89890f32 0x132426586170f3a) (w 0x1e8450987a70476 0x1ea4202888281f3 0x1e543d1821b08aa 0xa7e1ef823b0992)) (q (w 0x176c08081b112a9 0x1cc17a86270ca6 0x5dc39a86d506a2 0x64c3ce838f053e) (w 0x19b449884ff0a0a 0x1e543d1846b144a 0x21e437b834b0476 0x20dc3b384c90482))) (q (q (w 0x4042e141b19052 0x10ec1ac873500e6 0x2d32080c23b0f2a 0xc1439a429f894a) (w 0xb94035879b0dee 0x8ec0d88291053e 0x4020d8c34b094a 0x20143ce85eb0c5e)) (q (w 0x1e8c1f483e507da 0xcbc2f08a9f0f2a 0x1c5c0d88689184a 0x284c3d380f90dee) (w 0x82080c23b0f42 0x18841c6822b021e 0x17d4471836d0c72 0x21ec06d879b0d6a)))) (q (q (q (w 0x1e543d187a902c2 0x1e9c07c823b0992 0x12945c887a11426 0x36e3d08a130f4e) (w 0x15415e840518a1 0x36c3ce82ef15c2 0x1a2461284d50202 0x6c42f086430cba)) (q (w 0x149411d86f70e2e 0x1e9c07c84a5070e 0x1ae206dc7a11426 0xe2c321863d0872) (w 0xa4407f836d0cda 0xb9460c879b055a 0xd544868aa905c6 0xfa41ab87170daa))) (q (q (w 0xd2c06d80230f3a 0x1e9c07c84a50ea6 0x1a4a06dc7a11426 0x8ec06d84fd1422) (w 0x30ec46640db8992 0x309426d85f481f3 0x3092080c54d0502 0x1e72087c4c9164a)) (q (w 0x904577879903be 0x2ff408787670e52 0x20dc33b868d0e2e 0x1a7435282911052) (w 0x1e542998b6d0d3e 0x1e62087c0db0992 0x6c61ef83e916c2 0xab406d845f16f1))))) (q (q (q (q (w 0x1efc1aa829105ba 0x1e742648bfd0696 0x77e08787a70046 0x1adc0d8810112b9) (w 0x36c3d1829103be 0x2ff41a687170476 0x1e9c011879d0992 0x13403a4101821e)) (q (w 0x177c51b81d90326 0xbd42d2845f036e 0x17a433b86b715de 0x2a2c33a866b0ce2) (w 0x1efc1a683530202 0x36c3ca87a317fa 0x8c3ce823b0252 0x1d6264810f0f4e))) (q (q (w 0xa440db81b112f1 0x180441488371516 0x1c5c03a86930d12 0x43c3d380230f3a) (w 0x1e6a03ac0db0992 0x15541d08693179e 0xfa43948799184a 0x8ec06d83df0622)) (q (w 0x2bbc3ca80750dee 0x185414b41018992 0x43e18588e3115a 0x6ce26d81b3090d) (w 0x77e11d8bfb01b5 0x309426c84db021d 0x19dc41b868717fa 0xa0611d84c90cf2)))) (q (q (q (w 0x285214bc3310881 0x242a177c4c915de 0x43c5fe430580ea 0x1a7c35288370d1a) (w 0x1364264853316da 0x23943d3431189b6 0xc143ca87a30622 0x1d437b823b0d56)) (q (w 0x1ea426480db08be 0xa0450b41df83be 0x132422f86ab026e 0x77c06d87a30f2a) (w 0x77e11d80750dee 0x167408082970565 0x238c2fa861d05de 0x21944e481b30372))) (q (q (w 0x220434488370522 0x1aac09b82810d22 0x1e8c3ca84c908be 0x1bdc11d8c2501b6) (w 0x4060ef879d00ea 0x4de1f485550f31 0x136c2fa83c704f9 0x1e8c0ef879d0202)) (q (w 0x36c03a86f70476 0x4060db84a681b7 0x1e7c34787a10eb2 0x73c136854b01b6) (w 0x36c3cf41b38252 0x6e20efc9bb0373 0x148c0ef42818956 0x73c13681b30f52)))))))) (q (q (q (q (q (q (w 0x13042cc41b38252 0x2afa0efc1111336 0x17d44ac859d0096 0x22c45ab429792ea) (w 0x8dc0de81bb04fa 0x35c06c81df052e 0xdb443889a7081a 0x2be08880af07d2)) (q (w 0x6ec44085910b39 0x8dc13e88950c1a 0x2bc0c441bb8222 0x18042df88f518aa) (w 0x25d42fa859d0cce 0x1e540dd81110366 0x44423740af8f46 0x1342cc80dc8313))) (q (q (w 0x444099812f0096 0x259a003c001000e 0x20bc131825f00a6 0x16bc00385b51062) (w 0x62413e823703ee 0x156410d40078222 0x70441f87a9017e 0x1b544ba81770bb2)) (q (w 0x140c11f82370e2e 0x1834131825f04fa 0x16d42de883110a6 0x1da025c77d0f46) (w 0x8fc11b89750b46 0x20c405f8730809b 0x1df4026827d0c0a 0x12c62a812f0266)))) (q (q (q (w 0x2bc3ce87a3000e 0x97a025c1110366 0x136418882f12ce 0xdb435f820f0755) (w 0x7f448840538222 0x1bda01dc3a10076 0x5b2011c0230096 0x20745bb84dd0ca6)) (q (w 0x1ad43618a330ac6 0x194c0c5404b8a96 0x3765be83dc80ef 0x1c5c11f854f0da9) (w 0x1ea40b087a10e22 0x8c3cd84b11722 0x62e2f687a882db 0x1df406d8bb70f3d))) (q (q (w 0x8c3cd852702da 0x5b42bc818a82db 0x6ce01088e28317 0x11520e0c6530ab9) (w 0xdc438b81770ac2 0x1e7c152829d003a 0xb943dd82bf056e 0x1b541b3809105c6)) (q (w 0x1b0c307867b0396 0x62c25885630d92 0x1ea42a581610eb2 0x8c3cd816d0af2) (w 0x149c5dc80dc8047 0x22c17240dd86fe 0x22520b6c2a502c3 0xd4c4568237037a))))) (q (q (q (q (w 0x1e6439a89ef069a 0x3fc06e871707ea 0x1e841df82f10aa2 0x1d4c15f82bd0ef6) (w 0x1e745ff87950f46 0x12c429f857d18b2 0x37629780230a4e 0x18fc39a860f0259)) (q (w 0xfa417c82910716 0x1e6407f836b0a36 0x3744bf83b50766 0x14fc2be8bff18b2) (w 0x8c3ce85270962 0x146c31640dd8a5e 0xd2c3b7412d8766 0x1e641f489ef0b06))) (q (q (w 0xafc00e80c1091e 0x14bc011879d0962 0xc6c23f418b81fe 0xa7446282db03c6) (w 0x1cd44d0818a83bf 0xafc14e85271772 0x12c45ff80dd03be 0x168418d816c8317)) (q (w 0x78e46186d482db 0x83e011879d06c6 0x83c172809103c5 0xe040c583b7080a) (w 0x77c15f816d003a 0x1e745ff80dd053a 0x37625885270046 0x20e433385030c6d)))) (q (q (q (w 0x1120b6c3e915c2 0x298456a404586f2 0x1e84156845f037e 0x25642d882e3032a) (w 0x17ac31380910b9e 0x102c36a80d901ae 0x5b42c18a31082a 0x1e8c022879907d2)) (q (w 0x132425881cf0f2a 0x1e7418480dd0f3e 0x149c5dc40458046 0x1bdc02287348317) (w 0x105445640458316 0x261c57781970317 0x1a1c1f488370cee 0xe6459487990d12))) (q (q (w 0x743d0838108be 0x1e543d182bf057a 0x8fc011879d0992 0x74064871683bf) (w 0x2314049808102fe 0x149c011873503be 0xc2406e879f0962 0xc7418b82d10696)) (q (w 0x5fe02283630daa 0x19dc57787290909 0x2ca43448687106e 0xb843d082ad08be) (w 0x8fc0bf808b0b62 0x1141b183170daa 0x8c3ce87950612 0x3743cf84c90962)))))) (q (q (q (q (q (w 0x149c168824a808b 0x1cdc3d4855106fe 0x9ac090417f8f42 0x5fc1728041043e) (w 0x1cdc3d48c59079e 0x1dec3d0846506fe 0x12c43a982ad057a 0x4402280dd0f3e)) (q (w 0x19ca008c08b001e 0x8c3ce8a8b1412 0x31642be40418992 0x8c28d853f0766) (w 0x2c3400a417f8a4e 0x5fc02a873909ce 0xd2c3cc80410f42 0xb8417182910546))) (q (q (w 0x8c3ce808b0022 0x11406e879f0962 0xecc62c818c8023 0x210c00e8381069e) (w 0x12c429382bd02fe 0x33404081208083 0xed41d98af90786 0x156258852712fe)) (q (w 0x1ea400c861b07dd 0x8c3ce840518b2 0x1ea4065892e819b 0x1cdc00e837f05e2) (w 0x15415682bf0ef6 0x1043d08465019a 0x3743cf80450022 0x270a008c5270ea6)))) (q (q (q (w 0x105c496404190a6 0x8c09b879c808b 0x336508866680ab 0x443be8055087e) (w 0x15620280230f3a 0xed415f808f1831 0x142c13186d501fe 0x2074364860f0c02)) (q (w 0x6dc60e80550ea6 0x1df45ff86d70f42 0xa941e140dd8022 0x27ba096c3b5025a) (w 0xa9439a82e50696 0x14bc07f83c3027a 0xdc3cc80230f3a 0x1cba09bc4ab17fe))) (q (q (w 0x283c146877b054a 0x2144178851b0702 0x1d4c09682bf026e 0x15625580550a4e) (w 0x1543d4896101b9 0x1df40dc80230f3a 0x9b45ff40558022 0x443be80db0f3e)) (q (w 0x3fc578401180aa 0x36e4b1847680ab 0x1e7400880af0f35 0x14445dc40af8046) (w 0xb941688ba50732 0x2bc37b84ab0542 0x21d443540dd8372 0x14bc01180dd0efa))))) (q (w 0x37603580af0dee 0x443cd83e91099 0x4b63cc80230f3a 0xa8409640dd81ba) (w 0x1bdc43a80750f3e 0x96c52f015e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2454426608218827105615690177101843),(2,67),(3,58279954948103),(4,1013431975707672733),(5,981897982155833478),(6,3099350253504691224580),(8,16711868596),(9,163),(10,119860593524869),(12,118211795648639),(13,119860593524871),(14,118207298977924),(15,119860593524883),(16,14942245541958624911366),(17,16711950516),(20,6896712543703496560642099014475796),(21,160531382312981),(24,139649050722388),(26,572012684523569183),(27,118211795648665),(28,1108009218089869462),(29,544759511601769955907880501392),(32,8458787436891633247941799075921942),(34,572024229395660831),(35,3468379716069084962823),(36,1010265461440143035058579062815),(37,15495837037348654850114),(38,227054990180374),(39,108209191496116882018344967),(40,8120885333),(41,38387305874368004245438489),(42,83020040503337),(52,569512266319569475458969960583),(54,93694961131927496867094537),(58,98966314983465),(59,940871306005502369440530448430),(78,8301958159064376705157),(79,105014636109975),(81,1031448024155627655),(84,62871743399174749788635270),(85,1013422629388877957),(86,990910129817165977),(87,16711581721),(89,567654133250246493398565449607786365861966),(93,423355409080950803),(94,123709689569486),(95,92915846799445),(97,125908847075476),(98,69823915677937124003561619),(100,609132998181477652247772029068),(102,2891817),(103,1108007568553951367),(104,117661972979867),(105,968373436022988947),(109,1044961022799749316),(110,16711581705),(111,140754200477865),(114,99516339626118),(121,7859245309593845407878),(123,1144052310102196423),(124,7707583076476418186702894232297478),(128,572024230268166185),(130,9150598491985956544632),(135,7707583076475643346885656292212740),(138,572010484829167641),(141,9408956494009484279928),(145,14362542231),(146,69825901346854),(147,14362534021),(150,136902419620020),(152,10330559509787341668357),(154,1013428127954018461),(156,4259929638372505564529364692962680494338179138),(157,572004984183578641),(159,68008866570379870677942408),(166,136904567070889),(171,1031445275242569881),(174,120410818699412),(176,1044949475913965701),(177,572013784303648838),(182,3984933620767869100057),(183,1108007568822427783),(192,9150125545847375175705),(193,1531277205459083284),(194,117111143178387),(195,9187523500931043066009),(196,176477454934023),(197,262472608284913012793250529311),(198,76775866388575340004491462),(199,886398317499545347399963230254),(202,160531382312964),(203,196819494387759),(208,1031423832416952468),(211,311734209167718168039075802347846675767449),(212,1026915284316102788),(213,8560329696077518348423),(216,7231934411149002154077),(217,32039670463543069605273606),(221,3911146640623465259033),(224,940871306079361403329406582830),(227,1121523316177625223),(228,1121523316177797284),(229,2621457),(230,126455716831366),(232,9187478468785342161058),(233,1121523314164293758),(234,162730472685604),(235,423386195809214484),(237,986405430476644500),(238,56826647007790112698964401252586405894),(240,9187519006127777194121),(242,1049438230926401684),(245,6789163017631221293095),(246,33618507507068717744276144028777235125292212174894),(251,26911522862),(253,9798992004),(255,33551602609418087808122926),(256,1121522215592493204),(258,10330568516986596392967),(259,10940022939),(260,98538375230493961503506473),(261,102266259734690),(266,463924093772226582),(267,8560325195776425787526),(268,3911169136079868846086),(269,1148554809278431392),(270,227057674961006),(271,70126183868677649702387846),(272,8302034753246813429790),(273,139654017433777),(274,1035944471051493460),(277,61151425197416948913107185813520982038),(280,127008022667411),(281,124830151204862002941583385),(282,1121527164602982598),(288,208914457780309),(301,572004986935042073),(313,122608030015634),(314,1121523315976626344),(315,136903627546793),(317,8302034749398522790045),(319,136904701288617),(320,136904835498025),(321,262474421489161483201370275844),(322,120960574726291),(323,224307217989731),(324,887298196832829572),(325,896305396087570564),(326,950348591616016516),(327,124804368744580),(330,202317387915312),(332,1459221259950268420),(335,1121523315238371524),(339,1031448024021835924),(341,1026937276964839556),(346,1468229558850871302),(354,66526963752991),(355,1040449725516660871),(356,1121527164602982526),(360,14832771252),(361,463926292325629969),(371,1013409433303359641),(372,1396255530918010930),(373,1031425481885515910),(374,77380661402825826122817742),(375,123324453603625287427956802),(376,1108007568822427798),(377,671088027363876889),(378,15053020595190753755202),(382,1144051209583911096),(383,932334193106534532),(385,9076811512392852299911),(387,119860593524899),(391,1711554781082427469),(393,1044949473028087879),(394,107606942186589563183054925),(399,8560316192426536075462),(403,1941645),(409,11806393638217872670786),(412,153934379556871),(416,3579082725447514112020),(426,98966315278352),(439,1878052727767605274),(441,1540281106178498585),(443,14757823148216879308818),(450,130857387729111),(463,828761849185116244),(466,6288156113757567189795192640692274),(467,572010484829167638),(470,1022612829947960112727198457881),(474,122060220711062),(477,123709488226454),(478,1108009218089869447),(482,122060220457095),(484,8302030245798761267240),(486,66527366520900),(489,76775866352537745550262422),(490,9224480046622016987283),(492,1013431976714248337),(493,38387490427381533314138158),(496,1585320401255964703),(499,193520556744781),(513,633893310382804293647429370012),(525,12544168821172140580869),(531,12080775289),(532,2555846082063747991168796903096350),(560,227061231525975),(562,15436906723),(564,3579051201349634146324),(568,720662262310944901),(569,108202772029177579880906789),(570,68009936495049693761577108),(582,1116958680835891208),(583,118211795779732),(584,3449113),(587,1071984270166769830),(589,1031423831812808851),(602,1860104853671370855),(603,4021845121114304954414),(605,490941842641666094),(607,572023679639347225),(609,1540401503373287455),(610,544983385748217876),(616,38387305937407951721775126),(617,15906472108),(624,14093884496543895789647),(625,1711538289481842710),(626,4649079464414407147566),(630,1144045712361316558),(631,8560320687229130383496),(632,139654017433774),(633,77078245489497428155171038),(645,21475172369),(669,153933305774099),(672,1148554809748234424),(673,1153058408100176025),(682,118211795648605),(683,70126220901775185808523398),(688,1013431426018943123),(691,9445746396612265189471),(693,9482775003198496850098),(697,186923084324932),(698,77380661420849021262217422),(704,19948751844240868136501252),(705,6510313489),(706,1769950938648330244),(707,69826371166256),(708,8523538463),(709,26106216494),(710,1823994134176776196),(711,26389956968468),(712,15090882344060360769542),(713,7748447747163028619411),(714,229256362557532),(715,8523395679379461947524),(716,391859901523345433),(717,1445714860523782161),(718,15054128489496455077954),(719,1720444884832018526),(723,1044949476048183449),(724,7859141725703172726920),(725,88520954478622),(726,1121523864993964185),(728,1121523315238346888),(729,841883854657747412419073966085),(732,1396233538000699417),(734,3514649),(735,3547417),(736,136905774579814),(738,120960574529683),(739,3350811),(740,3383583),(741,436896997040185369),(742,3547423),(744,3252517),(745,15790890358139135819842),(746,479135186944389064836617607713143665238047),(747,207266130018381),(749,15089819494548301324294),(750,27450146922),(751,3984960646211441074212),(753,26391030841352),(754,609134509597083172950638796935),(756,3547433),(757,14352044320389790793794),(759,1715922041267961924),(760,3022896),(761,14361501719),(762,27448393774),(763,32644723813277031559643172),(765,170982581944430),(768,3547447),(769,3579091739247999860761),(775,3547457),(776,38387195256960005696045132),(777,3252549),(780,3252551),(783,725163659156398110),(786,1878068121400131634),(787,14610298737421724516418),(788,1044961022799651012),(789,756685010740740136),(790,1044961022799560900),(793,222122824515625),(796,3449173),(797,9150598490336890830968),(800,17248813183),(802,3449175),(804,4686022494356817879087),(806,1143994578694602878),(807,56630687506439),(808,1044962121035686024),(809,3911128625126249611310),(810,963850593599782998),(811,7896021699202881994838),(815,101716705206406),(817,66526963794000),(818,7895967656007152246870),(820,1008886589873487968),(822,1878056576460955716),(823,3449189),(827,3383655),(830,3481959),(831,436896998315253785),(832,197370860912662),(833,98965845491844),(834,1153061707440578720),(837,3022969),(838,3481969),(839,136904701681848),(842,227056332455986),(843,657604719426961424),(844,9187509997278986576008),(845,14021056786419528933453),(848,1148541614467727510),(849,1117012568181407864),(853,32644723813277031559536645),(854,170430141186079),(856,7674552683927042113669),(857,1121531562514907305),(862,9187519004479382159494),(863,69825297309721),(867,959366236432547864),(870,123705863905296),(872,20804984882),(875,1121523316177952936),(876,828761848245551251),(883,1612476689999912967),(888,163280832479254),(889,1335320),(892,70126147105799939059515524),(893,193520556802065),(900,8523817063),(904,8523669552),(905,9076816019291618295955),(908,1116958684795822165),(909,122407650373614628820762655),(916,499956189527375938),(923,69825901404230),(924,628948804149573897389529006278),(931,1108003719121936531),(934,127548785221701),(936,1153045214430617760),(938,936857587298803845),(939,123160135065756),(941,1616862093402497118),(942,1121522215592526022),(943,1013406683718885509),(945,9224493560170953719986),(948,693271811877107680972560809990),(949,229254953082957),(950,991249),(952,74357498236005667501834391),(953,1008928926104912016),(954,549494686453735501),(955,1116972980930379896),(956,77682892794679637919309990),(957,981902929958592674),(960,959367887847760005),(967,32040334546329724088631300),(971,197369720045648),(978,436896998315393055),(982,8560316187477793742984),(984,572008835561725974),(985,125908376821907),(986,136347495112727),(987,122060220342407),(988,1657368648639635497),(990,26391030841380),(991,202317388062737),(992,24696938537),(993,463897152649945113),(994,10330559500991047294984),(996,1116976830026424440),(998,1878060425020145700),(1004,8264866510883817201760),(1011,202317387915335),(1017,210015244501039),(1022,8302034753246813462673),(1026,14610298739071461736514),(1030,13209264929290070597670),(1032,208914457788467),(1034,1044961022799421573),(1035,2892073),(1036,194065480204308),(1037,1040455223410835663),(1038,25636626526),(1039,1540282755446382614),(1040,141303285022943),(1041,12064648055249806393410),(1042,7821991510931818577945),(1043,572016533216935984),(1044,3416421),(1045,4058770140507771895876),(1046,1153061706769506511),(1047,3383639),(1048,3383607),(1049,20892398829588),(1050,210015244525599),(1051,3416445),(1052,549498534677430364),(1053,1720498211481452631),(1054,153937466564628),(1055,210015244730471),(1056,1153061708313116883),(1058,4058770141607484588068),(1059,1720545490481430550),(1060,188574767759382),(1061,117112082473053),(1063,1116968032187777040),(1064,1148539965200285846),(1065,3383679),(1066,3137917),(1067,828761848245624985),(1068,9445881507353288368288),(1069,69824827531295),(1070,117112082702469),(1071,549498534341771312),(1072,549499634927239248),(1073,117110069207189),(1075,1013429776953016465),(1076,990909030104211609),(1077,136904231551145),(1078,140754199847065),(1079,2150173131189928875084353894891550),(1081,68916594074382001775902852),(1082,101715094208552),(1083,940872817162826427322094436393),(1084,3416405),(1085,208915732930652),(1086,1062975421309026473),(1087,127008962699430),(1088,3514721),(1090,127008023134358),(1091,1031444175731146949),(1092,123709354033357),(1093,990878239953133701),(1094,1144050652847726677),(1095,1715931938080210966),(1096,140754199945385),(1097,69826371108912),(1098,3221536790),(1099,140204444541153),(1100,1121489226686472342),(1101,135802035544212),(1102,120960574922900),(1103,136905774579798),(1104,756688860037677096),(1105,210563859578960),(1106,1013422626637553797),(1107,47831977345055),(1108,1143996227424780312),(1109,574473397570477072627467960454),(1110,3911115110478942584878),(1111,140754200223928),(1112,3763487110841554223108),(1113,117110337872019),(1114,176473696837640),(1115,136905707946153),(1116,968383332164452484),(1117,136904768676024),(1118,120960709206164),(1119,70125040170545079710187655),(1120,69827109421148),(1122,127557107761288),(1123,32040223973969267557703684),(1124,8560118005444689322021),(1125,3137584),(1127,8412471949082828800005),(1128,3449209),(1130,991280),(1131,981897982156013608),(1132,1013430876867518624),(1133,999917328669024391),(1134,69827176546352),(1135,1108003719121903763),(1136,210015244525659),(1137,27112849454),(1138,140204444491960),(1139,1121523316177813670),(1140,6198542908513638301736),(1141,9224371956933029240979),(1142,968375085693083783),(1143,210015244632158),(1144,6308091860250353609142682482032660),(1145,574470978943998031080725840005),(1146,20804460563),(1147,572017631654445087),(1148,117111746961556),(1149,127557309071369),(1150,20937491109219495005680807752376008734),(1151,1121512867863625752),(1152,1333088032240377873),(1153,828750302903738501),(1154,574473397570256378650855964757),(1155,990910129817165981),(1156,1031448573777354916),(1158,1044962121102794887),(1159,127552476291141),(1161,1144007222541082709),(1162,991279),(1163,562167573879150958004445300478435702440002),(1164,123709689569413),(1165,1044961022799610052),(1166,8744801638214412869768),(1167,3449129),(1168,66526762426399),(1169,684613670324068376),(1170,68010268698575905854128144),(1172,69825498636313),(1173,207263780995097),(1177,95668787273862),(1178,3514711),(1179,1008872843427635250),(1180,1855552871975321687),(1181,22541666271249),(1182,208915732987996),(1183,140754200363239),(1184,3121509),(1185,74357719601440902301991080),(1186,140754200355045),(1187,2621481),(1188,6936836653536546730996887590084612),(1189,1148555905367113890),(1190,20805115926),(1191,1040457423171911813),(1192,1540278906014343187),(1193,3407920),(1194,1771072099553237975048),(1195,1031442524248465519),(1196,1787965337157812228),(1197,217728804421678),(1198,208915397386332),(1199,195719982784580),(1202,71637415141874402133049492),(1204,572017632325476383),(1205,1878068120527675443),(1206,1531305793096949828),(1207,1585366031391219797),(1208,17249058913),(1209,1878060425020145732),(1210,26575978542),(1211,69827109404769),(1212,1711538289951604774),(1213,4501491993328126410772),(1214,544994934714441748),(1215,1121518367436087494),(1216,574473699875723473220919165060),(1217,1013431976714281105),(1218,1121489226686472340),(1219,3984933620768339263536),(1221,12079800343),(1222,207266465431590),(1223,27448393777),(1224,170426852696089),(1225,14094434004423079108695),(1226,176474166648857),(1227,26390829457433),(1228,127008694296791),(1230,463918595072925721),(1231,1153058410314768537),(1233,391859901523238932),(1234,210015244525655),(1235,3394583760612538630164),(1236,8523669542),(1237,79171347423262),(1238,27917598742),(1239,15301713950),(1240,1121531562716209305),(1241,1540282755445891091),(1242,207266465505374),(1243,9372063005861863874720),(1244,120960574455877),(1245,136905708314808),(1246,9445746396066401747101),(1247,101167217672229),(1248,139654017376430),(1250,123709689569415),(1251,16711999672),(1252,4058770141607283261478),(1253,202316918161449),(1254,828754151395762311),(1255,70125593703468927250366550),(1256,6936846558568128991572802886901766),(1257,8560320698775479427205),(1258,3763563672035219521540),(1259,6789217052029650509916),(1260,46525130010744942251767831227258888217),(1261,66522131382292),(1262,108207937653510898394652755),(1263,8523817054),(1264,1035945576267300947),(1265,9076843046387410083975),(1266,959382182505652377),(1267,124806919266468),(1268,9371914347487110922366),(1269,968391031027835033),(1270,1013430327111630998),(1272,1148541614467629206),(1273,1612349146651205670),(1274,1044962121102721159),(1275,1612345298226036774),(1276,684626311486185496),(1277,127008962683044),(1278,3122275847721433683508483406770455181548396569),(1279,25636626542),(1280,1108003719927357575),(1281,69824827228191),(1282,170430141087775),(1283,3394583752915957235732),(1285,1787965337627713540),(1286,8560329651542263783449),(1287,950348592085876873),(1289,991273),(1290,15053020599039849799746),(1292,1261054626988498963),(1293,24696938544),(1295,936857587298787463),(1296,8412530502476195242009),(1297,9187519001181854236820),(1298,195719848296484),(1299,20803952659),(1300,139653010940109),(1302,1585336894333083733),(1303,130870131074887135841820697),(1304,414377897042845716),(1305,210015244730415),(1306,990909030104211613),(1307,1612345298024710185),(1308,1612345298226036777),(1309,1720444884026662943),(1310,7933032305682778628231),(1311,1396174161352769540),(1312,140202162667727),(1313,1144038015041675390),(1314,1612358492500041798),(1315,1144034165945630846),(1316,7859209291242790887558),(1317,66498779337645340180627590),(1318,1153045214564942029),(1319,170430141087763),(1320,170427658002457),(1321,208915397189701),(1322,75566055071188231870718099),(1323,227057674731542),(1324,194072325898262),(1325,11275468849),(1326,193520556744784),(1327,75264192551169895716790429),(1328,1878056576460955684),(1329,9372022477312031572104),(1330,25502244956),(1331,1035947774888738918),(1332,127008492937429),(1333,9150400304462475493524),(1334,1076480171736342663),(1335,6789217058628868120709),(1336,1720444882952527919),(1337,25636626539),(1338,6003855716497035077789106036744210),(1339,207264854622249),(1340,170427591024662),(1341,1878056576125411405),(1342,7932928713543084351635),(1343,66522131365896),(1345,732892543517704473420752953362),(1346,544994935452770340),(1347,66522131382280),(1348,1771072099553237975057),(1349,1603340847884836932),(1350,120960977641668),(1351,1603336998922854436),(1352,123709353599109),(1353,959367887847833753),(1354,1153045214564942031),(1355,557140121105158535093331165341),(1356,125909182669013),(1357,227055661408287),(1358,8120508433),(1359,10920927381589449711621),(1360,127008023158934),(1361,27717001319),(1362,141303956300000),(1363,1026937276494618756),(1365,1013430326977274009),(1366,1148541614467260563),(1367,1044949476651892871),(1368,195720251220036),(1369,8265123246852728389780),(1371,66526963810396),(1379,29058449430),(1380,1531274456948449348),(1381,125908376780947),(1382,176480139853846),(1383,8301863581822666064020),(1384,66526963810389),(1385,108210888628097960200814670),(1387,122060219670551),(1388,9076798001593969737874),(1390,633902378211985201893505482950),(1391,2941239),(1392,193520556818517),(1394,116010826244244),(1396,65894242622850078675615876),(1397,122060220211335),(1398,118211795656837),(1399,208914457829467),(1400,56628070391830),(1401,9076843046387410321519),(1403,1044953325009772679),(1404,8560316187477793636484),(1405,74357498236005667501834374),(1407,1044957722989609096),(1408,127557309087877),(1409,8560316187478465282246),(1410,25569517671),(1412,959366236633997336),(1413,1585320400517718047),(1414,140202431144134),(1417,1026890540740436053),(1418,7859141737249454194841),(1419,959375034069352613),(1420,1153045214095073440),(1422,828761847977156741),(1423,8560316187478397616260),(1425,207265324466224),(1427,7342560826347343609896),(1430,53332488675359),(1431,210015244574814),(1432,1720444883556900895),(1434,828750302635262087),(1435,959381083127947397),(1436,6198813158030546354216),(1437,188574767833182),(1439,3375225),(1440,8523669545),(1441,1121526065091354820),(1442,1108003720128938134),(1443,6678478045741919027240),(1444,756671264361996328),(1445,1121527164602982497),(1448,120960709206212),(1449,125908847075538),(1450,1612345298226176079),(1452,1603340847884836900),(1453,53332421566486),(1454,8523817070),(1456,990909029164490905),(1457,1531276106215890964),(1458,1720444884764966934),(1459,1540278906820018201),(1460,981899629007347752),(1464,544993833457491990),(1465,950360688592978068),(1466,8120582166),(1467,38387305910397901178683438),(1469,1031441426616230041),(1471,120960574963845),(1472,887310293809660038),(1473,544986138151632964),(1476,66527232278596),(1478,981897982155882520),(1479,572013784035155993),(1480,140204444549345),(1481,959366236768223379),(1484,65894242622850079749456006),(1485,227055460081689),(1486,436899747228958751),(1487,120960574529669),(1488,124809670992077),(1489,1468229559052197894),(1491,1148545463832297679),(1492,1031423831812808852),(1494,193520556818509),(1496,9372067521007168782520),(1497,125908377288852),(1498,1044962121572974728),(1499,140754200477925),(1500,136905707823257),(1501,1144037465621504206),(1502,9445746393866841620625),(1503,1108003719927685270),(1505,4685909895569301823513),(1506,1121495824964198548),(1508,17181909223),(1509,117112082899092),(1512,125908511531156),(1513,1153058408234393753),(1514,8707894651364685815941),(1515,572013784303648806),(1516,1008926177124515936),(1517,74357129229031411410845828),(1519,995408230879887496),(1520,959382183109771397),(1521,1148541614467727558),(1522,8191322730618124664967),(1524,120960574496901),(1525,1531274456680013892),(1526,12618144951404268347417),(1528,3911007003744437157892),(1530,119860593524916),(1531,828750302635253896),(1533,69825901404208),(1534,202317387923497),(1535,136904567349432),(1536,140754200338616),(1537,1333122117772058632),(1538,32040039520039329344274478),(1539,20805214246),(1543,1540282755446382617),(1544,12618969110132251762695),(1545,95668787273879),(1546,841827035218026043280617299989),(1547,12986944727638283509791),(1549,1035945575865442455),(1551,33550864654078496276004868),(1552,69827109306406),(1553,756674562762661928),(1554,202317522313264),(1556,135802035544228),(1557,1062977070777655460),(1558,66522534060052),(1560,24093122663),(1561,59243416400319521383055493),(1562,1860056472005419078),(1563,69825901404201),(1564,1720467425155801128),(1565,208914457813083),(1567,9445746397716004700312),(1568,14647034586384019038212),(1569,2150158272886700134584116373004294),(1570,1108009217821393103),(1572,9076870067984168173734),(1573,8781690632659889864870),(1575,1950285696326287382),(1577,1589821251701121029),(1578,153933305790469),(1581,1013431426018992285),(1582,21945466926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752872 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b4108831b034d 0x4b40e48b431236 0x118c5a5857d09ce 0x44011879d128a) (w 0xa0403a879f04d6 0x14bc05786f710ea 0x22040d88444825b 0x8ec0db81d90bce)) (q (w 0x1e7409687a101ba 0x2bc37b88750046 0xfa45f541378a5e 0xa441508799027b) (w 0xb920bfc0230f3a 0x4dc1a5835706aa 0x7642f0887902fe 0xa0409687a1036e))) (q (q (w 0x1e7403a823b0f3e 0x374008879b0046 0x2bc29786f710ea 0x281439a40758e2e) (w 0x264c0db86c90c02 0x1e744e385450f42 0x1e6c03a82810046 0x21ac3be40118022)) (q (w 0x4603a80230022 0x2b82011c98b0ded 0x1d61f0869b0316 0x2b245b1802d0531) (w 0x256c2fa8613142a 0x24541f3843f088a 0x3544c5812e805b 0x2be01b8bd10dee)))) (q (q (q (w 0x1e6c06ec40f13bd 0x443d3879d0032 0x1e9c06e879c825b 0x255c3cf41378022) (w 0x1a7c5ae883710f6 0xfa409b879b0a6a 0x443d3812d0f32 0x2cfc3d3412d8f3a)) (q (w 0x11843ce41378022 0x2b443d34137826e 0x155455b417f8022 0x1e9c3ce817f0f32) (w 0x5fe09b879b0022 0x22b40848a7904f9 0x17d4177418b8852 0x20dc05789150f3e))) (q (q (w 0x198c354869f0b7e 0x1e8c3cc85550a72 0x1e9c09b879b0f2a 0x62a057c79d0022) (w 0x1a6c52e832d12de 0x4dc09687950f46 0x180430786f702fe 0x1a7c41b88790d52)) (q (w 0x2bc29a86a71102 0x2be00887a70f3a 0x1cd2096c1ad10fd 0x1e643ca87a300ea) (w 0x220434f883710f2 0xdc48a85350d4e 0x1e7409b879b015e 0x98a01bc0110f4e))))) (q (q (q (q (w 0x18040db8a7715ae 0xdec1cd40758d52 0x1e6c028879905a2 0xea057c0110f4e) (w 0x219c38b85c502ea 0x1e6c0288799015e 0xb4400887a7006e 0x1e6c028879910c6)) (q (w 0x2fd201dc0110f4e 0x3541b0835b015e 0x16fc3cd8037107a 0xec37b85350d52) (w 0x1ff201dc0110f4e 0x1443cc871707f2 0x1e9c01d80370f36 0x248439a403b8022))) (q (q (w 0x1e9c3cd803b080a 0x1db43d3403b8022 0xec057c6d50022 0x109c1b380368077) (w 0xbb209bc0110f4e 0x7a4580417f8602 0x52405c834504de 0x20c07580970d62)) (q (w 0xfcc2f28bf50d06 0x5e422a871707f6 0xdc2188011155a 0x20e3d4803b0a56) (w 0x1e8c0418b710ded 0x4dc00887a70f2a 0x5d40114083815e 0x2a5c4f84023806e)))) (q (q (q (w 0x10c43a9802305e2 0x1ea401d852b006e 0x8e38b808301fe 0x14dc34e885316c9) (w 0x137c329893c806f 0x20dc26f84bb09ba 0x1e8c26e85330d3e 0x8c00887a70f2a)) (q (w 0x25e0848b708107 0x1e6439a841d0105 0x8c4ef803b0032 0x8c5ae80110f4e) (w 0x1dea008c0110f4e 0x8e1a28019860e 0x23845d681ff0885 0x214c4408a3b14e2))) (q (q (w 0xee46a869d0d4e 0x1b72041c06705c1 0x2be0b9827d0b36 0x8ec5e288d50fd1) (w 0x4de00880ed0486 0x25d45f88a0b09a1 0x1324355418b848a 0x141c3d787e50316)) (q (w 0x4dc37f88cb1466 0x6a09bc5030476 0xb1a0c5c3bd0606 0x10d40bf41a7823e) (w 0x14ac21a82f08363 0x77e1fb889c8373 0x23b40fd41e381ea 0xd220f4cb1d14fa)))))) (q (q (q (q (q (w 0x1bfa0ffc2b7085e 0x1f72107c6fd00a2 0x92e3f5821180a2 0x9be38f80510e39) (w 0xa063ef80510fa1 0x5a214bc03305fd 0xc9419081c9049e 0x2d0a159c32709a6)) (q (w 0x27ec150824f12ca 0x1bba163c68f093e 0xb4637a89f91406 0x7ea176c8531075) (w 0x2712178cb9f0b8a 0xbc41cd8a2306f6 0x116a17cc0fb07f2 0x146c3b8430386ca))) (q (q (w 0xb0c217881b076a 0xc46510826c860b 0xc5e2a684071071 0x221218eca210021) (w 0xfcc00a43218a36 0x244c3f5434587f6 0x59c0688762869f 0xbec192872d01ee)) (q (w 0x93c48d862d064e 0xe1c5a181c9049a 0xb2423189c7094a 0xe9412288b081ef) (w 0x8140988b670662 0x18d42df882f075a 0x1204478838f0c7e 0x726088836d000a)))) (q (q (q (w 0x1af4114805b14c5 0x164a102c46311ce 0x291c1c181530246 0x81416082b903f6) (w 0xa7439681c901aa 0xb2440a80f70522 0x203c292846708c6 0x12943f5834f0f26)) (q (w 0x3de4e382690e1a 0x2bca0a9c23b1849 0x1a3439c815303a6 0x1e4c1c385250c8e) (w 0x72640084a5069e 0x7245b382ad0e71 0x12943f5836d070e 0x1dac12089fc8393))) (q (q (w 0x1a4c34485bf106e 0x15f426481530876 0x1e4c407800509aa 0xdb408883a9069e) (w 0x1c4e841d38fd6 0x203c41b876b0482 0x4444d684c906da 0xcc40e98497035a)) (q (w 0x4441b684810752 0x74e15684a50fd6 0x1f9c12088230411 0x1dac34684c90476) (w 0x190c32385e9106e 0x1424081d30c96 0x24fc1a78793101e 0x1c3407b8801094a))))) (q (q (q (q (w 0x16620e9c9c704d2 0x11ac197810f035e 0x4c4264815317fa 0x16fc41488370d1a) (w 0xeac32586430c8e 0x20040e4845d03a6 0x9a4386811101ee 0xdb44078005138e)) (q (w 0x3de1a787930fd6 0x42087c30f1159 0x25c45e440f781ee 0x74e13f80108393) (w 0x16432680c90e59 0xa7c58082e30646 0x111c2258449148e 0x2f242528999060a))) (q (q (w 0x9d428d83b3110a 0x3dc15e852503a6 0x1e4c09483108193 0x8a613480108413) (w 0x3243fb82090e1a 0x3dc1d181d3138e 0x7840e18a628193 0xb244dd86d710fe)) (q (w 0x3dc25282bd0192 0xbe439640c98a4a 0x3243ee8bc90afa 0x3a412b40c98022) (w 0x3f413640f78492 0x25ca0e1cbe90742 0x3f400841e18992 0x93658a80108413)))) (q (q (q (w 0x17d2136c4cd1021 0x6ee002859d0376 0x125c164ca6d05c5 0x42187c2e105f7) (w 0x30540c1431184ce 0x26943608879074e 0x60e1f4836d000a 0x21ea1a7cb910191)) (q (w 0x47c0fd43519282 0xd5e584801086ab 0xbe600882f90dd9 0x14944a189c10409) (w 0x11521b1c49f08c6 0xb2c0b28b8d07ae 0x2d0c15c8561053a 0xacc0728afb03f6))) (q (q (w 0x20541b181f9038e 0x127c23181d30a4a 0x9d437f41c78d1e 0x74c231817705a2) (w 0x1c042af81c70dda 0x1c041a786ed0022 0x8ec4a941c7893e 0x21da159c1d30dea)) (q (w 0x8ec002858709be 0xb2c44b80c88597 0x71c38182b3106e 0x1bf40e986f50e0e) (w 0x271a0e3c70105f2 0x71e0e382b38452 0x165a168c99f0021 0x15e416842f986aa))))))) (q (q (q (q (q (q (w 0xbe408e8596869f 0xd563d286ee85f3 0x1bd411d82c70dfa 0x1bfc00881c703a6) (w 0x7260e481c686c7 0x6b412b81910bed 0x139c24b851d08ba 0x76a1b5c2b9174e)) (q (w 0xdac5c641db86f6 0x1bf407d88f903b6 0xd5400884c90476 0x1c0c11d81c70392) (w 0x1bb425281d30dea 0x1bba0e4c6ff06c6 0x278c4fa43558b12 0xdc65e2801086c7))) (q (q (w 0x7221c1c269138d 0x26fc53041c98566 0x29bc59a801c8567 0x761348a7d01da) (w 0xee424b80ff1299 0xecc410849684d3 0xaf45e481ad0a36 0x8ec44a84a504ea)) (q (w 0x10ec29283830dea 0x440e381c903a6 0xc861908274838f 0x74c0e481c701fe) (w 0x5cc00e8010838f 0x13f41a988ac803b 0x214c34688e1096e 0x182c25c84df09ba)))) (q (q (q (w 0x1413e88930c0a 0x1d3452e41c98476 0x20bc333838b16ce 0x16dc2da85bf10f2) (w 0x29720e9c36d07d2 0x21e432d838b121e 0x1ac4a48643105e 0x36406b81d30266)) (q (w 0x12041f4836d134e 0x74e0e38111094a 0x18042df806d025d 0x1b608881bb0cce) (w 0x4cc2df86670375 0x74c3c187d700da 0x4413f81c70222 0x68413c820a80db))) (q (q (w 0x15a42b780d1018e 0x118c3b0856b09d2 0x205432a857d0492 0x2972068c4a508c6) (w 0x3441b1834b019a 0x1e1451084631696 0x71c21d806d0f9e 0x14942528bc904fe)) (q (w 0x81411a406d8022 0x29d412e40cd894a 0x1aec30085e9144e 0x1f9400282cb026e) (w 0x16e2068c23b0e3e 0x158c26a8495035a 0x251c302883110a6 0x152c06887e108c6))))) (q (q (q (q (w 0x1f3c3c28b910192 0x129413f81c70fbe 0x158414540d18a4a 0x1d140294137868a) (w 0xab450180050e76 0x246458040538476 0xc540d78b768377 0x13443d886390cde)) (q (w 0x1d143a0836d0096 0x280c08880050e76 0x33439c845d0476 0x34413f81c700a6) (w 0x4425280c900da 0x1e0c42d87328097 0x1b4068827f0096 0x2c0a025c0c90022))) (q (q (w 0x28fa029c4a5019a 0x188411541318262 0x1644417891f0d1a 0x1c30286090c16) (w 0x8ec088800504fa 0x1f443f8878706da 0x1b4068804b0af2 0x2f2413f81c70902)) (q (w 0x6b444a40078022 0x15b424b804b8476 0x3fc25287870afa 0x9d428d83b30642) (w 0x235a036c525057a 0x1ac5208b0d0b62 0x16fc52b81330192 0x1e0c57086670cb6)))) (q (q (q (w 0x1b5c1d181c71442 0xecc202832101fe 0xaf413f82750a36 0x8b405a40d18a4a) (w 0x2d20e9c22309e2 0x125c609865f044e 0xc8c02c809503a6 0x6ec14f82e300a6)) (q (w 0x266418284490896 0xecc068806d1722 0x9d415e83210a36 0x9fc0e38129000e) (w 0x149425285451792 0x7c09040078022 0x26641828ba10316 0x149413a83790642))) (q (q (w 0x14e25281c70252 0x1b242df85f30255 0x16c24b84d511de 0x35416082e300d6) (w 0x1124142839b03f6 0x1b642e8405088e 0xd9c2f98a5b1129 0x125c0d6805b05c6)) (q (w 0x5c0aa820309e2 0x8742da40b58582 0x3ec05a40d18a96 0xfc428a839b07ba) (w 0x2224160801b031a 0x32413f805300da 0x2f2429280071722 0x1b60e38011094a)))))) (q (q (q (q (q (w 0x7ec14283f1003d 0x1c42e888900da 0x21ec391406d8022 0x24ca05ac6c1106e) (w 0x55624b8349014e 0x2d62a580b50ac5 0x111c1fc815509aa 0x7ec04a828507be)) (q (w 0x2f2413f81c70252 0xb8c5c880c9058e 0x55615c84a506b6 0x13541ef83f90169) (w 0x4ac088871e816b 0x2d41cd80d501f6 0x16c24b84d501a2 0xae4171806b02aa))) (q (q (w 0x71c42e806d06b6 0x12945c880c9058e 0x4413f800700a6 0x288c07e828c80a7) (w 0x146c252852506c6 0x27145cc406d86fa 0x5205ac36106b6 0xa3435e83f70572)) (q (w 0xdf405a836300da 0x4c029851b06f6 0x1294008827f0a4a 0x23cc00a4053800e) (w 0x9fc14686bd0572 0xdec28d851f094a 0x4c1c9839506fa 0xb044f182e080db)))) (q (q (q (w 0x5600a8ae881a3 0x146c1c980d100d9 0x2922036c525094a 0xa2a07ec39d0026) (w 0x4a409141558026 0xf445c9818d838e 0x3f414d8155003e 0x217415c82bd0582)) (q (w 0xfd439040fd80da 0x8ec264836a83a7 0x3a45e486410192 0x1fb413f8787094a) (w 0x74c00f81850542 0x1f7a101c1850536 0x81607f81110642 0x110444a84f51475))) (q (q (w 0x180452c81ad0d92 0xd1c13480c9092e 0xf2c399801f1482 0xc8453480ff080a) (w 0x9fc0e38a210f0a 0xa6c1ef8525094a 0x63210ec1850542 0x8cc49c418d8746)) (q (w 0x3dc0fc8b168447 0x32427384971266 0x164c0ae801f0446 0xa6c101821d031a) (w 0x71c00b818501d2 0x1b41ef84a504fe 0x2b1c333401781fa 0x16c171834b088a))))) (q (q (q (q (w 0x1d020aec497035a 0x1984346873302a6 0xd2c48689aa831b 0x1354596818d088a) (w 0xf7c0e3811102ba 0x1ec1b4415d894a 0x63616d82e10632 0x9fc0fd82c702b9)) (q (w 0x5c07e806d10ba 0x576008800700a6 0x28843c28a010ef1 0x9fc0e381fb058e) (w 0x217429284a51792 0x125c1648bb483f3 0x29a450080590796 0x28843c2862b0642))) (q (q (w 0x9fc0e381f9019a 0x574252852510ba 0x14c00b80fd00da 0x2252066c011000e) (w 0x125c3ef81ad0222 0xcf419f8a690476 0x12940e383190036 0x23dc39f415d8f0e)) (q (w 0x135427380c98192 0x8e419084970fbe 0x1b7c02c805b0036 0xb6c48682e30536) (w 0x74c3c384a502ba 0x3f400b80cd0cd2 0x4413f806d10ba 0x1c8200bc053000e)))) (q (q (q (w 0x16e1bd839b01f6 0xbea036c205038d 0xc845008b5100b2 0x336252852506f2) (w 0x18e02c8063061d 0x6c273823b0191 0x146c26a83990536 0x1e1c2928499092e)) (q (w 0x16c13f80cd0fbe 0x1b43c3804b094a 0x146c42e404b84fe 0x9fc02586bd0cd2) (w 0xa8c0e1404b850a 0x19a4160804a80b7 0x12942a2805b050a 0x1c8a025c27f0a4a))) (q (q (w 0x4bc2dd868d1396 0x71c08880d501f6 0xdec536849280db 0x3261cd83a10a36) (w 0x1c540e3806d1441 0x32412780fb13f6 0x14942a2827f0696 0x2a6c387406d894a)) (q (w 0x2884088812b0b6a 0x3ec13f81c70e2a 0xb8c511806b01aa 0x12c252806d0eba) (w 0x12c14786bc8097 0x12942a2805b050a 0x552025c27f0a4a 0xa1402d804b0582)))))))) (q (q (q (q (q (q (q (w 0x15140038053002e 0x4413f8525094a 0x5e2c4873e800f 0x5ea025c1111275) (w 0x14e22c8349014a 0x28fa005c01b0015 0xfcc005405b9416 0x2a036c3fb0ac2)) (q (w 0x5dc181400b803e 0x26f45de800a8193 0x1ff2066c1770192 0x42409940fd86ca) (w 0x14042fd825e82ab 0x17bc4ae415d8a12 0x22520e1c3ed0526 0x6c00a41c7845e))) (q (q (w 0x74e26e84ba802b 0xea20fcc21904b9 0x206452e420393aa 0x1d44216800a840b) (w 0x1b2064c0c908ae 0x86e2bc821b0d0a 0x37e2bc852301bd 0x15c417b833f0805)) (q (w 0x306a10ec17f0aea 0x21a42d38899163e 0x12c40038093163a 0x22dc2888277029a) (w 0xa1434b422384ce 0x2c0404880810db6 0x207c1d782ad05c6 0x72c38f811102ba)))) (q (q (q (w 0x1b2430784d70dda 0x152c2b286c30c8a 0x111c22582230e4a 0x4444882770892) (w 0x5762588405000e 0x7ec04088bf05c5 0x1f740188781050a 0x112422387eb017e)) (q (w 0x12c4133889104ee 0x5743964223901e 0xb9c008415d81be 0x2d644648bfa844f) (w 0x1b0441484c917ae 0x1afc3f0422b965e 0x88a116c8010e06 0x99c25884050456))) (q (q (w 0x1c1435f87e28447 0x9dc11682231012 0x1c0088227029a 0x1ca2111c40501be) (w 0x8b627c84fd061a 0x21ea0aec22302b9 0x18644024223960a 0x20aa119c33115a6)) (q (w 0x169c170834b0522 0x10640f642358126 0x27cc0d6845f0456 0x20a46188b550c92) (w 0x158c362868d0d82 0x99c0f6c54b09ae 0x9a60a680108473 0x9dc38181ed0dfd))))) (q (q (q (q (w 0x12c40088267029a 0x9d60038705000a 0x132439b82ad0469 0x53439184d708be) (w 0x8d62588011044e 0x8d400382270e49 0xf45ed422784ea 0x1c29388ed043e)) (q (w 0x24c5fb89850962 0x11442d3403d84d6 0x7c410f89cd00ce 0x12c400383870062) (w 0x87e436809304d6 0x85a11ac1750e59 0x9a43d6403f807e 0x87c258864d00ca))) (q (q (w 0x9ac0498bf71132 0xfa032c235130a 0x261401e8065001e 0x89c3868093046a) (w 0x57406f80070de6 0xfc4546403d8962 0x19606f8912807f 0x1fac10fc2770021)) (q (w 0x89e3ee806580ca 0x12c41728a43007e 0x37c113403f81be 0x6b418881f0844f) (w 0x2a2c33586770912 0xb8c156845f0992 0xc400388090962 0xb4c3754235870e)))) (q (q (q (w 0x1c404834b06ce 0x7441f8877a84d3 0x2004134823483a3 0xfc14882270542) (w 0x37c032403f81be 0x99c07486d880cb 0x8d61fc85c4844f 0x1f7401882270021)) (q (w 0x22c040864d00ca 0x7b201fc0df007e 0x1fec05f4065800a 0xdb412d874300ca) (w 0x1cdc618823280cb 0x8ac22f822309ae 0x1943f087e50fc6 0x99c0a68277000a))) (q (q (w 0xf425880070022 0x7b43e94065807e 0x1eac2588267029a 0x2fe00880070faa) (w 0x19405f821f0f9d 0x4c0e84065807e 0x2fe1bc897f1112 0x99c5248b810739)) (q (w 0x2c15d80130022 0x37e03283f707e2 0xbfc00882671165 0x12c41718b010102) (w 0x5840fd414d8026 0xaec06f837d0726 0xfc4005835b029a 0x37e258806507ee)))))) (q (q (q (q (q (w 0x7ec0a6c2850021 0x2d20b0c08b0102 0x2a645a982e506fa 0x8e439141d18542) (w 0x1c39287170e3e 0x5840e880050962 0x2fe00984b1017e 0x44258826714bd)) (q (w 0x19401f80df017e 0x2714557403f82ba 0xd4c48b40658016 0x13244ae88610d5e) (w 0x2fe2a5845f09ae 0xfac21e87970271 0x117c59784e1017e 0x2fe26b84c90a96))) (q (q (w 0x1e4a06fc1b703a9 0x1be209cc7871722 0x283c4d88217001e 0x12ac003839d0a22) (w 0x22840aec7b30542 0x5861d187830e9e 0x74629383791889 0x1c291842d02fd)) (q (w 0x7b62a1801083ab 0x2fe05f885510f5 0x6ce0de81bf0365 0x1e1210bc2b71479) (w 0x105c01d421f80a2 0xb944e98b268077 0xe641be851b05b6 0x237c31542278542)))) (q (q (q (w 0x8ae1bc8bcb17c2 0x8ac1cc805917bd 0x14ac46b8b450536 0x8ae58683791482) (w 0x8ce3548c4f0d39 0x1c5211cc5350f21 0x9a645e826787f2 0x10213ac3871142)) (q (w 0x16dc2da83e51062 0x106084812f1462 0x9de00880fb0e29 0x4d400842798f06) (w 0x1c020878a826b 0x1e343bf80970f22 0x42020c27901aa 0x10437a80ed81da))) (q (q (w 0x3b438a40418e2a 0xa161f48a3084ff 0x2d1c1de836111ad 0x15e4229882d0022) (w 0x233a147c4310a56 0x268c1c78283176e 0x1e2c3c288f506da 0x1c2918579051e)) (q (w 0x21e441880970f22 0x16d41ef83e507da 0x1dfc0978a310b6e 0x1e1c08487930f1a) (w 0x10413f86f5050a 0x4213fc71501aa 0x9fc13c40fb81f6 0x135c003878a84f3))))) (q (q (q (q (w 0x1cca13fc7930af6 0x6cc4c84045808a 0x1804399828f9462 0x1e343bf84450cce) (w 0x1e0c1f480070f16 0x2d8c2de85d2853f 0x122163c3e90052 0xb261f486670bba)) (q (w 0x28408385c902d5 0x17d42ed8605029e 0x1241f082c90b8e 0x199c57082c701ae) (w 0xa3a024c3e90c7e 0x1ccc024c0490c02 0x1e343bf829f069a 0xfa418480070f16))) (q (q (w 0x152c02240a18f06 0x1c52083c3e9008b 0xfa42c186d3003a 0x53e3c1801d8dea) (w 0x94c00840a18142 0xde413b8bca82d7 0x23e438a40a18142 0xdb4474429f84ee)) (q (w 0xa7c3c182c987d2 0xed2050c0a10f0a 0x6e446b84370ef6 0xcb4163429f8e9e) (w 0xc2c43c8667087e 0x4bc10285b70b7e 0x1dfc14f80ff140e 0x1e4a102c3e90f1a)))) (q (q (q (w 0x1cca163c205008a 0x25ac12e42cb84f2 0x9b413042d38a96 0xb4c3c9829f01fe) (w 0x197430088370366 0x1e2c3c6877f0cce 0xb1c1f383e9000e 0x76050801d07d2)) (q (w 0x122a083c1070f05 0x17f4290867d08ba 0xa3c39481b30196 0x5bc15681290242) (w 0xefc21a8551161a 0x1e343bf8a4111ae 0x1ccc29380070f16 0x235c19480488197))) (q (q (w 0xa7c10280cb06fe 0x1ccc0838793029e 0x1dfc3c183e9003a 0x284003878b0f1a) (w 0x6e41ea862a803b 0x119446b82bf0aa2 0x2f4452082a30456 0x149c00e848f06f2)) (q (w 0x12600380a10596 0x7445e83df0089 0x7602487930596 0x21a2022c2490021) (w 0x44297887515ca 0xdb41f48b9c8093 0x1ab40f085f88143 0x90c28f89e50522))))))) (q (q (q (q (q (q (w 0xf7c0b0878904a6 0x4429788750092 0x1bd2024c0a10f06 0x1ccc3bf80490b96) (w 0x126165801d0f0a 0x2a82050c7110f15 0x93c0f940cb823e 0x304350410783de)) (q (w 0x94400840c7818e 0x58612a8010829f 0x4207ac0f50021 0x964008416f84ae) (w 0x386070801083e7 0x42074c0e90021 0x99400840f181e2 0x66e0cd8010840b))) (q (q (w 0x42115c2470021 0x694008419d833a 0x91e34c8010834b 0x42124c9e50021) (w 0x279c008424f93d6 0x94e535801084a3 0x4212ac85d0021 0x55c0084257920e)) (q (w 0x9665d4801082af 0x42130cb810021 0x2f4c00840d381a6 0x9b65c9801084cb) (w 0x42147caed0021 0x126c00840ad815a 0xb1e5258010853f 0x420c3c1870021)))) (q (q (q (w 0x292400842d394fa 0xbee614801085cf 0x4217fc9d70021 0x215c00843039136) (w 0xc3640a8010860b 0x420f2c1e50021 0xe7c008430f97aa 0x4fe09f8010862b)) (q (w 0x42190c5ad0021 0x61400843459526 0xd4e4598010830b 0x421b0c8ab0021) (w 0x1b1c00841a18342 0x396072801086d3 0x42175c2eb0021 0x2dcc008436b9556))) (q (q (w 0x7a60f480108707 0x421c7c6570021 0x78c00840f781ee 0xace159801083c7) (w 0x421caca350021 0x1c3ea4011820e 0x1fc1c741078fb6 0x253a1cfc143028e)) (q (w 0x135c56943a588c6 0xcdc43743a788be 0xcde2a58563103a 0xeb61fa83fd0015) (w 0x56e0ad827302fd 0x225437781190dfd 0x5ba139c5710862 0x64426a82730a32))))) (q (q (q (q (w 0x8ec0db85df1392 0x117c01f86f50992 0x2edc38180070e0a 0x9ce38585230af2) (w 0x1dda1dec23b15e1 0x1caa1e1c07b166e 0x77c061820107f2 0x139c42288068187)) (q (w 0x794259420189aa 0x15c0308065093a 0xaec0c882010692 0x146c05a801b02de) (w 0xbc40ed85110a3e 0x1ba411f814d0736 0x4c39583f91306 0x1ffc26481df0236))) (q (q (w 0x8ac29040578186 0x13ac03440618aa6 0x9b40fd8053014a 0xb3416b806102b2) (w 0xfe40bd82a30726 0x10cc1ad8459152a 0xb7403d81fa80a7 0x6144208343166e)) (q (w 0x48c0bd8053073a 0x148c29f803f000e 0xfe41ad845903a2 0x7540058433152a) (w 0x1c232857903be 0x2f2029c0c300ae 0x17cc578405786b6 0x1a639280618476)))) (q (q (q (w 0x1f3c11d810b15e1 0x1a438a40a58e76 0x1a6139803f000e 0x181c41b895d0e45) (w 0x10c422983df128e 0x1c542bc81d500ae 0x1a4218821d0a92 0x15e401f8523000e)) (q (w 0x1cc2f1406980a6 0x1b6c11d80bd836e 0x1b3a061c783020e 0x2a0a05ec0bd0f86) (w 0x182448f84910f8a 0x1cc084827d112a 0x200c3fc86e30e86 0x8ec0028007017a))) (q (q (w 0x204426c865280e7 0x20dc3468a5109f2 0x1814303860b1062 0x42444a827d037a) (w 0x1e243998a5b0992 0x30c039878d0f16 0x1a410d8177000a 0x14c1398007007e)) (q (w 0x2ff419784e4807f 0x1324305868d02a6 0x202c0db81af04fa 0x1a63ff87910476) (w 0x1ce11d89970e91 0xfc2af80690f22 0x29ec456406984e6 0x132441b82410ca6)))))) (q (q (q (q (q (w 0x30e115816e817b 0x116a091c3d102b1 0x2c6408289bd0c76 0xd8428d8bb282b3) (w 0xb6c172805d05ce 0x27c2bb405d830a 0x2e9c27384a91896 0xecc28d8517076a)) (q (w 0x290204fc2bd0a5a 0xde4444417b86f2 0x80650f8b4483cb 0x48401c80190771) (w 0xf7200ccc450316 0xeec10383070856 0x6428681210512 0xeec4f6801a8073))) (q (q (w 0x15ec61f401b857e 0xe6401c801b0762 0x64293852b16fe 0x660a681e506f2) (w 0xe64144811f0035 0x4a45f480e30de6 0x6200dc1e506f2 0xde41cd801b026a)) (q (w 0x1fe426488c08033 0x200200dc8071012 0xa443848039879a 0x204c1a8895e81c7) (w 0xa4400d80e30ffe 0x206c0608bd1073a 0x7c0e8817b0776 0xfdc1f883df06f2)))) (q (q (q (w 0x31741d340c18032 0x21ec32486af0cee 0x252071c54b09ae 0x2bac01983c301e6) (w 0x2ecc31682dd095e 0x204c07187ff0542 0x4c1bc83a31016 0xa5a019c17b0652)) (q (w 0x2ecc04ac2dd15d6 0x252071c3790542 0xdc01c4095872e 0x4c071817b0066) (w 0x6c1bc839d0522 0x7ec02f81ff09aa 0x38c04a839d0546 0x206c62280ff0a1e))) (q (q (w 0x7440bd83bb085e 0x4c00580570ef6 0xfdc1f883df06f2 0x1f3a00cc0c10032) (w 0x19dc406401b904a 0xde04b873a8067 0xe1201cc7ab0fae 0x144c0b0405f89da)) (q (w 0x306137872a812b 0x1fe03f811f0281 0x11fa071c0fb0e3d 0xf2090c4af033a) (w 0x30dc3c2403d8252 0x1f8400387e3007a 0x1fa411488e50fd6 0x23944d487ea807b))))) (q (q (q (q (w 0x8a400387e3036e 0x135c080414d8f0a 0x5360a687e88203 0x143c14f8665048d) (w 0x53413584ad0a8a 0x15f401ec7e9007a 0x5363f4886d0abe 0x1fa444f8bb90fd1)) (q (w 0x35404a414d829a 0x2fe1f480be8317 0x135c0a689690f09 0x1f7c3f480070fc6) (w 0x26ec3f041d1807a 0x1f7c057871e83cb 0x5343c2823b007a 0x1fa429181e50992))) (q (q (w 0x1faa01ec7e90452 0xf639e803d03a2 0x1c3f18055073d 0x8ec3f48229007a) (w 0x51201ec14d0f0a 0x97c36e80ff00f2 0x90c0228655153a 0x7cc0b58785034a)) (q (w 0x14d4354860104b2 0x7ac46a4055807a 0x1f40a7824304ba 0x14d43548601033a) (w 0x15602a838f007a 0x1543c28a130079 0x1e601d853480ab 0x522057c04502d5)))) (q (q (q (w 0x84c021414d81da 0xc3a0a7c1a308fa 0x3cc145814f09a6 0xb7428d82f70576) (w 0xa843d98013141e 0x1c5406f872481e7 0x1cac29986a90bd2 0xff4192847d0322)) (q (w 0x12ac5bd851b02ae 0x1284079837b002a 0x4c50782a105ca 0xc6420040f38f66) (w 0x66418d84d2829f 0x146c150890910fa 0x6dc453419981e6 0xf40e8c7490347))) (q (q (w 0x1e44374823d100e 0x14cc26b8b2283cb 0x1e1c3f787f70476 0x13cc1ef834b0cc6) (w 0xcf417084a103ca 0x5419f835d0676 0x55c07a831902ba 0x283c07980b50332)) (q (w 0x144428b837b06f2 0x2d63d982a10026 0x2d605a82a10491 0x3ce1be837b0029) (w 0x1cf20abc0970e7d 0xec39e415d812e 0x6663f2803b8a72 0x1ba2073c0e71595))))))))) (q (q (q (q (q (q (q (q (w 0xb6416a83c30b06 0xfe428d87f51236 0xe845d988f907be 0x1cac15080fb01ce) (w 0xa3c07481fa81cf 0x128406d40e997a2 0x2bc206dc80708c6 0x1caa0f2c23b0222)) (q (w 0xa841d081eb81f6 0x90c37880de83ff 0x6dc0f9816b0322 0x7fc15080db0222) (w 0x36e0f580b50e16 0x36c3f481eb17a1 0x484192891c81b7 0x7fc06d8791095e))) (q (q (w 0x1dda06dc0e70542 0x3dc00882090106 0xc94269820d02de 0x67409089090a3a) (w 0x4607382a1095e 0x4406d80b504e1 0x1db4369401183fe 0x9d461686f48107)) (q (w 0x36e134873301aa 0xa4451282a10f11 0x9dc12983a10322 0x14cc34f88290a5e) (w 0x5d402b845481cf 0x30e43c9843301ce 0x1a74429871507f2 0xc0406d87850a66)))) (q (q (q (w 0x77c079839a81b7 0x36e06d82cb0792 0x1e34073c0970e65 0x48637a80f38efe) (w 0x7fe06d8b490f0d 0x1a7442988350e65 0x81e29587930472 0x47c08e82550c55)) (q (w 0x84e0ff878506f2 0x235c1098207177d 0x36c3c3852f03b6 0x1e141bc80f51796) (w 0x1bd206dc71503fe 0x1dfc06d80e781ce 0x1e439940db8f1a 0x643c341ff8f26))) (q (q (w 0x7606d8791003a 0x114a103c9830e29 0x15e40bf821380ae 0x296c50187930a46) (w 0x743c28007040e 0x99c39980db0f22 0x91e02487868457 0x8ae06d87910456)) (q (w 0x92606d81ed0f21 0x8ac20286bf0f25 0x92437a801d0f0a 0x235c13c81de803b) (w 0x74219842d0e66 0x1e4402487870456 0x12ac113401d81b6 0x1e1c00e84470892))))) (q (q (q (q (w 0x8ac06d87910092 0x257c13b89b883bf 0x23bc3608829088e 0x742bc879304fe) (w 0x8ac20280490f0e 0x36c3c880070f16 0x740ef8788803b 0x3b459a82ea803b)) (q (w 0x1da06dc17510ea 0x260c1eb88d70652 0x49436981bd0136 0x5940a5836f0396) (w 0x183c3bf878d02d2 0x152c36088370d92 0x1e4402487870e2a 0x2cbc36188d10a66))) (q (q (w 0x1cca03bc01d0f06 0x9f2020c0770082 0x1040bb807794b6 0x1e4402487870e2a) (w 0x2344364860f0a66 0x8e2020cb2f0d86 0x49640e86c311a2 0x52e00e8ad10f05)) (q (w 0x52c0b4c0490f21 0x20b452688d68297 0x10c429581b108a6 0x10c41ec41df8902) (w 0x4860908790844f 0x15e4079c0f30f21 0xefc394422b83be 0x13f4266877f00ae)))) (q (q (q (w 0x115452d834b09f6 0x8ac37a8175044e 0x14cc352868d0e2a 0x10c40ef85790f22) (w 0x52c3c380410f26 0x148c2bc8bb683bf 0x1e140288791044f 0x1e4c0a5878703be)) (q (w 0x10600e87830082 0x1e420a5c0070241 0x1e0c1f48007156e 0x1c09241df803a) (w 0x87c3c841258f16 0x8ae00e8783000e 0x266402b836315f5 0xaf429684a108c6))) (q (q (w 0x9240ef87868493 0x106020878b0456 0x1d3c38a888b05f1 0x52c0418041080a) (w 0x1a1a041c0070f22 0x1c243c5414b9546 0x1c42115c08303bf 0x10142be820714b6)) (q (w 0x157c041878b0082 0x8ac3c88527176e 0x12ac0248138840f 0x1de5b480768457) (w 0x15fc38a88a50241 0x1d3c15b877b0aea 0x14ac28b837f0456 0x101404182070f26)))))) (q (q (q (q (q (w 0x4cc37a40838082 0xb7407f806b0112 0x16fc03b8083076a 0xa9429986a90c1e) (w 0x1e441bf8041080a 0x1bd203bc2070456 0xed407f811f16e2 0x1e4403b828d057e)) (q (w 0x1d3c3c683810456 0x81c02084050efe 0x1e3408e80e680ef 0x69412940838efe) (w 0x16fc297812f01aa 0x3fc37a85350d52 0x33c42880830c56 0x14ac020840500ee))) (q (q (w 0x2dd2073c2070f26 0x3ac0d2816f0486 0x2144041862b01fe 0x104202852b019e) (w 0x1dc103879301ce 0x8ac3c840778e2a 0x87c03bc20700ee 0x1e1a041c01d0f06)) (q (w 0x20c3c88049044e 0x1b4c11f80a08107 0x1e4a050c0071306 0x1dc3c280831846) (w 0x96c39940418082 0x36446340778f26 0x20e1c5838d0616 0xa61c8830b0051)))) (q (q (q (w 0xcca067c4ab0641 0x14d4354860f0816 0x1e34196869b0e66 0x1a7c41b88790efe) (w 0x10fc00e87830a6a 0x1a9c440804107be 0x1041ef84450a6a 0x39e29a86a71102)) (q (w 0x5a2075c96d02dd 0x303c37a40e781ce 0x1b0c322871501b6 0x152c003878b0b3e) (w 0x1443c884ab0272 0x743c180e70f0e 0x21e441b80b281b7 0x1b0441f40b386da))) (q (q (w 0x1041ef84670166 0x1064003878b0a96 0x12ac09c80db083e 0x743c180510f22) (w 0x9240ef40db81ce 0x39c3c380db0f0a 0xe0403d828c8243 0x2a5c62281bb05c6)) (q (w 0x1b4c38a83f300da 0x158c364860f0396 0x2edc223844d089e 0x4843c884ab0a4e) (w 0x1043a7854b09ae 0x36c3c282490f16 0x9c203dc0e70f0e 0x1e1c03d8793044e))))) (q (q (q (q (w 0xfcc46b407b81ce 0x39c3c3804107f6 0x1ec5ff80f28243 0x1ee37a80db0f0a) (w 0x47431582a50ea9 0x4843bd835b0776 0x28c38a83fb07e6 0x1e1c06d878500f6)) (q (w 0x1063a7804101ce 0x1e4429981e10d3d 0x240c16e853d0522 0xc7c08e862b0112) (w 0xeec21788db1632 0xfcc46b877b06b6 0x743a783df07f6 0x1ee0ba80410f12))) (q (q (w 0x10ac492876d10e9 0x18ac481809d11ae 0x5d403d88d9023a 0x30d434e407b9672) (w 0xb5419087910a66 0x1e2c0208789055a 0x149c4da82388113 0x2241da83b9080a)) (q (w 0x8c4556878b0f26 0x11c40a0862b0702 0x1ee0ba8b3900f6 0x5d403d80ed00fd) (w 0x19b42ea8a6080f7 0x2204399807f87d2 0x1e3429c869f0d4e 0x1e4402087890efe)))) (q (q (q (w 0x743c1807b0f0e 0x12603d87870092 0x14bc10d815f00d1 0x1dec04f831f0966) (w 0x1d3c1fd83f300da 0x10c40248041003a 0x1a646a87908093 0x114c4c1857914b6)) (q (w 0x1e42024c4310092 0x15e426484fd0d16 0x15c52d899902fe 0x10c4024834b06ce) (w 0x12629580410f12 0x2bbc47e407b848e 0x132452e8ae100fe 0x22041f3869f106e))) (q (q (w 0x1ec3c885390d4e 0x1e342af80490f0e 0x1e0c02087890efe 0x7fc024c3a3003a) (w 0x1ee0b4878d0efe 0x1e2403fc3df10f5 0x184409240898082 0xe8c0208789080a)) (q (w 0x1e2c0a5822c813b 0x296c034877f000e 0x9041f6809d1306 0x1e1c00e878310f6) (w 0x1043c484c900f6 0x282034c0490f26 0x1c3c58b2f080a 0x214c46885350f22))))))) (q (q (q (q (q (q (w 0x1e1c03486af0d6a 0x1a6024879300f6 0x1e2c46880070471 0xf7c04482230d6a) (w 0x1e4c020878900d2 0x75410940498092 0xfc10d857902be 0xdb4202807700d3)) (q (w 0x1e1402080510f22 0x4a400e87830092 0x1b0411b80bc80ef 0x135c477882716aa) (w 0xfa03dc4c91862 0x1dc03d879305e6 0x1e243bf878d0252 0x1e44003878b0082))) (q (q (w 0x1e1400e878300a2 0x308c03d40778092 0x1bd40ba821b0f26 0x1e44003878b00ee) (w 0x1e243bf878d00a2 0x1e0c02487850082 0xb243c34041803a 0x1e0c02487850082)) (q (w 0x299a00ec715003a 0x2912020c6a3000e 0x10c44c140498eb6 0x2854194870100da) (w 0x8dc36585f5115a 0x1ca427c84f7047e 0x25f203bc707000a 0x165434f407b87d2)))) (q (q (q (w 0x2265c185350a02 0x158a04ec2bd17c5 0x7d400e40a19146 0x39e0ce801c81b7) (w 0x3ce070804502c1 0x2ba090cadf146d 0x47c3bb40af81c2 0x1acc00e40e1823a)) (q (w 0x1f603e801c824b 0x72077c0ef08e9 0x8c40fd413983e2 0x40c08685808283) (w 0x1f8a081c9db14fe 0x14436d414b800e 0x2a0afc6dd0dd2 0x520b4c435086e))) (q (q (w 0x15e40ea4015803e 0x5fe29581b0803f 0x3f209bcc5b026d 0x10dc04f40fd87f6) (w 0x67600982f8813f 0x3220d8c4b909c9 0x137c0e940c982ee 0x7561f1831683a7)) (q (w 0x13a01fc52f007d 0x9ac00e404f88be 0x720f8c54703bf 0x12c400e41f5895a) (w 0x81e251801c83ff 0x72109c4af0039 0x23400e421b8952 0x246048801c811b))))) (q (q (q (q (w 0x72049c0930039 0x20400e4087810e 0x66e0cd801c8103 0x720e2c1c50039) (w 0x22c00e419f833e 0x79e0f3801c8117 0x72102c2050039 0x7bc00e421f8622)) (q (w 0x7be0e78932803b 0x12ca0d4c1cf0351 0x24c17041cf839e 0x297418582828447) (w 0x192c333813d16ce 0x28bc06b80d90c7e 0x4445ad836d08d2 0x202c0038802827b))) (q (q (w 0x8e620b8bc28457 0x1f6a123c34d182d 0x7ea124c7e9111a 0x13b419f83631602) (w 0x14b41c284a108c6 0x2c345ec4253857a 0xa3c0c2866884b3 0x23e40ed8bd884b7)) (q (w 0x10dc1da426781f6 0x6e43b2877b17b2 0x22c04081fa8373 0x87c0fa88ba8117) (w 0x6dc418803284d3 0x50c046817c8067 0x53c16e426b828a 0x2c345ec829b0732)))) (q (q (q (w 0x1c4a136c17b06f2 0x11455982bd08ca 0xb1c45c82e701d2 0x1d9412a826d057e) (w 0x962136c3790a56 0x9660bd829b059e 0x16615f80591689 0x14ac136825904b6)) (q (w 0x7fc10f854484b3 0x8c6118825284b7 0x2632136c2a9049d 0x1c82138c075080a) (w 0x66c0f9427381da 0x151213bc0f104eb 0x5c3fb427983fe 0xa26043814884ff))) (q (q (w 0x73606d81cd0271 0x9fe2a2852304fd 0x7ca0efc1ff03be 0x13242ef819104e6) (w 0x12ac3f681df0476 0x8a413f80070fde 0x14d4176869c83bf 0x175a13fc1df0fea)) (q (w 0xcc41d4428b8362 0x3cc0fd42978756 0x79e03e808703ce 0x8140b08243126d) (w 0x9cc0ef87f501ce 0x77c3fa8a130fda 0x7cc509820482c3 0xa441ef8b60853f)))))) (q (q (q (q (q (w 0xa7c0c88a250f9a 0x1443e882730e42 0x1324298869f1052 0x5860ef87f502c2) (w 0x7ea0efc4330015 0x1f603e8273810e 0xbd214fc1610fbd 0x1404b42a3931e)) (q (w 0x36414c85728553 0xa66154873e81b3 0xaa439d42b78fe2 0x15610280548577) (w 0xb1e1b2835f0015 0x1b6a03bc24100ed 0xaa43a142c98eda 0xaa439e42cb9006))) (q (q (w 0xb3e1a68b0a859b 0x1bf216ac2a51865 0x66c0fd42d78072 0x81408f811d039a) (w 0x66e14c8700823b 0x1453f841b0205 0x40e298869f10f2 0x220443c80050059)) (q (w 0x20dc1f48a650d4e 0x2e22016c5310d3e 0x1a7433b845f08e6 0x24544ad42998a62) (w 0x19b401781950ba2 0x20dc1f4802d14c2 0x5f2016c5310d3e 0x1f640dc82bf09de)))) (q (q (q (w 0x8140f4811d039a 0x66c07382130126 0x2d6208ec02d0fe2 0x4743f684c90532) (w 0x20a401687f10fde 0x1ea016c5310d3e 0xacc264807b81aa 0x1f7c10280550fc2)) (q (w 0x476298869f00a2 0x1440bec7e50599 0xb4028811d0dfe 0x7a43b686cc805b) (w 0xfcc54b411d840a 0x2444c1817705c6 0x1b2a048c01306ce 0x66e10980910eda))) (q (q (w 0x1c0c3b584c900ed 0x47438286ed0336 0x1a7c35288370d1a 0x1de01684310a62) (w 0x4761f2855b0459 0x90414a810f09f9 0xa4428e80ea821f 0x3ae263847f08f2)) (q (w 0x1b3c11f811d021e 0x1a7c41b88790552 0x1429c86a50d1a 0x8fc372410f922a) (w 0x244165810f1436 0x84c29c86a50d1a 0xaa4387410f81ce 0x2a12087c10f0e4e))))) (q (q (q (q (w 0xb2c3a084c90532 0xe24081411d8552 0x1fec55889dd047e 0x12e45328a1b1006) (w 0x19dc34f88371052 0x14e4352868d0d3a 0x14ac03b810f023a 0x53203bc02d0862)) (q (w 0x814137810382ea 0x5f437f410f8126 0xb403b810f00a2 0x1de1028304805b) (w 0x1bf208ec15d041d 0x1f5c07380770576 0x5cc0f44077805a 0xdc37e414d840a))) (q (q (w 0x13243df86db029a 0x1f4c29986a50d1a 0x1f443d587d700ee 0xde016871d005a) (w 0x8140f481790591 0xb2203bc037005a 0x1e3a0a6c2130122 0x1cec5288991048a)) (q (w 0x257c0cb846d005e 0x5343e9845f0992 0x180421887ab0fae 0x19dc34f88290d52) (w 0x1bf438e85330d3a 0xb43ea803700ee 0x1f44261873a806f 0x1aa434e8601105e)))) (q (q (q (w 0xb403bc7cf0a62 0x814081414d806e 0x30ac0b741798126 0x7411784f9098e) (w 0x293c4a881ad0906 0x4cc06a800d00d6 0x16fc300883d18aa 0x39c352868d0d52)) (q (w 0x20bc33b86e70222 0x1eac10985390d3a 0x26ca099c1790dfa 0x315400683750006) (w 0x13c417810b098a 0x1aa42df869d0cee 0x1f4c5aa873b0a72 0x14e434e86770266))) (q (q (w 0x1eac0a681790dfa 0xb43ea80370f9e 0x732001c02d0e3a 0x2a016c13900ce) (w 0x4c2a8894b014e 0x13e02887de806f 0x51a033c29f0e01 0xa940a0407d80fa)) (q (w 0x71415e821b0446 0x67c1d240a790fe 0x27c462800a8217 0xaf410d8093161a) (w 0xe04031828c8267 0xaf404e89f10376 0x222031c21b1332 0x11e423d84c70522)))))))) (q (q (q (q (q (q (w 0x7ea044c46301ce 0x21fc1d28141838a 0x2261038088828f 0x17ac2c582370529) (w 0xbc12081950b9e 0x1dac530866d0992 0xfa441b8a650e06 0x184c17780d8829b)) (q (w 0x256c2fa8029115a 0x297448a869b069a 0x1aa42df8005029a 0x1a34353888110f2) (w 0x1a7c41b8a650d4a 0x4cc06cc3e90a6a 0x5361f480030112 0x1c020bec52915b9))) (q (q (w 0x5343f8813302ae 0x1f820a6c0050006 0x1ec17f415780a2 0x36410283e90992) (w 0xc1f4808902ae 0x13e0a6804f029a 0xc031c01300c5 0x57437f407b809e)) (q (w 0x43c08e408980aa 0x14403d87e50f5e 0x4cc001404f809e 0x1dc001c04f05ae) (w 0x43c16b4077809e 0xe027800300ee 0x3fc1da82ad0065 0xe50980028067)))) (q (q (q (w 0xf9c16783e113b1 0x1de07282ea809f 0x1ee0d2808505a9 0x118c06884e903dd) (w 0xa741c2887f0942 0x1ee415a40858a56 0xa2c38d40d19746 0x188406883af0842)) (q (w 0x6dc0da85f511c6 0x28142818509035e 0x1aa430081190d5a 0x1a94346869d105e) (w 0x1634010853a81a3 0x20416e4021800a 0xeb40a788b903f6 0xde41478399030a))) (q (q (w 0x5fc005829b0026 0xc297817b0afe 0x29a4001801901b3 0x802087ca130006) (w 0x3ec1b488b9029e 0xa6c5e581850732 0xc1bc852b051e 0x10dc21a800b0862)) (q (w 0x36208ec013021e 0x3544ed80ff1542 0x220421f83df0742 0x47420285390d4e) (w 0x10d4005829b0862 0x284c001810f086e 0x364133825881b3 0xc0878431086e))))) (q (q (q (q (w 0x43e103847881b3 0x47637486890f7d 0x2eda050c4d70141 0xfa43ea41338a4e) (w 0x13e440804e829b 0xf6a0a7c3e90fb9 0x21c070415789be 0x63e0cb818e82bb)) (q (w 0x82a0cdc2390e91 0x4c2cb419f8026 0x31600980c4836b 0x3ba02ec01300b9) (w 0x4c45c40ef8026 0x45c08989588027 0x6ee0e586e88373 0x7220e2c1f50a7d))) (q (q (w 0x7be3a181c9882e 0x152c157841f0091 0x108c59d8bec8093 0x118c087420186da) (w 0x82e38c87da821f 0x1bfa0f8c1ff03e1 0x2d43a04223807a 0xb1c42c806c845b)) (q (w 0x1bba064c1770192 0x1c1c002807980f2 0x1cf406c874a8473 0x1f7c06c87f684b3) (w 0x1f9406c880e84cf 0x966154825884df 0xa2e40080d90fc1 0x1f72146c26f04b1)))) (q (q (q (w 0xa6606c87f70032 0xa6e39680d90e3d 0x311214fc0030fb9 0x14b402f82530702) (w 0x4de09b8a5480bf 0x14d4354860105d1 0x92e001824a84a7 0xaa61f683e5066d)) (q (w 0xd1c10b83850555 0x32c0da83d31452 0xaf4296800f023e 0x6dc1388538801f) (w 0xb0c3a381fa8197 0x2dc20dac52d034e 0x20417042178222 0xa840748213057e))) (q (q (w 0x8cc07f84b484e3 0x14e4119c4d70d3a 0x49610f81248557 0xafc255805905c1) (w 0x16629382a101d2 0x1bfa074c23d1511 0x4d4376405580aa 0xad61388054847b)) (q (w 0x39c07a820503e5 0x17215ac2b506aa 0x84c15dca9900ae 0x10240e942bf8542) (w 0x144ef8b5d1182 0x2eea161c3791096 0x404403819d036a 0xde4056826d0586)))))) (q (q (q (q (q (w 0xb0e21d854b0abe 0x1416181990079 0x4d43924199856a 0x14cc20280750fde) (w 0x6d4443407593be 0xde40d381fb018a 0x1caa062c26d049e 0x31403a87f5026a)) (q (w 0x5d41fc89b680eb 0xdac153800b0e3e 0xad42af80750fbe 0x1d2203ac19901ea) (w 0x1d42062c58901ba 0x15ec395817507f2 0xdac005855f1426 0x31413f80f5054e))) (q (q (w 0x1c2a03ac2b500ea 0x1d615a80751426 0x1c02068c00501a1 0x1c3406c86ff1246) (w 0xafc05a870b00ea 0x69e06886ee8333 0x36437f85330e0e 0x66438581b58e1a)) (q (w 0x273a03ac075016a 0x119c38482710426 0x1d20ccc28d01ce 0x66403a426d856e) (w 0x1a542fa859c8333 0x3044006824506ea 0x4bc48a8a8718aa 0x1aa42df8601000a)))) (q (q (q (w 0x1a7441786a71102 0x6641c381110a6a 0x1c92006c26d00ea 0x131c0b7810f01f6) (w 0x10943128c3b0486 0x7dc32c828706ee 0x289c51985f509ba 0x20742b180970e12)) (q (w 0xe1c233854b14e6 0xa3441b80e7000a 0x1aa4300869f0876 0x43e298869d10a6) (w 0x4be29a83871255 0x4403a800d021e 0xb42006c0111426 0xef2008c70d0afa))) (q (q (w 0x16400640758212 0x87c17d812480b3 0x666006810f81ce 0x18a428d80e31765) (w 0x3415084ab00ba 0xfe41ca405980b2 0xa8425582ba83ef 0xd5c5d94245801a)) (q (w 0x12ac02e86290a36 0x2d600680b50542 0xe6406a83df0681 0xd2c314851b1766) (w 0x3415084ab00ba 0x1d5c156818c84db 0xe644ce80fb03f6 0x18a428d8bb304aa))))) (w 0x12ac02e8245030a 0x16405a800d0542 0x444136405d8332 0x2cc059016a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114497145),(2,67),(3,2040039),(4,1013431975707672733),(5,14631420108),(6,16644874453),(7,9371986444118106775687),(8,9372067521006631108632),(9,118210855846020),(10,119860929085644),(11,123153825923159),(12,15101255893),(13,7896161296495799861273),(14,8560081975006121230376),(15,140204444491995),(16,14943123754331322499076),(17,981902929958592655),(20,6896712543703496560643748416135188),(21,160531382312981),(22,70126183936239890450153512),(24,139649050722388),(25,15238010522205778419735),(26,572012684523569183),(27,9408969993260071264399),(28,116556353404953),(29,64682217367371218611257410),(30,117658012811350),(31,9408960999258512883860),(32,981897982155620454),(34,1466515),(35,3468379716069084962823),(36,572013784303591503),(37,47831507476497),(38,227054990180374),(39,8701846998428679695807542055919641),(40,8120885333),(41,9408852904616219803768),(42,1031441968183705624),(43,15101280465),(44,15369674849),(45,119997325055495492648247300),(46,15369674855),(47,1144041314314887383),(48,117654656720921),(49,1148544913673740328),(50,8560302679977849061511),(51,123159664394264),(52,631424684080543680448720732280),(54,123709890871453),(57,1116958681037324313),(58,56627600547865),(59,125906430697606),(60,45943867163344466403147800),(61,1031410636263923845),(62,6789122479188201324584),(63,208922041376869),(64,9195020328),(65,56494340003892728147200714242853027865),(66,9408879935014305374249),(67,84121834528808),(68,69218898924394902740025384),(69,9799016488),(70,84122371432488),(72,70125999572398986744700968),(73,10268778536),(74,135802035404948),(75,544993833457541145),(78,1148544913673740498),(79,140203236450511),(80,572024230133948496),(81,1031448024155627655),(82,7896161283299176947737),(83,1040457422433624104),(84,62871743399174749788635270),(85,1013422629388877957),(86,120960709206169),(87,12349284499),(89,1032478868691268590847188967502),(93,423355409080950803),(94,126034427859479014731694126),(95,314468810313190573576125325378),(96,136353804877980),(97,12550701204),(98,136347965464663),(99,1148541614467227795),(100,9445881507353959047313),(101,968343746994036777),(102,9445746396616157536401),(103,136904567349401),(104,13909412543410005680159),(105,118207836004499),(108,17114521721),(109,8560118009300698333224),(110,69827109331031),(111,162734633459748),(112,9150553418602596302968),(113,117662039580758),(114,10537312390),(115,15369281576),(116,184668477121019921),(117,102767254987908163018915925),(118,10537345173),(119,1013427026496037017),(120,10268876933),(121,101166076862611),(122,14295441557),(123,14295531667),(124,7707583076476418186702894232297478),(125,14295474325),(126,1013431975707648145),(128,69827176489001),(129,1013411081765462152),(130,9150598491985956544632),(131,116556286443604),(133,127008962027560),(135,16711983144),(138,572010484829167641),(141,9408956494009484279928),(142,15348808041206825975905),(144,1400676115538296873),(145,121508518396059),(146,136905708314664),(147,14362534021),(150,127008962699303),(151,117106109243417),(152,93702081674243330885754902),(153,140754200338647),(154,123709488275613),(155,5071159541033579993124540886704262),(156,8560118003803140194344),(157,572004984183578641),(158,262474421747415905180770967577),(159,8301863581822666064008),(160,1040423332942479400),(163,8523427204576987725864),(165,136903559790678),(166,1035944469373657181),(167,1144030862041161821),(169,202317522313257),(170,153933708468232),(171,4685972952561222328386),(172,77380403053824951515848824),(173,77380661402825823706374290),(174,74961333605192469249458216),(175,1117010369560313872),(176,123155570753623),(177,572013784303648838),(180,140202699579596),(181,12349489300),(182,3984933620767869100057),(183,11946721428),(188,123705595469864),(189,140202162692303),(190,77380661366798129219485894),(191,1153061707776221399),(192,9150125545847375175705),(193,69825498636373),(195,1121523864859607193),(196,176477454934023),(197,135802035404821),(199,108202919616643719165034574),(202,160531382312964),(203,196819494387759),(205,9150157083689821634585),(206,1040453574142926980),(207,12483674284),(208,125906028175508),(209,463918593596530719),(210,15369281669),(211,113946866876389040423510040),(212,1026915284114505769),(213,8560329696077518348423),(216,567514582789767214),(217,32040334631909112125005845),(218,684616420713373720),(220,1787965338030366724),(221,175938504622200),(224,940871306079361403329406582830),(225,549494685581328461),(226,1153058410315161640),(227,11878580246),(228,572012684523151391),(229,2621457),(230,70126183868674899044253736),(231,1117020816129425449),(232,9150125549145909755945),(233,572018182886998082),(234,59380138205271),(235,423386195809214484),(237,120410818715796),(238,56826647007790112698964401252586405894),(239,1148541615004664012),(240,229254953140292),(241,123709353992345),(242,56630687637529),(243,1049439878515859496),(244,118209849327769),(245,136353737252984),(246,140754200207513),(247,8486074287140941602857),(248,140754199715880),(249,12349374612),(250,136904835899432),(251,123709354033309),(252,93695662189272040334491654),(253,9798992004),(255,16712015912),(256,4685936913318305587225),(257,6936836650514047664979981656702980),(258,12416393256),(259,128108608659496),(260,14295408773),(261,1117009263874285655),(263,963886878691368984),(264,1144030862041358423),(265,15638241320),(266,463924093772226582),(267,544993834867114009),(268,3911169136079868846086),(269,15638257704),(270,5192928283521803732420907654348956),(271,16711622696),(272,8302034753246813429790),(273,117655797940248),(274,1035944471051493460),(275,140204444524769),(276,16711622809),(277,8053940326),(278,117108256833566),(280,1144041314314805401),(281,207272371282023),(282,123709353599123),(284,684616970469646360),(286,1013428127953780760),(288,208914457780309),(290,15369773269),(291,1585320401323024415),(292,1144050659156983928),(293,117661972283513),(294,959367887646392473),(295,118211795779737),(296,15235219620),(297,1143983582705541170),(299,120960709206173),(300,567520080616407065),(301,16712122408),(304,108314244579462),(306,140754200223897),(307,1008875593884500054),(308,136904567349288),(309,67706635002884023475404840),(311,69277353599062),(313,689131016531525672),(314,101165002956840),(315,101165338501160),(316,136905707946024),(317,8302034749398522790045),(320,1008923978503233632),(321,262474421489161483201370275844),(322,436895895179698196),(324,6789122479188067000360),(325,1026889992394014806),(327,14430150789),(330,202317387915312),(331,1540278906820091926),(332,968343197238165588),(333,85770363674710),(335,116556689252436),(337,3911115110478942584881),(340,7748194937404993002069549782679582),(341,118206023802983),(345,15385413301175841464405),(347,123153423269913),(354,66526963752991),(361,968375085693083795),(381,16577396900),(382,1144051209583911096),(385,16577396884),(390,127558718603397),(393,1044949473028087879),(394,101167016386644),(398,1026874047126118425),(400,136904768675993),(403,1941645),(409,11806393638217872670786),(412,153934379556871),(418,117110337847449),(423,1148554810687758489),(425,14295695507),(427,117108190126104),(433,9076843046387410665607),(437,123709756711065),(440,136901144289428),(441,1540281106178498585),(449,116010826104980),(450,130857387729111),(470,121510330744989),(478,6912548886),(482,122060220457095),(492,1013431976714248337),(499,193520556744781),(532,2555846082063747991168796903096350),(564,3579051201349634146324),(582,1116958680835891208),(584,3449113),(607,572023679639347225),(617,15906472108),(625,1711538289481842710),(645,21475172369),(672,1148554809748234424),(683,70126220901775185808523398),(691,9445746396612265189471),(704,19948751844240868136501252),(706,1769950938648330244),(707,69826371166256),(708,8523538463),(709,26106216494),(710,1823994134176776196),(711,26389956968468),(716,391859901523345433),(724,7859141725703172726920),(725,88520954478622),(729,841883854657747412419073966085),(734,3514649),(735,3547417),(736,136905774579814),(742,3547423),(749,15089819494548301324294),(751,3984960646211441074212),(753,26391030841352),(756,3547433),(760,3022896),(762,27448393774),(768,3547447),(769,3579091739247999860761),(775,3547457),(783,725163659156398110),(787,14610298737421724516418),(793,222122824515625),(807,56630687506439),(808,1044962121035686024),(809,3911128625126249611310),(827,3383655),(831,436896998315253785),(832,197370860912662),(838,3481969),(842,227056332455986),(854,170430141186079),(863,69825297309721),(872,20804984882),(893,193520556802065),(900,8523817063),(908,1116958684795822165),(923,69825901404230),(943,1013406683718885509),(948,693271811877107680972560809990),(949,229254953082957),(950,991249),(953,1008928926104912016),(954,549494686453735501),(978,436896998315393055),(986,136347495112727),(987,122060220342407),(990,26391030841380),(991,202317388062737),(992,24696938537),(996,1116976830026424440),(1017,210015244501039),(1032,208914457788467),(1035,2892073),(1038,25636626526),(1039,1540282755446382614),(1044,3416421),(1047,3383639),(1048,3383607),(1049,20892398829588),(1051,3416445),(1055,210015244730471),(1059,1720545490481430550),(1060,188574767759382),(1063,1116968032187777040),(1064,1148539965200285846),(1065,3383679),(1071,549498534341771312),(1081,68916594074382001775902852),(1084,3416405),(1085,208915732930652),(1088,3514721),(1095,1715931938080210966),(1098,3221536790),(1107,47831977345055),(1108,1143996227424780312),(1110,3911115110478942584878),(1111,140754200223928),(1114,176473696837640),(1120,69827109421148),(1122,127557107761288),(1130,991280),(1134,69827176546352),(1136,210015244525659),(1137,27112849454),(1141,9224371956933029240979),(1144,6308091860250353609142682482032660),(1146,20804460563),(1148,117111746961556),(1149,127557309071369),(1151,1121512867863625752),(1152,1333088032240377873),(1154,574473397570256378650855964757),(1167,3449129),(1169,684613670324068376),(1172,69825498636313),(1173,207263780995097),(1178,3514711),(1181,22541666271249),(1182,208915732987996),(1187,2621481),(1193,3407920),(1194,1771072099553237975048),(1196,1787965337157812228),(1199,195719982784580),(1210,26575978542),(1211,69827109404769),(1212,1711538289951604774),(1213,4501491993328126410772),(1216,574473699875723473220919165060),(1217,1013431976714281105),(1219,3984933620768339263536),(1224,170426852696089),(1226,176474166648857),(1228,127008694296791),(1233,391859901523238932),(1235,3394583760612538630164),(1239,15301713950),(1245,136905708314808),(1252,4058770141607283261478),(1263,8523817054),(1264,1035945576267300947),(1268,9371914347487110922366),(1275,1612345298226036774),(1279,25636626542),(1281,69824827228191),(1282,170430141087775),(1286,8560329651542263783449),(1289,991273),(1290,15053020599039849799746),(1292,1261054626988498963),(1299,20803952659),(1302,1585336894333083733),(1303,130870131074887135841820697),(1308,1612345298226036777),(1311,1396174161352769540),(1312,140202162667727),(1319,170430141087763),(1320,170427658002457),(1321,208915397189701),(1323,227057674731542),(1326,193520556744784),(1328,1878056576460955684),(1330,25502244956),(1332,127008492937429),(1337,25636626539),(1343,66522131365896),(1351,1603336998922854436),(1352,123709353599109),(1357,227055661408287),(1359,10920927381589449711621),(1362,141303956300000),(1363,1026937276494618756),(1366,1148541614467260563),(1371,66526963810396),(1382,176480139853846),(1383,8301863581822666064020),(1388,9076798001593969737874),(1392,193520556818517),(1400,56628070391830),(1403,1044953325009772679),(1404,8560316187477793636484),(1407,1044957722989609096),(1414,140202431144134),(1417,1026890540740436053),(1430,53332488675359),(1431,210015244574814),(1432,1720444883556900895),(1434,828750302635262087),(1440,8523669545),(1452,1603340847884836900),(1453,53332421566486),(1454,8523817070),(1464,544993833457491990),(1467,38387305910397901178683438),(1476,66527232278596),(1479,572013784035155993),(1485,227055460081689),(1486,436899747228958751),(1491,1148545463832297679),(1496,9372067521007168782520),(1501,1144037465621504206),(1502,9445746393866841620625),(1503,1108003719927685270),(1522,8191322730618124664967),(1533,69825901404208),(1535,136904567349432),(1536,140754200338616),(1537,1333122117772058632),(1538,32040039520039329344274478),(1539,20805214246),(1551,33550864654078496276004868),(1552,69827109306406),(1560,24093122663),(1563,69825901404201),(1565,208914457813083),(1568,14647034586384019038212),(1569,2150158272886700134584116373004294),(1572,9076870067984168173734),(1577,1589821251701121029),(1578,153933305790469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752872 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17402c82450fdd 0x24f2006c00d000e 0x21c0e6405981d6 0x1e4386405d83f6) (w 0x1e638587070006 0x2d6002800d040a 0xb8c46280b10ee5 0x36c09c802d078a)) (q (w 0x84c04981e900ba 0x2d407380f3014e 0x3403c843b00aa 0x47c1dc402d800a) (w 0x2d72009c1fb0026 0x1e61f4893d03a6 0x102053ca130059 0x27c04282bd161a))) (q (q (w 0x2d044034041900e 0x121a042c55f0462 0x141c0138489183e 0x19dc48f825d01be) (w 0x182408b81131062 0x9f457885e30c0a 0x1d24058c1b70476 0x1404288130082)) (q (w 0x29c3f4870b005a 0xc06e8210805b 0x502042c02d001a 0x21410540a78216) (w 0x85a016c02d001a 0x21600280510fae 0xc3ee84bf0e75 0x203c12c40b5801a)))) (q (q (q (w 0xa42ed8a1481bb 0xfa455b84450826 0x29cc5168b71021a 0x1a7c43c86a90b7e) (w 0x1a9c440869d10a6 0xc06e80298a6a 0x14042800d016a 0x2412042c00d005a)) (q (w 0x18ca05ac1f304a2 0x183c2df83390042 0x1f6a010c66718a6 0x66c06fc00d07d2) (w 0x6b4427801c81d7 0x163c419822f047e 0x84c07387490212 0x56c1ff81668217))) (q (q (w 0x51c14e832702fe 0x1474022847b08f2 0x30c109800d02de 0x2cb43f4852b01ce) (w 0x15fc409843b0e92 0x10ec06f810b01aa 0x1cac042802d01d6 0x4b44034045810a)) (q (w 0x1fa408480b1112a 0x13a061cb2d0476 0x14061404f8b7a 0x1f6c1f4802d008a) (w 0x2143a4800d010a 0x1162fc8c06805b 0x3002042c54b0169 0x2d621d855f0afa))))) (q (q (q (q (w 0x1f74061c5231375 0x3447f80b501bf 0x2c437740b5805a 0x2ffc382821f01d7) (w 0x42e00383a3019e 0xdb45ce82290ddd 0x14bc1f4810b0446 0x300455289ba8217)) (q (w 0x2d421d80050216 0x2c439d40b5805a 0x14bc00681070217 0x4365ff821f0746) (w 0x2402089c0b10e95 0x2552096c6fb102e 0x2c07f829d11f6 0x7ec1c08a4110a2))) (q (q (w 0xefc57b80e500f6 0xd2c1a684050852 0x8452e8ae107ce 0x8ec1d187450d9e) (w 0x15f438783e9025a 0x10ec0db80b11682 0x87c09983a30956 0x251a03dc10d17fe)) (q (w 0x8ac3a1804f0c1a 0x2ffc10f810d00f6 0x37a027c52f000e 0x13c00687cf171e) (w 0xb410f8005016a 0x2161f4808480f7 0xdb40e2818b08d1 0x10ec3f5857d0222)))) (q (q (q (w 0x214061821f01ce 0x12ac073821f00f6 0x1401680b5009e 0x13c00680a480f7) (w 0x12e44478a64810b 0xfa40db8111027a 0x294058873c814b 0x2d4027807b010a)) (q (w 0x20a03dc005005a 0x845178a5d0c7e 0x180c2e0840d024a 0x534088811516b6) (w 0x8ac3ea87e313c2 0x34233804f00f6 0xb42978007000a 0x28c02e4021816a))) (q (q (w 0x39c10280f30426 0x13e06587f4805b 0x99a02ec523069d 0x13e06787f5009e) (w 0x16203dc1b9147d 0x214c25c80970552 0x1a745ae8879106e 0x3401c85350d3e)) (q (w 0x7ea01cc021000a 0x157c1244059826e 0x6cc2d989588107 0x192c3008a2712ea) (w 0x2e6c40f85b50c6a 0x6fc0de836d0222 0x6cc32989a6810b 0x44421080b5837a)))))) (q (q (q (q (q (w 0xe12042c08506da 0x1c245ae87ef09aa 0x15f413287f50187 0x32e010855f0e02) (w 0x1fba061c0210185 0xe8c01c8233040e 0x32c010853501ce 0x7d410f8bb08197)) (q (w 0x157c06587f50a4e 0x4043f740cb8042 0x30c06fc7f5000e 0x30e010854b0196) (w 0x32e010800d0502 0x7d42af857d0a8d 0x8406587f5043e 0x32c02880de8197))) (q (q (w 0x1f4406187df0a96 0x1c12061c021001a 0x32e061802d0556 0xb406582690e15) (w 0x30c2af805f0186 0x39c1d180388197 0x6ea01cc2130196 0x1b240ac860f02ee)) (q (w 0x157c41f857b0e56 0x9a401c88070a96 0x30c2af805f0186 0x702065ca130073) (w 0x20dc26e841d03a6 0x181c46e81af14ae 0x4244a388950c0a 0x1da06fc23b0a96)))) (q (q (q (w 0x3b41148175166a 0x8ac00280df0e0a 0x201c00681070e4a 0x32c2a580390202) (w 0x152c08087430186 0xf7c42f40778072 0x116422b81d30696 0x27fc40e8405083a)) (q (w 0x41406640e58a96 0x392066c175177a 0x1ba4285860510a6 0x37c3858175019a) (w 0x15ec2a581010456 0x1d2411d872b0abe 0x41c03b8007019b 0x1400681010196))) (q (q (w 0xe62a580c30072 0x1cec11781ad114d 0x81404980db0272 0x84c3e780e7041e) (w 0x6e006801b001a 0x6c02887e50111 0x20a00dc039000a 0x43c00d800d0072)) (q (w 0x41a03bca130037 0x22600680839682 0xc4a065c14b0fd1 0x57c42483af06ce) (w 0x1d2408c813b0846 0x4c2072c00d0e16 0xf7c05985f90b6e 0x39406f87488167))))) (q (q (q (q (w 0x8ac00288070942 0x152c08080cb06da 0xe400d80770112 0x4ec37140df8186) (w 0x8a40818743011e 0x2cc4c140e5800e 0x101420c841f0dc6 0x1c1408886bf1276)) (q (w 0x37c003872501ca 0x404065822b08ce 0x30c00d80890a96 0x289a00dc03900ee) (w 0xe608880d711e2 0x1de2978101020d 0xb2044c29f0fb5 0x34001870d00be))) (q (q (w 0x99c3fa405f80aa 0x1c2c031802c8167 0x2cc02a805f1026 0xc06e402d8042) (w 0x17e00d800d00ab 0x6cc2c6806f0255 0x20c42488a2711c6 0x181430481bd037e)) (q (w 0x1be11f827d112a 0x1404886e90f6a 0x10c4109880b0112 0x204c031800d100e) (w 0x2cc02f872b0036 0xb600d802d0042 0x17e3f480030fd5 0xb600d800d005a)))) (q (q (q (w 0x4e406d81ad038d 0x1d2410280930232 0x942c040918e16 0x166424688f10562) (w 0xe408880851322 0x119c03787491016 0x244088880b000a 0x22402880e70426)) (q (w 0x96016800d0036 0x83404580a70039 0x2c269855111d6 0x11e4082829d0236) (w 0x39c2318ba708f6 0x268a00ec2131026 0xdb40d980b5055e 0x9440340858222))) (q (q (w 0x1443fa80c1003a 0x224010802d0746 0x50a00ec00d0036 0x3b40ba810302ba) (w 0x72012c72b040a 0x584059401d821e 0x284c00e402d8e02 0x11f428e816e8123)) (q (w 0x6941528043064e 0x28c3e481fb01e2 0x6c0488813155a 0x10e010801b005a) (w 0x24638580030e19 0x6c048804300bd 0x8ec0e84043801a 0xb94191811a8147))))))) (q (q (q (q (q (q (w 0x23c1ec83630152 0x23e5d3852906ce 0x7ec0cf815102c9 0x90c16084e90342) (w 0x6b412f8499092a 0x142c30288951062 0x1d2408c808f02be 0xc34294800d0746)) (q (w 0x5d407684630942 0x118c2508ba700da 0x204c05188070182 0xe8c11d808900a2) (w 0x6c01680910086 0x10e00e800d0042 0xe8c006801b00aa 0x1b64ca894680ab))) (q (q (w 0x204c02081b700e5 0x6c00e804300aa 0x15645a89468083 0x10c00e8075100d) (w 0x3400d80410496 0x1c4417820280e7 0x18140c48039009a 0x444405894700aa)) (q (w 0x1cc240874906da 0x1fa43a4800508ce 0x10c00e80410496 0x36006801b0112) (w 0x843f783a3009d 0xe600e800d000e 0x3400380750fdd 0x8401c8701003a)))) (q (q (q (w 0x1c3201cc0210e7e 0x106006801b019e 0x9f41de80330c09 0x1c38280338476) (w 0x1041a7801d0862 0x10600680390a4e 0x1d2c00380751011 0x6c00e800d0082)) (q (w 0xe60068039044e 0x144c39680ed06e1 0x6c38682291376 0x840338227001a) (w 0x1cfa01cc039001a 0x1063f781b700da 0xe400680070042 0x1b43a54021803a))) (q (q (w 0x13e40481b70087 0xe400680070036 0x340108227003a 0x6e0018748801b) (w 0x48c0fe81a901ed 0x7600680ad01a6 0x982010c20504d5 0x3d40108039823e)) (q (w 0x2efa010c205049e 0xde41d680390606 0x81412780ad01ea 0x284c010c0210073) (w 0x1d144bb40558472 0x1d2202ac055097e 0x2b41ef87ff006a 0x63a01ac00d0e16))))) (q (q (q (q (w 0x1b242e68171066a 0x117c59781630d02 0x1ffc405880709ae 0x95c3954067801a) (w 0x29a410d86511776 0xc742af884f00ce 0x295c30281cb0dd2 0x343a48109082e)) (q (w 0x86201ac055006a 0x2cc461087f3022e 0x180420b81c9108e 0x14cc34e88530d52) (w 0x1f4c3eb873b00ab 0xd601a87db001a 0x1f843f280550e79 0xd601a87e9001a))) (q (q (w 0x1fb4380807f0159 0xadc006869f106e 0x1f443fa87df0a6a 0xec3ef4035806a) (w 0x1a7c41b80788077 0x14d434e885311c2 0x36a02ac035000a 0x3c10d822f0aae)) (q (w 0x157c11987ef11aa 0x1db436f808d040a 0x15450985350e02 0xadc0028028801f) (w 0x72a007c035001e 0x51437480ff159a 0x7a439580ed02e6 0x105c0e482050126)))) (q (q (q (w 0x1fd438587ff0e92 0x66a014c00f001a 0x3c01487f507d2 0x1f9401d400f806a) (w 0x3e00787af0fd2 0xd4c0fd820904e9 0x3ec18185448053 0x87c4574035843e)) (q (w 0x1f3c0ff80348077 0x1ebc29780cb017e 0xec00687e10fca 0xd401d871e806b) (w 0xd6007855f0afa 0x157c01a82fd0fbd 0x96a01ac00f043e 0x484131403b8a4e))) (q (q (w 0xedc1d980ff055a 0x30dc3824055836e 0x1fe2033c00d0e06 0x340038b4103de) (w 0xd2038c00f006a 0x1c43f787ed186e 0x3e006800f000e 0x3a01ac1830df9)) (q (w 0x147c0b540719252 0x1d6062800e80e7 0x1e610f81ff0a8d 0x1c03c81ed00cd) (w 0x15f403a800f1252 0x7c401a40798abe 0x1e403a800f00e2 0x1da01ac55f0afa)))))) (q (q (q (q (q (w 0x1e403a800f0306 0x3a01ac0350a96 0x1d02007c035002e 0x3bc3914017812e) (w 0x1c0c0078205006b 0xb4c1394071801a 0x3b40ba810317ca 0x3840a24075840a)) (q (w 0x1e6012800e80ef 0x1bf203fc0ed159d 0x133c46083ed047a 0x8fc2f8408d801e) (w 0x1c7c1ef8566811f 0x88c26488c113be 0x67439240918fc2 0x3c102807504ee))) (q (q (w 0x1aa4202860f128e 0x1d6384853313be 0x1e400c80cd0fb5 0x244002800f00ea) (w 0x342af857b001e 0x137c26e8c0480eb 0x23045ae808d13be 0x1c0c383870b0992)) (q (w 0x3400280750dfe 0x345a087f880eb 0x2365a0872480f3 0x1c01d81e902ea) (w 0x14bc111800f0452 0x34391409180ea 0x244033825a8147 0x14bc1118527000e)))) (q (q (q (w 0x3c4144406780ea 0x1d6169807d01c2 0x25c21289af1875 0x137441b85f50cb2) (w 0x2d7434f84b909be 0x3c21d89df0a66 0x1f6006800500ce 0x3c395817702b1)) (q (w 0x72c374855f0af6 0x27fc0ab887a8123 0x18143038853106e 0x1cac09a87db0122) (w 0x1403e87ff1016 0xec03ec00d001e 0x3408087f88123 0x178454f805a814f))) (q (q (w 0x8944ba80bd0bf2 0x8ac09a84df09ba 0x3c5a0808d0b0e 0x1404880a70476) (w 0x1f42a5852f000e 0xac53f405b80ce 0x2a3c2e78195004e 0x1a7c45688290b16)) (q (w 0x14cc1e084df09ba 0x1fa44ef8b5d1182 0x13243f287af00ce 0x9e006805b0fc2) (w 0x30c4050832b031d 0x1f8c26b845f0e6e 0x152c2648027000e 0x3402d87e50fc2))))) (q (q (q (q (w 0x30dc46a80ca804f 0x16c3f080270476 0x173c0ca4027801a 0x1c43e9402b8b16) (w 0x16e006802700a2 0xac283800103f1 0x20dc5298a8f08d6 0x137c5bb86011052)) (q (w 0x277c354869f0972 0x1324460853316ba 0x6384854b004e 0x1fe402d821b1419) (w 0x3438480270002 0x1e2000c0051426 0x3400087ff000e 0x14440fb872280b7))) (q (q (w 0x1ffc02d821f04f2 0x19e0068001001e 0x1c610f82050e15 0x11b4318802f0b09) (w 0x20a41ac88f512be 0x1b0411f87750c02 0x158c5fd80a10d92 0x13242a5800f0876)) (q (w 0xac422f84d70092 0x9a024c0270e6e 0x1e600087490b12 0x1cc0fb407d843e) (w 0x1c92039c00f01f6 0x1c039808d8092 0x19c002807d00f2 0x1c61b874280e7)))) (q (q (q (w 0x9c11d8a0300ce 0x8ec501874900e6 0x19e000802700e6 0x340138b130fa5) (w 0x21c05781fa80e7 0x3b40ba8103166a 0x3e0008071001e 0x1cc00780490e09)) (q (w 0x1e40338005000e 0x28c003808c801f 0x3e0028079001e 0x1f4c3fc82010e81) (w 0x1ce0068027000e 0x2ddc15184df0b0d 0x107c00080490456 0x70c01386bf0832))) (q (q (w 0x1cc02487d513c2 0x152c00380270746 0x19c03c800f000a 0x20740e18b76801f) (w 0x137c26e80bd0d82 0x152c61b85870456 0x8ec02d808306da 0x40138067001e)) (q (w 0x244394001800a 0x345534009801a 0xb1401a87ec801f 0x81414588010006) (w 0x1ffc3a08001001a 0x24c2d44027801a 0x9c3814035840a 0x1fec00b4027801a)))))))) (q (q (q (q (q (q (q (w 0x143ff8027001a 0x3643864017801a 0x81403880278dfe 0x8438640498002) (w 0x512010c0010fd6 0x3d41a282430da2 0x20401080d90dfe 0x9a010c0490052)) (q (w 0x2ec3b440278002 0x104454d81d70b6a 0x1fd43a480298222 0x10ec010405b8c9e) (w 0xa6c07682b28043 0x9c02480210112 0x14cc35486010d3e 0xa6a010c001002e))) (q (q (w 0x27a2033c00101de 0xa6c081807f010e 0x99c033800300be 0x402480270042) (w 0x3d414780768043 0x5cc159811c80cf 0x5c39584c901da 0x24c03a80670112)) (q (w 0x843f4870b0092 0x9405940678002 0x8438587e900ce 0x9bc12c80258002) (w 0xeb412b40678002 0x1fa40bd872b00e7 0x17e203ac0011026 0x105411b8991017a)))) (q (q (q (w 0xa140b6827d0366 0x6cc4ca40778992 0x143a4828500ee 0x19c03a80891016) (w 0x1e60008017004a 0x2dc00483f30045 0x5dc1b380fd1306 0x8bc374884f0ebe)) (q (w 0x202c002827d00de 0x1ed421880750112 0x204c03c80b3004a 0x2600080670fd2) (w 0x260c52883df1021 0x181c3748831106e 0x1d24004806f0c0a 0x2cc21887b50992))) (q (q (w 0x204c405800500f2 0x19c03a80890fd2 0x1cac0008017004a 0xbc015400980ce) (w 0x2e245ac81970e8a 0x20a422f82c50992 0x14cc34e86770d3e 0xe841488b888047)) (q (w 0x117c011802d07f2 0x5c028808901f6 0xc52011c0010012 0x1ab412186ed040a) (w 0x14cc354860100a2 0x24011870f0057 0x14cc028892a8047 0x1efa011c0090046))))) (q (q (q (q (w 0x5cc37484c9011e 0x1c2a017c023002e 0xbc395406f82f2 0x1bc395402f8046) (w 0x3d40a4802f005a 0x8c385809300e2 0x1c64016402f8002 0x2401780890046)) (q (w 0x5e4395402f8002 0x8c385802f00df 0x16c07d8052805f 0xbc0948813000a) (w 0x41c380090046 0xa0a02dc0230e56 0x24d462a8a1906e6 0x17e42ff876b0b7a))) (q (q (w 0x4440428a050b32 0x224405800500e3 0xbc00b800900b6 0x8c3a480010046) (w 0x5e00080dc8013 0x440782590091 0x401c829a8047 0xaf413b8af8805f)) (q (w 0xbc00680930436 0x1fac0048809004e 0x5e00b80010046 0xc4126824304a5) (w 0x438682050112 0x8c04b874a8047 0x14407801700a2 0x1940fd40178002)))) (q (q (q (w 0x76c47c8a910116 0x86c011c0fb046a 0x248a017c7050dda 0xbc0164039840a) (w 0x241028039005f 0x1b3a01cc0010006 0xb40b982c50eda 0xb60008179006a)) (q (w 0x240168923005d 0x1c3a016c0010006 0xac2d5402f858a 0x3d40498149005e) (w 0xc01c802d0dda 0xa010c0170042 0x840338017025e 0x860bd8072802f))) (q (q (w 0x400b87e91026 0xf9c3b5865c8057 0x20c441b84e2805b 0x105419986050c0e) (w 0x1324084816d0816 0x14016874907d2 0x2408387ff1016 0x34012802b002e)) (q (w 0x9403180b2804b 0x1fa400488071026 0x5c3958001002e 0xae457f817c804b) (w 0x76c2bf800b09ce 0x86c049872b11f2 0x10ec00488071026 0x400b870b01ea)))))) (q (q (q (q (q (w 0xac38c81068057 0xae01280170012 0x2a6c2da804702a9 0x1d24014c4110052) (w 0x940158387005f 0x41a01ac017000a 0x2401580350302 0x1caa015c017004a)) (q (w 0x24403821b0046 0x8e00b802b0fea 0x1c2c015806f0fe9 0xdcc0ee4035802e) (w 0x624417804d0ed6 0x4441b686050c0e 0x6ac15c80588073 0x3c01b811b05be))) (q (q (w 0x2dc05c80990136 0x213c1b381770ebe 0x9f4117823f0dd2 0x204c405821b0072) (w 0x1cac01587f5100e 0x1ffc0048023020e 0x5c3a48035004a 0x3e2004c001001a)) (q (w 0x13441b876b052e 0x181c0c4882f1736 0x4441b6827d0c0a 0xe1c0188186801f) (w 0x40c2be40178002 0xc8413281e70e5a 0x2410f852f0446 0x512011c0010e1a)))) (q (q (q (w 0x96000870d1152 0x1fdc3a5814f1739 0x41b68387027e 0x1c3410f80250e5a) (w 0x9600080230012 0x243ee81ff002d 0x260200bc0010e1a 0x5c1c381ff024e)) (q (w 0xe8c0048007004a 0x1c34049800d0046 0x148c13c40178002 0x2400b8023843e) (w 0x87c17d8278802f 0x8c00080310012 0xacc30340238012 0x96142807701aa))) (q (q (w 0x1d02015c03b0011 0x5c01187e10cfe 0x9439e4035801a 0x5c004821f000a) (w 0x96011802b006a 0x193c4d382151885 0x941b6811103aa 0xb426483e9000a)) (q (w 0x8c00b802b006a 0x1034151800e804b 0x2784065860303aa 0x242978007004a) (w 0x13241f48387000a 0x5c0158035005a 0x3540b5400f8046 0x1abc34a897b0486))))) (q (q (q (q (w 0x12f43f28a6506da 0xac01a800f0992 0x8c1f48009043e 0x20042a087ec801f) (w 0x1d2a012c001001a 0x203c40487eb00e2 0x5c0118005000e 0x3c0ff80250076)) (q (w 0xae0008009043e 0x1fc43ef80710e7d 0x9401585410fde 0x87c003803b03fe) (w 0x240078023000a 0x6440f94009802e 0x3e264882916b2 0x84147801d0025))) (q (q (w 0x22009c00906f2 0x77c13d40178346 0x5d41b581e300ae 0x8e0748008803b) (w 0x2418e8005005d 0x17437e4025801a 0x22015c0010112 0x254008402d9426)) (q (w 0xc438688a90452 0x20240db80430002 0x240168813000e 0x4c37640118002) (w 0x1d22009c52b0042 0x2411d8807002e 0x54c14a81b08043 0x182c44a868d035e)))) (q (q (q (w 0x132411d811904fa 0x1d24017c0090002 0x88c3ff80210902 0x3c0224021801a) (w 0x6dc00b874102d6 0xc600680090476 0xc43a1802f0ff1 0x840038229001a)) (q (w 0x1bba010c22301ea 0x1c2c0038705002e 0x24111823b0042 0x46008802d0026) (w 0x2400681e50639 0x8601680248027 0x8400380130e85 0x14008831d0052))) (q (q (w 0x42a009c00d0012 0x4414f8107000a 0x1cea010c0090002 0xa7c0838021002e) (w 0x4004823b0022 0x14cc068874a8023 0x10ec14c880f0fd6 0x8600480010022)) (q (w 0x96013801d0e3d 0xb8c15689f70459 0x6dc60180d100d6 0x14bc24081cf0476) (w 0x1a7433b86a90bd2 0x14cc352868d0f82 0x4004836b00ae 0x2401281b5001a))))))) (q (q (q (q (q (q (w 0x10ec14c80210002 0x1d02013c0010022 0x4004800d01a2 0x6bc1ef89788053) (w 0x54c06881b10442 0xca421980290992 0xdac0f180570016 0x1a7c41b86a90c02)) (q (w 0x400486a50d1a 0x9434687c1034e 0x400485330d4a 0x9c008843b0532) (w 0x254a010c0010042 0x1c1148809001e 0x200438688a91026 0x2400680010476))) (q (q (w 0x17400e872a801f 0x741ab8052803b 0x3e0088021001e 0x44007802b0fb9) (w 0x1c020400f8002 0xb400780130fea 0x7ac02940118012 0x3c094802d1026)) (q (w 0xfa009c0010022 0x6409487eb01c6 0x13a00cc001001a 0x1c3a00ec0090002) (w 0x3ec0038725002e 0x1c00c801d007e 0x3c094823b0026 0x4600680090022)))) (q (q (q (w 0x41c0db806d0e75 0x240078011053e 0x284c409400f8002 0x3a008c0010012) (w 0x1ec3134013870e 0x298412382410326 0x181441883e90992 0x18344408607106e)) (q (w 0x3c004823b04fa 0x2c340058309002f 0x2c440382bd013e 0x1fa43e387ff1016) (w 0x3400980090006 0x4c00880030e92 0x4c00880030fea 0x4400187f50e32))) (q (q (w 0x52005c013001e 0xaf44cc809f0156 0x10c40194015813a 0x7ec00a88070012) (w 0x10c455687b70f92 0x312200ac0130006 0x54c04e82bd09aa 0x6b40db868d100e)) (q (w 0x1ffc4a3806d0c16 0x4c00480030a56 0x543858749001a 0x4c00880030016) (w 0x2f434682948017 0x2254303860b035e 0x3c264823b04fa 0x1ffc40581190012))))) (q (q (q (q (w 0x4c001805f0f8e 0x28e2001c00d0002 0x19e452781d91882 0x2f44ba85f90bc2) (w 0x136c26c85df0326 0x132422f81b71392 0x2411d800f0012 0xc009801a802b)) (q (w 0x6602580088007 0xe008800b0005 0x1c40487cb0225 0xc00080090746) (w 0x1d0405887f88017 0x460068009000a 0x1ef402a81910705 0x3b411d8009036e))) (q (q (w 0x117c00185270452 0x2c4004401b8012 0xe8c00d870f003b 0xa4c0f086068037) (w 0x1d0c11d801704fa 0x14bc1f4801b0456 0x240078003000e 0x6c01987ee8037)) (q (w 0x440048003000e 0xc00380050746 0x132430f89868037 0x3c00483e90476) (w 0x7411580168043 0x5e001852f0042 0x181c26c84db0179 0x117c0db827d1392)))) (q (q (q (w 0x1fc43f7823b0992 0x3c0018007002e 0x5a400883090012 0x8a40f4801b080a) (w 0x2c1d18003000e 0x3ac3824011800a 0x241d18007063a 0x1043804017801a)) (q (w 0xc0048007002e 0x2b62008c011000a 0xfc10e80c70a2e 0x149c297800700d2) (w 0x44218857900ba 0x3400980030016 0x24052831c8017 0x1d0a008c00d001e))) (q (q (w 0x1fbc065814d165a 0x8ec3d28740802f 0x3400587ed0fc2 0x5200dc00f0012) (w 0xfa45ce80050e8a 0x14bc01e816106da 0x3c00d800b0006 0x88c3838014801f)) (q (w 0x2c001852f0022 0x543ef4011800a 0x2c00780110fe2 0x1c00b801b000a) (w 0x4c001800b0a5e 0x88c03080ca801f 0x24001800b0a5e 0x32401186e08017)))))) (q (q (w 0x1c0c0888723003e 0x1fe402e8579036e 0x3c00180071002 0x4004800d0016) (w 0x5425c89c8801b 0x117c0db80050016 0x2400684c90476 0x32400c86e2800b)) (q (w 0x15e43828725003e 0x1c002880900ba 0x4005800f0006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  intro h16 h27 h28 h30 h31 h32 h44 h52 h56 h58 h59 h62 h64 h79 h100 h108 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4147,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R Z2379 u126 126),Z3579⟩,⟨(R u100 Z177 100),(R u37 (R u1 Z1666 1) 37),Z2594,Z3792⟩,⟨Z513,(R u101 Z1895 101),(R u57 Z2924 57),Z3931⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2106 121),Z3317,Z4021⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1158 85),Z2400,Z3651⟩,⟨Z317,(R u100 Z1752 100),(R u100 Z2676 100),Z3860⟩,⟨(R (R Z559 u79 79) u91 91),(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122),(R Z3952 u14 14)⟩,⟨Z927,(R (R Z2169 u108 108) u122 122),Z3351,(R Z4043 u26 26)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1230 u96 96) u120 120),(R (R Z2459 u16 16) u64 64),Z3716⟩,⟨(R u65 Z434 65),(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨(R Z613 u108 108),(R u101 Z1995 101),(R Z3100 u122 122),(R Z3973 u79 79)⟩,⟨Z959,(R u37 Z2278 37),Z3445,Z4092⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2511,Z3761⟩,⟨Z488,(R (R u100 Z1868 100) u108 108),Z2823,Z3910⟩,⟨(R Z718 u94 94),(R u100 Z2048 100),(R (R Z3232 u59 59) u64 64),Z3998⟩,⟨Z1023,Z2330,Z3509,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4153,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1073 85),Z2385,Z3616⟩,⟨(R u100 Z182 100),(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u52 52) u59 59),Z3827⟩,⟨(R u27 Z518 27),Z1905,(R u57 Z2928 57),Z3935⟩,⟨(R u85 (R u65 Z862 65) 85),Z2135,Z3322,Z4026⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2408,Z3666⟩,⟨(R (R Z352 u69 69) u79 79),Z1758,(R u100 Z2683 100),Z3864⟩,⟨Z565,Z1958,(R u121 Z3036 121),(R Z3956 u14 14)⟩,⟨Z932,(R (R Z2193 u44 44) u59 59),Z3410,(R Z4049 u26 26)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1271 121),Z2469,Z3722⟩,⟨(R u65 Z443 65),Z1817,(R u62 (R u56 Z2764 56) 62),Z3886⟩,⟨(R Z617 u108 108),Z2009,Z3105,(R Z3978 u79 79)⟩,⟨(R Z983 u91 91),Z2299,Z3460,Z4098⟩⟩,⟨⟨Z139,Z1436,Z2548,Z3774⟩,⟨Z495,(R u37 Z1875 37),Z2850,Z3915⟩,⟨(R Z723 u94 94),(R Z2061 u120 120),Z3239,Z4002⟩,⟨Z1033,(R u62 Z2341 62),Z3515,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4161,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),Z2389,Z3620⟩,⟨(R u100 Z186 100),Z1712,Z2639,Z3831⟩,⟨(R u27 Z522 27),(R u37 Z1910 37),(R u121 Z2937 121),(R Z3941 u14 14)⟩,⟨Z883,(R (R Z2143 u44 44) u58 58),Z3327,Z4031⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1187 32),Z2414,Z3690⟩,⟨Z399,Z1785,(R u100 Z2693 100),Z3874⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1969 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3962 u79 79)⟩,⟨Z942,Z2215,Z3418,Z4084⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1336 u94 94) u122 122),Z2481,Z3752⟩,⟨(R u65 Z450 65),(R u100 Z1850 100),Z2798,Z3899⟩,⟨Z650,(R u56 Z2021 56),(R u121 Z3143 121),(R Z3983 u26 26)⟩,⟨Z990,(R u101 Z2311 101),Z3491,Z4115⟩⟩,⟨⟨Z155,(R (R Z1445 u91 91) u96 96),(R Z2566 u58 58),Z3780⟩,⟨Z499,(R u37 Z1882 37),(R Z2856 u120 120),Z3920⟩,⟨(R (R Z749 u16 16) u31 31),(R u57 Z2074 57),Z3258,Z4007⟩,⟨Z1039,Z2356,Z3522,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1132 21),Z2394,Z3642⟩,⟨Z287,(R Z1735 u36 36),Z2644,Z3837⟩,⟨(R u27 Z531 27),(R u101 Z1933 101),(R u121 Z2941 121),(R Z3947 u14 14)⟩,⟨Z922,(R (R Z2164 u108 108) u122 122),Z3337,(R Z4039 u26 26)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1199 32),(R Z2432 u79 79),Z3710⟩,⟨Z405,(R u100 Z1797 100),(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨Z594,(R u37 Z1973 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3968 u79 79)⟩,⟨Z946,(R Z2220 u108 108),Z3434,Z4088⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1340 u94 94) u122 122),(R Z2486 u108 108),Z3757⟩,⟨Z474,(R u100 Z1863 100),(R u56 Z2812 56),Z3905⟩,⟨(R (R Z668 u69 69) u79 79),(R Z2033 u36 36),(R u62 (R u30 Z3167 30) 62),Z3992⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z2320 101),Z3501,Z4119⟩⟩,⟨⟨Z172,(R Z1496 u94 94),(R Z2589 u122 122),Z3786⟩,⟨Z503,(R u101 Z1890 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3926⟩,⟨Z821,(R u121 Z2093 121),Z3296,Z4015⟩,⟨(R u85 Z1060 85),Z2368,Z3574,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4148,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R Z2380 u126 126),Z3613⟩,⟨Z178,(R u37 (R u1 Z1672 1) 37),Z2613,Z3823⟩,⟨(R u27 Z515 27),(R u101 Z1898 101),(R u57 Z2925 57),Z3932⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2109 121),Z3318,Z4023⟩⟩,⟨⟨Z35,(R u85 Z1159 85),Z2401,Z3661⟩,⟨(R Z323 u5 5),(R u100 Z1753 100),Z2677,Z3861⟩,⟨(R (R Z561 u79 79) u91 91),(R u101 Z1938 101),(R u121 Z3026 121),(R Z3953 u14 14)⟩,⟨Z928,Z2170,Z3353,(R Z4044 u26 26)⟩⟩,⟨⟨Z87,Z1235,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3718⟩,⟨(R u65 Z437 65),Z1808,(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨(R Z614 u108 108),(R u101 Z1996 101),(R (R Z3101 u108 108) u122 122),(R Z3974 u79 79)⟩,⟨Z969,(R u37 Z2281 37),Z3446,Z4093⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u121 Z2516 121),Z3762⟩,⟨Z489,(R (R u100 Z1869 100) u108 108),Z2824,Z3911⟩,⟨Z719,(R u100 Z2050 100),(R (R (R Z3233 u31 31) u59 59) u64 64),Z3999⟩,⟨Z1029,(R u62 Z2332 62),Z3510,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2386,Z3617⟩,⟨(R u100 Z183 100),(R u101 (R u65 Z1698 65) 101),(R Z2620 u59 59),Z3828⟩,⟨Z519,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3937⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2138 u44 44) u58 58),Z3323,Z4027⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2409,Z3668⟩,⟨Z359,Z1763,(R u100 Z2687 100),Z3866⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 Z1959 37),(R u121 Z3037 121),(R Z3958 u14 14)⟩,⟨Z933,(R (R Z2194 u44 44) u59 59),Z3412,Z4081⟩⟩,⟨⟨(R u1 Z91 1),(R Z1282 u91 91),Z2471,Z3724⟩,⟨(R u65 Z446 65),(R u100 Z1845 100),(R u56 Z2765 56),Z3895⟩,⟨Z618,Z2011,(R u62 (R u57 Z3106 57) 62),(R Z3980 u79 79)⟩,⟨(R Z984 u91 91),(R u101 Z2304 101),Z3465,Z4101⟩⟩,⟨⟨Z141,Z1440,(R (R Z2562 u52 52) u58 58),Z3775⟩,⟨Z496,(R u37 Z1878 37),Z2852,Z3917⟩,⟨(R (R Z745 u16 16) u31 31),Z2064,Z3242,Z4003⟩,⟨Z1036,(R u62 Z2343 62),Z3517,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2390,Z3635⟩,⟨(R u100 Z187 100),Z1729,Z2641,Z3832⟩,⟨(R u27 Z524 27),(R u37 Z1911 37),(R u121 Z2938 121),(R Z3942 u14 14)⟩,⟨Z899,Z2148,Z3328,Z4033⟩⟩,⟨⟨(R u65 Z63 65),(R u56 Z1189 56),Z2416,Z3703⟩,⟨Z401,(R Z1787 u36 36),(R Z2695 u120 120),Z3875⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1970 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3963 u79 79)⟩,⟨Z943,(R Z2217 u108 108),Z3420,Z4085⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1337 u94 94) u122 122),(R Z2482 u108 108),Z3753⟩,⟨Z455,(R u100 Z1851 100),(R (R Z2803 u120 120) u126 126),Z3900⟩,⟨Z651,(R u56 Z2025 56),(R u121 Z3144 121),(R Z3984 u26 26)⟩,⟨(R Z1010 u28 28),(R u101 Z2313 101),Z3495,Z4116⟩⟩,⟨⟨Z158,(R u85 Z1487 85),(R (R Z2567 u52 52) u58 58),Z3782⟩,⟨Z500,(R u37 Z1885 37),(R u56 Z2863 56),Z3921⟩,⟨Z814,(R u57 Z2076 57),Z3259,Z4008⟩,⟨Z1040,Z2359,Z3524,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),Z2395,Z3644⟩,⟨Z288,(R u100 Z1749 100),Z2645,Z3854⟩,⟨(R u27 Z532 27),(R u101 Z1934 101),(R u121 Z2942 121),(R Z3948 u14 14)⟩,⟨Z923,(R (R Z2166 u108 108) u122 122),Z3339,(R Z4040 u26 26)⟩⟩,⟨⟨(R u65 Z68 65),(R u56 (R u32 Z1200 32) 56),Z2435,Z3712⟩,⟨(R u1 Z411 1),(R u100 Z1798 100),(R u37 (R u21 Z2719 21) 37),Z3879⟩,⟨Z597,(R u101 Z1985 101),Z3087,(R Z3970 u79 79)⟩,⟨(R u27 Z953 27),(R Z2221 u108 108),Z3436,Z4089⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1355 27),(R Z2487 u108 108),Z3758⟩,⟨(R (R Z480 u14 14) u26 26),(R (R u100 Z1865 100) u108 108),(R u56 Z2813 56),Z3907⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z2042 100),(R u62 (R u30 Z3178 30) 62),Z3995⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z2322 101),Z3505,Z4121⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z2591 u122 122),Z3787⟩,⟨Z504,(R u101 Z1891 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3927⟩,⟨(R (R Z824 u79 79) u96 96),(R u121 Z2096 121),(R (R (R Z3312 u96 96) u120 120) u126 126),Z4016⟩,⟨(R u85 Z1061 85),Z2370,Z3575,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4149,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1068 85),Z2382,Z3614⟩,⟨(R u100 Z180 100),(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3825⟩,⟨Z516,(R u101 Z1901 101),(R u57 Z2926 57),Z3933⟩,⟨(R u21 (R u1 Z847 1) 21),Z2112,Z3319,Z4024⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1166 85),Z2404,Z3663⟩,⟨Z333,(R u100 Z1754 100),(R u100 Z2681 100),Z3862⟩,⟨(R (R Z563 u79 79) u91 91),(R u101 Z1939 101),(R u121 Z3027 121),(R Z3954 u14 14)⟩,⟨Z929,Z2188,Z3359,(R Z4045 u26 26)⟩⟩,⟨⟨Z88,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3719⟩,⟨(R u65 Z440 65),Z1809,(R u101 (R u85 Z2746 85) 101),Z3884⟩,⟨(R Z615 u108 108),(R u101 Z1997 101),(R (R Z3102 u108 108) u122 122),(R Z3975 u79 79)⟩,⟨Z972,(R u37 Z2287 37),Z3447,Z4094⟩⟩,⟨⟨(R u65 Z129 65),Z1434,Z2537,Z3763⟩,⟨Z491,(R (R u100 Z1870 100) u108 108),Z2832,Z3912⟩,⟨(R Z720 u94 94),Z2052,(R (R (R Z3234 u31 31) u59 59) u64 64),Z4000⟩,⟨Z1030,(R u62 Z2335 62),Z3512,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4157,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),Z2387,Z3618⟩,⟨Z184,(R u101 (R u65 Z1703 65) 101),Z2630,Z3829⟩,⟨(R u27 Z520 27),(R u37 Z1907 37),(R u121 Z2935 121),Z3939⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2140 u44 44) u58 58),Z3325,Z4028⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),Z2411,Z3670⟩,⟨Z363,Z1765,Z2688,Z3868⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 Z1960 37),(R u121 Z3039 121),(R Z3960 u14 14)⟩,⟨Z936,(R (R Z2195 u44 44) u59 59),Z3415,Z4082⟩⟩,⟨⟨(R u1 Z92 1),Z1316,Z2475,Z3735⟩,⟨(R u65 Z447 65),(R u100 Z1847 100),(R u62 (R u56 Z2767 56) 62),(R Z3896 u14 14)⟩,⟨(R (R (R Z642 u5 5) u14 14) u29 29),(R u56 Z2019 56),(R u62 (R u57 Z3111 57) 62),Z3981⟩,⟨(R Z988 u91 91),(R u101 Z2307 101),Z3467,Z4102⟩⟩,⟨⟨Z149,(R (R Z1441 u91 91) u96 96),(R (R Z2563 u52 52) u58 58),Z3776⟩,⟨Z497,(R u37 Z1879 37),(R Z2853 u120 120),(R Z3918 u14 14)⟩,⟨(R (R Z747 u16 16) u31 31),(R u57 Z2067 57),Z3245,Z4004⟩,⟨Z1037,(R u62 Z2346 62),Z3519,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,Z2391,Z3639⟩,⟨Z188,Z1732,Z2642,Z3833⟩,⟨(R u27 Z528 27),(R u37 Z1913 37),(R u121 Z2939 121),(R Z3943 u14 14)⟩,⟨(R (R Z904 u22 22) u26 26),Z2150,Z3331,(R Z4036 u26 26)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1190 32),Z2420,Z3707⟩,⟨Z403,(R Z1788 u36 36),Z2700,Z3876⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1971 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z3964 u26 26) u79 79)⟩,⟨(R u27 Z944 27),(R Z2218 u108 108),Z3432,Z4086⟩⟩,⟨⟨Z113,(R Z1338 u122 122),(R Z2483 u108 108),Z3755⟩,⟨Z459,(R u100 Z1854 100),Z2806,(R Z3901 u26 26)⟩,⟨(R (R Z665 u69 69) u79 79),Z2026,(R Z3155 u126 126),Z3989⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z2316 101),Z3496,Z4117⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1490 85),Z2583,Z3783⟩,⟨Z501,(R u37 (R Z1888 u5 5) 37),(R u56 Z2869 56),Z3922⟩,⟨Z816,(R u57 Z2080 57),Z3260,Z4011⟩,⟨Z1041,Z2362,Z3525,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1142 21),Z2398,Z3645⟩,⟨Z291,(R u100 Z1750 100),Z2646,Z3858⟩,⟨Z542,(R u101 Z1935 101),(R u121 Z2943 121),(R Z3950 u14 14)⟩,⟨Z924,(R (R Z2167 u108 108) u122 122),Z3340,(R Z4041 u26 26)⟩⟩,⟨⟨(R u65 Z69 65),(R u56 Z1201 56),Z2437,Z3713⟩,⟨(R u1 Z414 1),(R u100 Z1799 100),(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨Z599,(R u101 Z1986 101),Z3096,(R Z3971 u79 79)⟩,⟨(R u27 Z954 27),Z2222,Z3437,Z4090⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2488,Z3759⟩,⟨(R (R Z484 u14 14) u26 26),(R (R u100 Z1866 100) u108 108),(R u56 Z2814 56),Z3908⟩,⟨Z701,(R u100 Z2044 100),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z3996⟩,⟨Z1018,Z2325,Z3506,Z4123⟩⟩,⟨⟨Z175,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z2592 u122 122),Z3789⟩,⟨Z505,(R u101 Z1892 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3929⟩,⟨(R (R Z827 u79 79) u96 96),(R u121 Z2100 121),(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z4017 u26 26)⟩,⟨(R u85 Z1062 85),Z2373,Z3577,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4151,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),Z2383,Z3615⟩,⟨Z181,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3826⟩,⟨Z517,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z3934⟩,⟨(R u21 (R u1 Z849 1) 21),Z2117,Z3321,Z4025⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2406,Z3665⟩,⟨Z336,Z1755,Z2682,Z3863⟩,⟨(R (R Z564 u79 79) u91 91),(R u101 Z1941 101),(R u121 Z3028 121),(R Z3955 u14 14)⟩,⟨Z930,(R (R Z2191 u44 44) u59 59),Z3384,(R Z4047 u26 26)⟩⟩,⟨⟨(R u1 Z89 1),(R u121 Z1268 121),Z2464,Z3721⟩,⟨(R u65 Z441 65),Z1811,Z2753,Z3885⟩,⟨(R Z616 u108 108),(R u101 Z1998 101),(R (R Z3104 u108 108) u122 122),(R Z3976 u79 79)⟩,⟨Z981,(R u37 Z2290 37),Z3449,Z4097⟩⟩,⟨⟨(R u65 Z130 65),Z1435,Z2541,Z3764⟩,⟨Z492,(R u37 Z1873 37),Z2849,Z3913⟩,⟨(R Z722 u94 94),(R u100 Z2055 100),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4001⟩,⟨Z1031,Z2340,Z3514,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4160,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),Z2388,Z3619⟩,⟨(R u100 Z185 100),(R u101 (R u65 Z1704 65) 101),Z2636,Z3830⟩,⟨Z521,(R u37 Z1908 37),(R u121 Z2936 121),(R (R Z3940 u14 14) u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2141 u44 44) u58 58),Z3326,Z4029⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2413,Z3689⟩,⟨Z372,Z1782,(R u100 Z2689 100),Z3873⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1961 37),Z3052,(R Z3961 u79 79)⟩,⟨(R u27 Z941 27),(R Z2196 u59 59),Z3417,Z4083⟩⟩,⟨⟨(R u1 Z102 1),Z1328,Z2477,Z3742⟩,⟨(R u65 Z449 65),(R u100 Z1848 100),(R u62 Z2770 62),(R Z3897 u79 79)⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),Z2020,(R u57 Z3117 57),Z3982⟩,⟨Z989,(R u101 Z2310 101),Z3488,Z4114⟩⟩,⟨⟨Z152,(R (R Z1442 u91 91) u96 96),(R (R Z2565 u52 52) u58 58),Z3778⟩,⟨Z498,(R u37 Z1880 37),(R Z2855 u120 120),(R Z3919 u79 79)⟩,⟨(R (R Z748 u16 16) u31 31),(R u57 Z2070 57),Z3246,Z4006⟩,⟨Z1038,(R Z2351 u14 14),Z3521,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),Z2392,Z3641⟩,⟨Z284,(R Z1734 u36 36),Z2643,Z3835⟩,⟨(R u27 Z529 27),(R u101 Z1932 101),(R u121 Z2940 121),(R (R Z3944 u14 14) u26 26)⟩,⟨Z920,Z2161,Z3333,(R Z4037 u26 26)⟩⟩,⟨⟨(R u65 Z65 65),(R u56 (R u32 Z1191 32) 56),Z2425,Z3708⟩,⟨Z404,(R u100 Z1796 100),(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨Z593,(R u37 Z1972 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3967 u79 79)⟩,⟨(R u27 Z945 27),(R Z2219 u108 108),Z3433,Z4087⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1339 u94 94) u122 122),(R Z2484 u108 108),Z3756⟩,⟨Z463,(R u100 Z1860 100),(R u56 Z2811 56),Z3904⟩,⟨(R (R Z666 u69 69) u79 79),(R u56 Z2031 56),(R u62 Z3166 62),Z3991⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z2317 101),Z3500,Z4118⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1493 85),(R Z2588 u122 122),Z3784⟩,⟨Z502,(R u101 Z1889 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3923 u26 26)⟩,⟨Z818,Z2086,Z3263,Z4012⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),Z2366,Z3572,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),Z2399,Z3649⟩,⟨(R Z296 u69 69),(R u100 Z1751 100),Z2675,Z3859⟩,⟨Z547,(R u101 Z1936 101),(R u121 Z2944 121),(R Z3951 u14 14)⟩,⟨Z925,(R Z2168 u122 122),Z3341,(R Z4042 u26 26)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 (R u32 Z1202 32) 56),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3715⟩,⟨Z429,(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨Z612,(R u101 Z1987 101),(R (R Z3099 u108 108) u122 122),(R Z3972 u79 79)⟩,⟨(R u27 Z956 27),Z2276,Z3439,Z4091⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u57 Z2490 57),Z3760⟩,⟨Z486,(R u100 Z1867 100),(R u56 Z2815 56),Z3909⟩,⟨Z710,Z2046,Z3211,Z3997⟩,⟨Z1020,Z2329,Z3508,Z4124⟩⟩,⟨⟨(R u100 Z176 100),Z1659,(R Z2593 u122 122),Z3791⟩,⟨Z512,(R u101 Z1894 101),(R u57 Z2923 57),Z3930⟩,⟨(R (R Z828 u79 79) u96 96),(R u121 Z2102 121),(R (R (R Z3316 u96 96) u120 120) u126 126),Z4020⟩,⟨(R u85 Z1064 85),(R Z2376 u126 126),Z3578,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
