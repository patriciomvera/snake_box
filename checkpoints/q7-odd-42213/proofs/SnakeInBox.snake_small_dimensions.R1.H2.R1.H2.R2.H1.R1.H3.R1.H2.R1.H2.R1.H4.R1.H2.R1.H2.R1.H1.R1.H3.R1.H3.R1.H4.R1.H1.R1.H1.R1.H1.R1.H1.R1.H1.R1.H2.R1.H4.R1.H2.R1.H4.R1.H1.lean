import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228259887) (lf 51682885648454) (lf 3195179)) (node (lf 113809185431687) (lf 34088551858198) (lf 8634112179769926238370) (lf 98966515908636)) (node (lf 119859250954395) (lf 17114325175) (lf 132507057823949) (lf 139650057355316)) (node (lf 56628540137479) (lf 7315529805) (lf 2039929) (lf 16643981419))) (node (node (lf 4630585349) (lf 62125695639569) (lf 1794139) (lf 3342661)) (node (lf 12013723795) (lf 16711622839) (lf 1062977070777794724) (lf 12080930868)) (node (lf 6375858199) (lf 1630403) (lf 140203907735783) (lf 1835203)) (node (lf 26940786663461) (lf 6375989319) (lf 68726792364093) (lf 26940786663461))) (node (node (lf 2617434119) (lf 3959873587) (lf 1567303803656044572) (lf 3195235)) (node (lf 810733704834072708) (lf 16845856923) (lf 9076870067985174806694) (lf 1925283)) (node (lf 1466531) (lf 5839052807) (lf 62129789599792) (lf 15034138710)) (node (lf 8560118009301034107016) (lf 7583965261) (lf 9408965512754617893054) (lf 8560118009301034107016))) (node (node (lf 2751537159) (lf 32988905898004) (lf 6376054863) (lf 10939924496)) (node (lf 47832446984199) (lf 12684992669) (lf 1007723) (lf 15771959336)) (node (lf 125906229469349) (lf 5369266184) (lf 2056419) (lf 17047486590)) (node (lf 4094042157) (lf 14698602707) (lf 3227907) (lf 4094042157)))) (node (node (node (lf 1204357) (lf 7449600047) (lf 119311441649815) (lf 3326251)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 59380406698020) (lf 15033663516)) (node (lf 51129505521685) (lf 1564849) (lf 9298240007368015970476) (lf 15033876534)) (node (lf 100617059377319) (lf 14027432133) (lf 2056315) (lf 17047576702))) (node (node (lf 9463472261) (lf 11879702673) (lf 6376087635) (lf 3244363)) (node (lf 3556941843) (lf 136901614280873) (lf 61029808136231) (lf 1335363)) (node (lf 2214830097) (lf 6778626117) (lf 140203773452463) (lf 15436636262)) (node (lf 22542538801160) (lf 7449731087) (lf 68726725247036) (lf 22542538801160))) (node (node (lf 10134560903) (lf 12550840499) (lf 15101305037) (lf 3309933)) (node (lf 5838659603) (lf 68723570860061) (lf 136905372803303) (lf 16912449571)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 16175145137) (lf 15772336214)) (node (lf 1433773) (lf 132506252353741) (lf 2089201) (lf 1433773))) (node (node (lf 2751602697) (lf 103915996881045) (lf 123710025162959) (lf 9664225296)) (node (lf 117657878806662) (lf 139100905906333) (lf 2056427) (lf 100067638165556)) (node (lf 6641602578041397330052) (lf 1679555) (lf 1859763) (lf 131956697071716)) (node (lf 7315365933) (lf 14832836757) (lf 3326211) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 9076798002144061571222) (lf 3309875)) (node (lf 7674638256168252833928) (lf 9076653869361651925142) (lf 125909316706469) (lf 15771861020)) (node (lf 8117288054694580748428) (lf 1515681) (lf 62129856897071) (lf 15772074038)) (node (lf 127005875314855) (lf 13758931085) (lf 8523833435) (lf 138555109113976))) (node (node (lf 13221601413) (lf 11879686289) (lf 14832853147) (lf 3178833)) (node (lf 29139004465157) (lf 4228358203) (lf 60480052314150) (lf 1835043)) (node (lf 15100813457) (lf 15369609413) (lf 1974385) (lf 16107044931)) (node (lf 128104447402149) (lf 14027448463) (lf 69827176546398) (lf 128104447402149))) (node (node (lf 11208351879) (lf 1482805) (lf 14832738461) (lf 3260783)) (node (lf 3691175943) (lf 68723570745373) (lf 136904835899561) (lf 98967321215016)) (node (lf 55528894341157) (lf 127008023044231) (lf 811091) (lf 139652339056726)) (node (lf 1433763) (lf 1080978823360118928) (lf 2072801) (lf 1433763))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 1144037465621479630) (lf 126453501706256)) (node (lf 2214764553) (lf 8523341883) (lf 62129722662957) (lf 15033860148)) (node (lf 1368103) (lf 1794255) (lf 16712130775) (lf 15435915366)) (node (lf 12684992677) (lf 120960776290452) (lf 3227941) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 8781505959783715618958) (lf 15101272279) (lf 3350935)) (node (lf 10134659219) (lf 12416639157) (lf 1062977070778040516) (lf 139648446742556)) (node (lf 6375612443) (lf 581699) (lf 69826438291503) (lf 139650191573046)) (node (lf 127005875298439) (lf 1695823) (lf 17114816699) (lf 127005875298439))) (node (node (lf 1105927) (lf 1466419) (lf 9224371956933029675162) (lf 3277149)) (node (lf 99516339626117) (lf 12819341499) (lf 9076870068535266394278) (lf 15435874339)) (node (lf 417827) (lf 1630279) (lf 62129722499121) (lf 16912449603)) (node (lf 8560118009301034123428) (lf 14966972559) (lf 17114718431) (lf 8560118009301034123428))) (node (node (lf 13356032135) (lf 33538661720085) (lf 69825364451415) (lf 3252619)) (node (lf 47832446984211) (lf 12685107357) (lf 1925227) (lf 117659019165736)) (node (lf 99517413531813) (lf 5436399625) (lf 2056439) (lf 1925344)) (node (lf 1925307) (lf 12470404365078690807826) (lf 1144052860462170336) (lf 1925307))) (node (node (lf 112709673787525) (lf 34638307680279) (lf 1859683) (lf 139647641436176)) (node (lf 2147647496) (lf 8523341871) (lf 68726792429645) (lf 15772057652)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 17114783927) (lf 138553901154406)) (node (lf 15906218125) (lf 1761367) (lf 3227943) (lf 15906218125))))) (node (node (node (node (lf 548871) (lf 7449485359) (lf 51682885648406) (lf 3244331)) (node (lf 113261375774854) (lf 30239925518358) (lf 1876069) (lf 100066027552796)) (node (lf 119859250946194) (lf 17114325167) (lf 132507057823917) (lf 12214362166)) (node (lf 88858040197222780681601030) (lf 6241755205) (lf 16712016089) (lf 16912449643))) (node (node (lf 2483200005) (lf 11215841098488869093392) (lf 6376104027) (lf 3211591)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 1892455) (lf 12214255651)) (node (lf 1318945) (lf 1728707) (lf 132507192058063) (lf 15301640259)) (node (lf 22542605918217) (lf 7449731143) (lf 68727664902236) (lf 22542605918217))) (node (node (lf 4764917767) (lf 3691405331) (lf 15101305051) (lf 3228003)) (node (lf 1237015) (lf 1548349) (lf 132506789404901) (lf 16107044899)) (node (lf 1859747) (lf 6912794631) (lf 62129655382064) (lf 125358687682646)) (node (lf 483373) (lf 7583965201) (lf 2089213) (lf 483373))) (node (node (lf 2751537157) (lf 99517816152213) (lf 8523604055) (lf 92368640737296)) (node (lf 118209782145171) (lf 16980091037) (lf 1941739) (lf 131952670539816)) (node (lf 125905424130181) (lf 647235) (lf 2056403) (lf 126459138850916)) (node (lf 7315267629) (lf 14430134419) (lf 3252619) (lf 7315267629)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 118211661586583) (lf 3178801)) (node (lf 7674566190327676371080) (lf 105015642742935) (lf 55531914428452) (lf 125354795368476)) (node (lf 51131384602653) (lf 1564833) (lf 1957999) (lf 125356540198966)) (node (lf 96218610196615) (lf 14027432077) (lf 8523849851) (lf 136355548954736))) (node (node (lf 10000343173) (lf 11879686313) (lf 4501428942933745877018) (lf 3260747)) (node (lf 1946329093) (lf 16711622825) (lf 60480052543558) (lf 1597603)) (node (lf 10805813393) (lf 5167947781) (lf 131407143362735) (lf 1925187)) (node (lf 26391030841352) (lf 4058707078566841466894) (lf 1139548160517701820) (lf 26391030841352))) (node (node (lf 11208302727) (lf 12148170899) (lf 16980386013) (lf 3342701)) (node (lf 188423) (lf 33538661785629) (lf 132506789404841) (lf 16912769148)) (node (lf 29139809902597) (lf 127008023109831) (lf 1007715) (lf 131955757547606)) (node (lf 1417379) (lf 123709085556881) (lf 2089185) (lf 1417379))) (node (node (lf 139273) (lf 846777897163571364) (lf 140202833862871) (lf 13087408144)) (node (lf 2214780949) (lf 1564735) (lf 1941613) (lf 12080144436)) (node (lf 8412490009117514285188) (lf 1794253) (lf 1728691) (lf 136354743648356)) (node (lf 11879686309) (lf 14564237461) (lf 3350935) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 9076770979996205891734) (lf 3178813)) (node (lf 1204243) (lf 9076626847213796245654) (lf 130307766132901) (lf 131951865233436)) (node (lf 8117414157133615939732) (lf 855787295642878112) (lf 69826572574799) (lf 131953610063926)) (node (lf 127004935774343) (lf 15906611405) (lf 8523833403) (lf 139654620758136))) (node (node (lf 11074183301) (lf 11879653521) (lf 16846151899) (lf 3293521)) (node (lf 10182836931262867980292) (lf 4094124083) (lf 128108608413863) (lf 1835171)) (node (lf 1335331) (lf 13758931077) (lf 62129856946257) (lf 16107724912)) (node (lf 128104984289447) (lf 14966972615) (lf 69827176546366) (lf 128104984289447))) (node (node (lf 13355835527) (lf 33538661834789) (lf 16980353181) (lf 3285391)) (node (lf 5838659591) (lf 11658617006051033448476) (lf 1117024664621465828) (lf 100066832859176)) (node (lf 55528894275589) (lf 963883583311200390) (lf 811059) (lf 15302656100)) (node (lf 1532079) (lf 1728595) (lf 2040049) (lf 1532079))) (node (node (lf 92918464454789) (lf 846777897163456660) (lf 15101305049) (lf 15771762704)) (node (lf 2147663892) (lf 4228309039) (lf 68727060930637) (lf 125356405981236)) (node (lf 30239724216359) (lf 1925327) (lf 16712130743) (lf 15772467302)) (node (lf 11611185293) (lf 118761350267028) (lf 3309861) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 1450033) (lf 16711885015) (lf 3178821)) (node (lf 12013707411) (lf 101717107974313) (lf 1062977070778040484) (lf 11274616867)) (node (lf 4228128791) (lf 680003) (lf 110620845065368920025317422) (lf 14362001475)) (node (lf 6715398561535624495238) (lf 5436465223) (lf 16846119099) (lf 6715398561535624495238))) (node (node (lf 1543577607) (lf 3691421747) (lf 1810525) (lf 3293533)) (node (lf 10537312389) (lf 16845873339) (lf 8781695141208057757862) (lf 15436374118)) (node (lf 811043) (lf 5839118407) (lf 62129789829200) (lf 16913031292)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 17114718399) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 32988906012708) (lf 6376087639) (lf 3187075)) (node (lf 3691175943) (lf 12685058221) (lf 893035) (lf 15033761832)) (node (lf 95119098552453) (lf 5369282628) (lf 2023651) (lf 16107962480)) (node (lf 1053944579064430754) (lf 1761491) (lf 3162371) (lf 1053944579064430754))) (node (node (lf 95118293082253) (lf 30239992635415) (lf 6913040483) (lf 10469269532)) (node (lf 6107144219) (lf 12819325111) (lf 68726792429613) (lf 131953475846196)) (node (lf 56628540153895) (lf 1679437) (lf 16577781975) (lf 139653412798566)) (node (lf 8707709976289488437388) (lf 52232641470535) (lf 3309863) (lf 8707709976289488437388))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 47834259308566) (lf 3260715)) (node (lf 1187857) (lf 34088551759894) (lf 59930162274341) (lf 13087506460)) (node (lf 1286173) (lf 140200551866551) (lf 139104127590573) (lf 13087719478)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 16712016057) (lf 16913358972))) (node (node (lf 4630683653) (lf 11216124826914795126800) (lf 6241869907) (lf 3162443)) (node (lf 1220629) (lf 12416622761) (lf 61029808365639) (lf 12215148598)) (node (lf 270365) (lf 1859779) (lf 132507192058031) (lf 15302418532)) (node (lf 26940786647049) (lf 5302181903) (lf 68727664902204) (lf 26940786647049))) (node (node (lf 4765048839) (lf 92484965266054652776169490) (lf 16980353243) (lf 3309923)) (node (lf 188435) (lf 33539064504349) (lf 136904835916005) (lf 16107462768)) (node (lf 1351717) (lf 56630687948871) (lf 132507192107185) (lf 126458199326806)) (node (lf 483375) (lf 12396716465226540220432) (lf 17114800353) (lf 483375))) (node (node (lf 73733) (lf 103916265447573) (lf 8523604047) (lf 98965710602256)) (node (lf 118209782145159) (lf 103915996946589) (lf 1958123) (lf 138549740404776)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 2056371) (lf 15301697636)) (node (lf 4094009381) (lf 14698569875) (lf 3260675) (lf 4094009381)))) (node (node (node (lf 1597573) (lf 11879702671) (lf 9076798002144061571270) (lf 3211569)) (node (lf 7674638256168252850316) (lf 7010591510958326464662) (lf 59380406452260) (lf 126454307012636)) (node (lf 51131384569877) (lf 1548465) (lf 69826572574823) (lf 126456051843126)) (node (lf 127005338443943) (lf 14832738501) (lf 8389615707) (lf 138554572243056))) (node (node (lf 11074084997) (lf 97318390276241) (lf 14967087323) (lf 3293515)) (node (lf 3557007381) (lf 1116994424628740264) (lf 60480052543526) (lf 14362001443)) (node (lf 123705863938193) (lf 6778560517) (lf 8855513644349823500462) (lf 1597547)) (node (lf 26391030824968) (lf 14027448519) (lf 2089087) (lf 26391030824968))) (node (node (lf 13355786375) (lf 12550856883) (lf 15101304989) (lf 3211631)) (node (lf 450583) (lf 68723570810925) (lf 136904835915945) (lf 17046683683)) (node (lf 55528894308389) (lf 118211393151111) (lf 1007699) (lf 136353804124246)) (node (lf 1532077) (lf 132506252353681) (lf 2072825) (lf 1532077))) (node (node (lf 2751602697) (lf 846777897163571348) (lf 140202699612375) (lf 117657408552976)) (node (lf 1543675913) (lf 4228341815) (lf 68727060930661) (lf 13087703092)) (node (lf 8412526037914533249156) (lf 1925325) (lf 1126035161941164210) (lf 138553766936676)) (node (lf 12685025453) (lf 14832672917) (lf 3277077) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 9076798002144061472918) (lf 3277117)) (node (lf 1543675923) (lf 9076653869361651826838) (lf 128108474179749) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 1597507) (lf 69826572574767) (lf 136351656640566)) (node (lf 127005875364007) (lf 15906480269) (lf 17114833147) (lf 139654889193596))) (node (node (lf 13221666949) (lf 16174686377) (lf 14967070875) (lf 3277139)) (node (lf 10537312403) (lf 4228341811) (lf 131407143297191) (lf 15301640227)) (node (lf 303139) (lf 15369543813) (lf 62129856946225) (lf 16643981379)) (node (lf 101716168319113) (lf 16040714439) (lf 69827176415294) (lf 101716168319113))) (node (node (lf 11208417415) (lf 33538661834773) (lf 9298167940976811278492) (lf 3309935)) (node (lf 5838921751) (lf 11658900734477227884572) (lf 1117024664621465768) (lf 11274838056)) (node (lf 88255274378863047984037892) (lf 1035941177349128326) (lf 679987) (lf 15436873830)) (node (lf 1925295) (lf 6107619411) (lf 2040033) (lf 1925295))) (node (node (lf 79174032212100) (lf 1499191) (lf 15101272225) (lf 131951059927056)) (node (lf 1476558856) (lf 69823216672815) (lf 68727060930605) (lf 126455917625396)) (node (lf 25841275035655) (lf 1794243) (lf 17114783975) (lf 131956831289446)) (node (lf 15906218149) (lf 120960373522580) (lf 3326245) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 62125695688745) (lf 16711950553) (lf 3227973)) (node (lf 14161191059) (lf 136901614297269) (lf 1044961022799544484) (lf 11275624488)) (node (lf 6375612439) (lf 811075) (lf 110621361578709332567638062) (lf 14362894422)) (node (lf 8486285992611741450374) (lf 6376005711) (lf 9372081034554964132026) (lf 8486285992611741450374))) (node (node (lf 2617319431) (lf 3959857203) (lf 68725718605853) (lf 3342685)) (node (lf 12147990677) (lf 16845889723) (lf 9076843046387410583718) (lf 1925155)) (node (lf 1351843) (lf 6912860231) (lf 62129789829168) (lf 17046683715)) (node (lf 8560118005452542083208) (lf 1712209) (lf 17114587327) (lf 8560118005452542083208))) (node (node (lf 2751537159) (lf 32988906012692) (lf 8523604059) (lf 3219847)) (node (lf 5838659591) (lf 12685058205) (lf 909419) (lf 126455112319016)) (node (lf 125905692598437) (lf 4698177544) (lf 2023635) (lf 16644833400)) (node (lf 1417261) (lf 1794259) (lf 3187075) (lf 1417261))) (node (node (lf 112710479126669) (lf 34638307581975) (lf 106993846205060452603936802) (lf 10940022812)) (node (lf 102814874558611) (lf 17114325179) (lf 110016382146554406048989228) (lf 136351522422836)) (node (lf 56627600613383) (lf 5436448837) (lf 16577781943) (lf 16107044971)) (node (lf 1433647) (lf 52232641470487) (lf 3326247) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 51682885550102) (lf 3309867)) (node (lf 44533509529617) (lf 101717107859607) (lf 59380406698052) (lf 117658213859356)) (node (lf 33537319477269) (lf 140200551833775) (lf 8855504637150434525356) (lf 117659958689846)) (node (lf 88859811120685952352403462) (lf 7315628109) (lf 1121531562716496056) (lf 17046683755))) (node (node (lf 4630814725) (lf 11879702697) (lf 8255152219) (lf 3195211)) (node (lf 1946329107) (lf 16711622837) (lf 56631493189671) (lf 1597475)) (node (lf 270353) (lf 1613893) (lf 140203773452495) (lf 15435874371)) (node (lf 26391030841380) (lf 7449862223) (lf 68727664771132) (lf 26391030841380))) (node (node (lf 9597689991) (lf 12282405043) (lf 14832853149) (lf 3342691)) (node (lf 3691175955) (lf 68723570860085) (lf 128108608659625) (lf 16644333688)) (node (lf 29140078370853) (lf 56630687883271) (lf 16175194289) (lf 14362173526)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 2089209) (lf 10994736881380318609442))) (node (node (lf 2751537157) (lf 101716973625493) (lf 123710025195735) (lf 100065222246416)) (node (lf 100065692762246) (lf 139100905971869) (lf 1925347) (lf 139649252048936)) (node (lf 125906229436549) (lf 1695949) (lf 1859795) (lf 15772450916)) (node (lf 7315234853) (lf 14161584277) (lf 3293443) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 8191327264458147414166) (lf 3227955)) (node (lf 7674638256168252850312) (lf 9076653869361651925158) (lf 128108474425509) (lf 10469859356)) (node (lf 6936696433977169445004) (lf 1515697) (lf 62129856897103) (lf 12214689846)) (node (lf 100616656707719) (lf 15906480325) (lf 8389615675) (lf 139654083887216))) (node (node (lf 11074117765) (lf 132503030833321) (lf 16846135515) (lf 3342667)) (node (lf 3556941829) (lf 1531963) (lf 56631426072614) (lf 14362632278)) (node (lf 15100813469) (lf 11953940561512599404548) (lf 9372026984762365821102) (lf 1925315)) (node (lf 97318121824421) (lf 16040730831) (lf 69826438225983) (lf 97318121824421))) (node (node (lf 10134610055) (lf 12282388627) (lf 16980353229) (lf 3244399)) (node (lf 712727) (lf 68723570810909) (lf 132506789388457) (lf 17046986878)) (node (lf 55528088969221) (lf 127007486173319) (lf 1007667) (lf 138552827412566)) (node (lf 1925293) (lf 1080987069898670284) (lf 2072817) (lf 1925293))) (node (node (lf 335881) (lf 828761849185206420) (lf 140202699579599) (lf 15033565200)) (node (lf 2214780937) (lf 69823216705591) (lf 62129722662989) (lf 117659824472116)) (node (lf 8412526040113556504708) (lf 1695939) (lf 16712130791) (lf 139653278580836)) (node (lf 15906250925) (lf 120960776290500) (lf 3178789) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 16040452239) (lf 9076798001593970114710) (lf 3309885)) (node (lf 3422724115) (lf 9076653868811560468630) (lf 130307497435301) (lf 138548935098396)) (node (lf 8117414157133615890572) (lf 565315) (lf 69826438291535) (lf 138550679928886)) (node (lf 127005338427527) (lf 8707854109071898083468) (lf 17114816731) (lf 127005338427527))) (node (node (lf 13221798021) (lf 16174686353) (lf 16846119067) (lf 3178845)) (node (lf 12147925139) (lf 4501284810151336230938) (lf 9076870068535266394310) (lf 15302156388)) (node (lf 319523) (lf 1026932878448541828) (lf 62129856716849) (lf 16644595832)) (node (lf 6789194545579406164104) (lf 13893165199) (lf 69826371108926) (lf 6789194545579406164104))) (node (node (lf 13355901063) (lf 29140480991253) (lf 1826911) (lf 3342703)) (node (lf 5838659603) (lf 12685107381) (lf 1117024664621449384) (lf 13087604776)) (node (lf 88255274414894044026257412) (lf 4765294601) (lf 67076786634802) (lf 1835115)) (node (lf 1532067) (lf 5839151123) (lf 1974497) (lf 1532067))) (node (node (lf 86321394720901) (lf 34638307680295) (lf 8302034753247350751392) (lf 138548129792016)) (node (lf 2147663880) (lf 8523341879) (lf 62129722466349) (lf 12080472116)) (node (lf 56628003282983) (lf 1925339) (lf 17114783959) (lf 136354877866086)) (node (lf 15906349229) (lf 120960776175764) (lf 3211559) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 62125695672361) (lf 136354476007638) (lf 3293509)) (node (lf 10403111059) (lf 12416639145) (lf 1062975421309026468) (lf 12080021539)) (node (lf 6375858209) (lf 1614019) (lf 110621361574202983892762670) (lf 1835075)) (node (lf 1384489) (lf 7449747535) (lf 2072701) (lf 1384489))) (node (node (lf 4764803079) (lf 3557187603) (lf 68725718491165) (lf 3318163)) (node (lf 12147925125) (lf 12550824091) (lf 9076870068535266164902) (lf 1335403)) (node (lf 1368227) (lf 6912925767) (lf 508967238280806448) (lf 17047249022)) (node (lf 8560118009301034123400) (lf 7583965263) (lf 140204578824383) (lf 8560118009301034123400))) (node (node (lf 73735) (lf 29140413874196) (lf 69825364418639) (lf 85771570872336)) (node (lf 5838921751) (lf 16980091061) (lf 876643) (lf 11275165736)) (node (lf 99517145063557) (lf 5369282568) (lf 2023603) (lf 16913268860)) (node (lf 3288703013) (lf 1728659) (lf 3195139) (lf 3288703013))) (node (node (lf 918828891648401540) (lf 34088551858214) (lf 15504023779) (lf 92369446043676)) (node (lf 120407060603027) (lf 12819292335) (lf 139104396091621) (lf 138550545711156)) (node (lf 56628540203047) (lf 6241787981) (lf 16577650871) (lf 16108052592)) (node (lf 3288719399) (lf 52232641372183) (lf 3162411) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa523cbc33f0801 0xa42146c28d0abe 0x162c2da4295848e 0x43a3cdc2f70f33) (w 0x76a3cec1f103e6 0x16d217ec2fd0606 0xe4403f479f8a9a 0x15dc237840c80ff)) (q (w 0x12bc2a982828f43 0x1e9619f84068f47 0x71c17a817304fd 0x178c2f7860302aa) (w 0x142ed85e10bba 0x157c2b484b88f4f 0x1eae28685b28f53 0xa023d6c06b01ed))) (q (q (w 0x1ec62da87af8a9e 0xa023d9c5550805 0x1ede06f87b58476 0x10523dcc58b0b4d) (w 0x1d7a207c40f0aba 0x1eee2e684158baa 0x189a3dec47b0955 0x15342d847bf8cba)) (q (w 0x76a3e1c4010f83 0x8ac0ed47c582b2 0x1f2611d825e8f8f 0xd94303863f0c59) (w 0x63c14947cb838e 0x2dc125826c8f9b 0x1f4605b80188f9f 0xe961d283a90f85)))) (q (q (q (w 0xea60e385eb0c11 0xa42304c3db07e1 0x93c14847c38af2 0x1f562a9848a8fa7) (w 0x76a3ebc45307e1 0x1cdc00c47d983d6 0x15f425f46c78d8e 0x62414647378322)) (q (w 0xc1618281da8fb7 0x1f7609e813f0379 0x1f7e2ae856b0525 0x16da303c607038d) (w 0x3fc21c47e18a1a 0x1e7c201443987ca 0x1f962bf82928fc7 0x1f423f3c23b04b9))) (q (q (w 0x10ec2d347d1817e 0x1fae1ed84108fd3 0x96a3f6c5890b4d 0x166c2b647ef829a) (w 0x1fc62a785a68b37 0x19323f9c2a70b0d 0x1efe28d83650f7e 0x9fa3fac32706b5)) (q (w 0x19642f047f78476 0x14223fcc0050c06 0x1fee24c849d03ea 0x9ba3fec43b07e9) (w 0xcd43fd47c58f8a 0x200611d825a8fff 0x9ba401c54b0911 0x1f40454805848e))))) (q (q (q (q (w 0x17a62f585e8900f 0x15b22f5c24b0145 0x9340ed4809849a 0x20362cc81da9017) (w 0xa0a407c06f06bd 0x204e06a88118476 0x205603780cf01ed 0x17862f185e10009)) (q (w 0xd722cdc3e10b35 0xe142d145e380de 0x6544058290902f 0x91c135480b827e) (w 0x206e0c681da9033 0xc4a40ec2330121 0x1fe40e3481f8466 0x208614e88048ff3))) (q (q (w 0x9fa301c603038d 0x152c24348238aa6 0x18a63148364904b 0x1f12413c2d703b5) (w 0x1f1627485650576 0x9b2414c56504e1 0x7c4136482b8066 0x20be14e8818905b)) (q (w 0x126a418c29d0529 0x33414248338a0a 0x20de2a785b4906b 0x176e2ee85db0009) (w 0x10122eec2f71069 0x13a4406483981aa 0x20ee06880f6901b 0xd4a41ec0a501e5)))) (q (q (q (w 0x2bc07c43538642 0x210603280f8907f 0x294421c43b07e1 0x10142aa8282908b) (w 0x1272424c0d5108f 0x1bc07b484b866a 0x213e0a681a8909b 0x972428c07b0119)) (q (w 0xb3c12e47f18fe2 0x215611d8853815a 0x3e242bc33507ed 0x2941fa485980de) (w 0x1bc427485b84ba 0xf7c127856c90bb 0x2241c583ce90bf 0x13b42d1438b811e))) (q (q (w 0xb0415f856c879f 0x13d416685a4857f 0x209e16d88268583 0x1bc0d5486184da) (w 0x12741c7849a90c7 0x219e19383f690cb 0xfca434c5d50ec1 0x171c434486b87b6)) (q (w 0x97c2a9848890db 0x21c620d858690df 0x21ce00a801101d1 0x21d619f8463080d) (w 0x21de20285510955 0x16c243cc3c306bd 0x11fc25e487b8a1a 0x3a243ec56f098a)))))) (q (q (q (q (q (w 0x76a43fc009000e 0x11a420648818a52 0x91c415882e9107 0x20be20c886a9057) (w 0x22161f084670819 0x15fc07183e30825 0x22261ed8412910f 0x209a445c0e30d8d)) (q (w 0x76a446c2df0f0a 0x127a447c2d905c2 0x11ec2564891864e 0x9240b5826a9127) (w 0x1641494895839a 0x514139489780ae 0x226e1da852e9133 0x227628b85190f95))) (q (q (w 0x1f4244fc551095d 0x11fc25c47d18642 0x228e28688929143 0x1e6a452c50d0959) (w 0x152c25548a788c6 0x22ae2c585b09153 0x1302456c4ed0b49 0xbac3cc48af8672)) (q (w 0x22ce23187949163 0x12cc14948b58e9e 0x30c14948b78826 0x15bc26285869173) (w 0x22f61e183609177 0xa3a44fc89f0809 0x1faa45fc5790602 0xc9c24547eb8832)))) (q (q (q (w 0xa2c02a819a9183 0x118c3cc48c38422 0x231e19f874a918b 0x12f23ecc20b0fb1) (w 0x143445548c9809a 0x23362b4826a9197 0x9ba467c32706c1 0x15ec26048d18ad2)) (q (w 0x17a62f4800491a7 0x168a46ac5750971 0x15ec25e48d78b16 0xd8246cc47f0986) (w 0x66414948db80da 0x237e19f840491bb 0xc12470c33f0961 0x59c1374305860e))) (q (q (w 0x2396109828e91c7 0x91c14a82110525 0x20b6416826e91cf 0x23a60b882eb0519) (w 0x2262475c50d0a79 0xf0c2a148998586 0x23be017811691db 0xcfc478c47b095d)) (q (w 0xc042bc829491e7 0x12c028808891eb 0x23e602a828e91ef 0x12da47dc44b07e1) (w 0x162c2d948fd88fe 0xbc0f9816a91ff 0x1fe018807e9203 0x2402461c13f1185))))) (q (q (q (q (w 0x13a42ce4901827a 0x14b6272852c8b3b 0x12021aac32106a9 0xc7c19b4481864a) (w 0x66e09f819a866f 0x14ba0cec13f0339 0x138c283452f89ca 0x142627185088a0f)) (q (w 0x5a20b5c13d02d5 0x4f40b64169827a 0x5be09e816e82db 0x21c2418c5731061) (w 0xa6447a48718ae2 0x1f6609e87d891eb 0x13f244dc4e51135 0x4dc0c144fd89b6))) (q (q (w 0x61e09b81868307 0x9120c2c1370309 0xc6c1ec42458272 0xcbe18b832e87b3) (w 0x14721a4c3190691 0x137428f451d89ba 0x146e26e851a8a3f 0x55223ec4df08f9)) (q (w 0x4d40ab4155826a 0x20ae14e882a82af 0x202a481c0cf10e9 0x75c44a480b8afa) (w 0xe9622f83a4912b 0x1e9a44ec4dd1139 0x179c00247a7826a 0x177e2ef80048bcf)))) (q (q (q (w 0x71a002c5e50009 0x18040e345e58bfe 0x71e30281c68bff 0x912300c60f0489) (w 0x18941b242458c22 0x183e31383648c0b 0xd92308c62b06c9 0x18bc1b246258c5a)) (q (w 0xf6631a83d886cb 0x11f2313c64308f9 0x190423e462b8c8e 0x11f6322847c8c5b) (w 0x18122f2c65b0bc9 0x19742ef46058cb6 0x17fe32e85fe8bbf 0x18b2307c65d0c1d))) (q (q (w 0x19642f8462d8cba 0x17e632c85f88be3 0x180230ec6590c39 0x196431346018cb2) (w 0x18be32986508c4f 0x71a002c6530009 0x194c30841c78ca6 0x187e31f861e8c23)) (q (w 0x18ea319c63f0c65 0x18fc2f346358c7e 0x189631f86248bcf 0x17f22fac6190be9) (w 0x1cbc00c45fd8c32 0xdbe1b780188c33 0x62191c3230031 0x1a9c00c431f863e))))))) (q (q (q (q (q (q (w 0x18fe39680188c77 0x6218ac3150031 0xc9400c43218642 0xda61b48018864b) (w 0x621bac3750031 0x1c9400c46418dae 0x191639d80188c87 0x62323c73f0031)) (q (w 0x1c7400c46518e66 0x196638280188ca7 0x6232dc7290031 0x1bb400c465d8e42) (w 0x19ae33580188d4f 0xde200cc6850031 0x1aac1bc4017802e 0x3600683788d0b))) (q (q (w 0x1a12009c01306f1 0x1b0430c43798d82 0x12060a184808c33 0x18fa31dc1330c75) (w 0x1aa418a463f8d7e 0xc960a18324862b 0x11f2315c13b0c55 0x4ec316447d8276)) (q (w 0x189e09d86268c5b 0x190a320c69d0c81 0x1b2c32246438d6e 0x191e36786468c8b) (w 0x194a328c6c50ca1 0x1a9432c46538d5e 0x196e35d865a8cb3 0x1a9a342c6b30cb9)))) (q (q (q (w 0x198433546a78d42 0x6633e80188cc3 0x21ba335c80b0519 0x13ac24f46ab829a) (w 0x1bb60a6848c8daf 0x1c1611f823d0ff1 0x1c76130825d0296 0x644390c57d0979)) (q (w 0x1ca617b87b68e4b 0x23b2396c32707e5 0xd042f0472f89da 0x1cce201840707ae) (w 0x1cee230845b0c49 0x1cfe37d850d0de9 0x12e2405c15f04dd 0x1a40d6486f8322))) (q (q (w 0x1fba483c221120b 0xa4a484c8ad0a9e 0x242e2bf80e511ee 0x924486c03304d5) (w 0x152c2d14895912a 0x5f43fc490f8912 0x225413647f982ee 0x8a40ed48958492)) (q (w 0x31c2f042298462 0x244617583128463 0x1ec2489c17b1125 0xa023d8c2f7019a) (w 0x245e06389158486 0xa0248cc2991031 0x142f6491b8aaa 0x247606680f68bdb))))) (q (q (q (q (w 0xdc19b491f80de 0x2dc05f83149243 0x249603781ac9247 0x179a493c0bf07e1) (w 0x14342554929814e 0x5e4141492b88f6 0x340098646925b 0xbc42da492f8f12)) (q (w 0x24ce06580f69263 0x4d409d84890d69 0x8c60688230926b 0xa023fec0a50ff9) (w 0x13b42434937819a 0xc7439187391273 0x162c456493b862e 0x24fe30982d2927b))) (q (q (w 0x250618983010bb1 0xfd41c88031066d 0x168a4a1c0bd022e 0x9042ab494589c2) (w 0x25262c785a6928f 0x15dc2e0494b8592 0x9c42b58942929b 0x12b24a7c1171202)) (q (w 0x222a288c51102ee 0x80c2d9488b81ca 0x179430549518402 0x942464953844a) (w 0x18c63028630804b 0x255612082ef04fd 0x255e123829904d9 0x256618c83170bc5)))) (q (q (q (w 0x19124adc4df0911 0x1e524aec0e501c6 0x7fc142495f8b92 0x136c4a249618402) (w 0x4dc09a81a8928b 0xdf441285a292c7 0x1bc4b1496589f2 0x2ce2f680b292c7)) (q (w 0x12222f6c043095d 0xe9c255496788f6 0xb7434b49698742 0xb7c4ab496b85be) (w 0x17b602085ec92db 0x6a24b7c47b090d 0x53c012497180de 0xa6416f8818804b))) (q (q (w 0xe0c1c3848c92e7 0xa5614c829492eb 0x16c24bbc299051d 0x1e3a4bcc4e109ba) (w 0x1e324bdc5c30b9e 0x17b24afc97b12be 0xf6c1fa497b88f6 0x256e26d895a92fb)) (q (w 0x25fe27d81e10b49 0x2ca412c8250b49 0xdc18f4981812a 0x13ec401897e9307) (w 0x26160ca829692ff 0x6a24c3c0a504e1 0x4c32149898046 0x6b24c5c00d002e)))))) (q (q (q (q (q (w 0xa0a4c6c14f00c6 0x15fc14a498f8346 0x264e05f86449323 0x22324cac1710355) (w 0xfd2446c2df0d96 0x260a4cbc3db017a 0x115c2074983827a 0x193c28d49998186)) (q (w 0x136c26f84869337 0x267e2c985b2933b 0x146a4d0c0cd0505 0x230c20b49a38cae) (w 0x65425c48c38b82 0x4c32949a58a4a 0x269e3a48017001a 0xd824d4c5c90e95))) (q (q (w 0x26b619389ab80de 0x10424d7c5610b81 0x105a4d8c57f1116 0x33407949b387b6) (w 0x26de196835c936b 0x255a4dcc47b0915 0x6a24ddc2dd017a 0x16bc48949bd82f6)) (q (w 0xe3419b4913850a 0x2dc4dfc3f107e6 0x15c07349c18012 0x24ba4e1c411081a) (w 0xfc2497c789002e 0x3da4e2c3db0836 0x2fc41049c78242 0x50409e826a9043)))) (q (q (q (w 0x272e2b2826e9393 0x155a4e6c6230691 0x2fc00c427984f2 0xb744e449cf817a) (w 0x11c4206467d8cfa 0x273e05b89ce93a3 0x12f425b82130335 0x120627384808337)) (q (w 0x9b24e9c17b0bb9 0x5ec0d3490d921a 0x224c0d0853c93ab 0x1f408b48938912) (w 0x276619389b893af 0x224e23d850d1125 0xa0a4edc3af0a5d 0x9c24eec1370272))) (q (q (w 0x13e424349df817a 0xce420649e18652 0x27961c7833693c7 0x179c11881810505) (w 0x12aa4f3c6070c06 0x121a4f4c39f0736 0x155a4f5c317063a 0x193428e49ed8472)) (q (w 0xc6418b835a93df 0x23c014808c93e3 0x27ce2a685a68053 0xa324fac5ad10d9) (w 0x13c04149f78186 0x27ee276853c93f3 0x1fa246ec57d11b9 0x1341aa47e98586))))) (q (q (q (q (w 0x27f6208841308d2 0xd52464c04b1191 0x27fe20984110766 0x2806287833d0955) (w 0x280e01b849502d5 0x2816137882d02d5 0x126a503c3dd07e9 0x235a504c50302ca)) (q (w 0x11fc24c4a0b89da 0x8544724a0d898a 0x2fc05b864091cb 0x28460cc887c941f) (w 0x91c2b988f91061 0x23e602a819c9063 0x17a2509c5130b61 0xd9439980c901a6))) (q (q (w 0xe941d54a158c52 0xeae289833b074b 0x22f250bc4190c11 0xbec3ec48bd80d6) (w 0x1ac43c4a199032 0x286e072888890f3 0x287618d83191071 0x174439e858b0e71)) (q (w 0x11fc2b64a1f8b96 0x288e20d84109443 0xd61f7803507e1 0x9cc136824b1305) (w 0x289605680f29307 0xb74513c98307e9 0x287438d4a29817a 0xc6c50f85569457)))) (q (q (q (w 0x10645154a1f863a 0x28b641c871a9457 0x11da517c58b0aad 0xc642024a31877a) (w 0x3418a4a338636 0x5344dc4a35802e 0xc5c18c835c946f 0x28ee2bd84129473)) (q (w 0x28f60b082a504e5 0x104a51fc4530b55 0x288a520c4110766 0xa9c1364a238ae2) (w 0x291611d89369487 0xe361f8838d07e5 0x12aa516c3db1459 0xbdc5224a478a16))) (q (q (w 0x292e1ed840c9493 0x293620680570821 0x103a21ac4350205 0x106c5264a4f869a) (w 0x126a528c57107b6 0x1542094a5389fe 0xc6c18c840094ab 0x296611c856c94af)) (q (w 0xfc252dc3bd13e1 0xf2423b4a5d889a 0x28ae51587028793 0x28d639580131469) (w 0x23ea52fc47f0939 0x28ac18d8319145a 0xd2c3934a2d8e06 0x14cc39e84ab0f42)))))))) (q (q (q (q (q (q (q (w 0xc7418c85a90f72 0x1e841618a3c8f43 0xe3421d8443146a 0x1b544f883db07e2) (w 0x28744ac893b0e36 0x28ac3818a2d0e72 0x23a3d0c5d70e62 0x4c411981b700a2)) (q (w 0x19a40b08a5b054a 0x256402d806b0daa 0x1462cf893b1472 0x248c02885d10e71) (w 0x1462eb87310f42 0x1bac381823b143d 0xc6c517405180a2 0xf0c2a04669863a))) (q (q (w 0x1e860fb85088e07 0x12aa491c4cd0b0d 0x27c6286831d0632 0x1032028c0510e3d) (w 0xf842084a1f86aa 0x28b62bf82969457 0xa42517c2070a39 0x112c1f74a358ad6)) (q (w 0x296e0c88292947b 0x61a530c36b08e1 0x7cc0b44a638bf2 0xf9407f80a294cb) (w 0xa6c0b088048147 0x299e1f5849c87cb 0x442534c7b30505 0x83c297411180fa)))) (q (q (q (w 0x584124826a841f 0x1f1e11387c694d7 0x12da536c57d051d 0x68c1ae4a6f8aea) (w 0xd920d1c8f3067e 0x2022538c3870846 0xbd43e548098afa 0xdc0b44a7385de)) (q (w 0x12bc103818294eb 0x11fc3924a778956 0x168c1c1835a94f3 0x17aa53dc4f30782) (w 0xa0253ec3df016e 0x2a0606a8a7f8f66 0x29c2541c1251449 0x9742d280230bd2))) (q (q (w 0x972542c25b0b4e 0xb342d347058e0a 0x29e62638a78950f 0x17c4070892d02a9) (w 0x2a2630386030bce 0x14b2545c1e70b51 0x96a10bc2170776 0xa0a545c2cd1516)) (q (w 0xcfc2574a8d81aa 0x2a462768934951f 0x2a3e09d8137151d 0x1ae2548ca910d69) (w 0x2a4436148a5914a 0x133c45286c29523 0x4dc4b1869b098e 0x2fc40548a58276))))) (q (q (q (q (w 0x239c3e2826c9017 0xa6c12380e3016e 0x3943e647c58afe 0x202c3e2863b0f9b) (w 0x2a3c356857f0ada 0xa6c26586b90902 0xf4c276869b0d86 0x155c35a8963126a)) (q (w 0x4cc09c858b114a 0xa3a240c2470276 0x9bc41681b1060a 0x15e412386bd0266) (w 0x63c45f41b18536 0xa6c0d880b70c76 0x1f1624086cd048e 0x229645f805511e9))) (q (q (w 0x1fb42b64935848e 0x5ac1fa848f0876 0x9bc41682c31406 0x18ec05b83df04da) (w 0x1b342bc8247126a 0x123e14c87c50902 0x6c43e2c9630d35 0x1204366848f017e)) (q (w 0x1b242e886b08363 0x174436441b18362 0x12b428686cc8903 0x1b26405863a891f) (w 0x91c149818f016e 0xac0de47ed8536 0x9a450c402b82be 0x18ec02481bd037e)))) (q (q (q (w 0x6c435e828b0056 0x243a015c0990536 0x154364428b89da 0x1fb404c802b051e) (w 0x1ab2015c29b048e 0x15f435c857f151e 0x23041fa402b8056 0x18ec0af81b88d93)) (q (w 0x239c14780e30416 0xa6c3e681b10312 0x202a0d8c2470afe 0x21823f6c29b048e) (w 0xa6c12386bd0266 0x2a3c35c402b8056 0x6c453686ad0267 0xa6c01582ff0312))) (q (q (w 0x654450402b848e 0x65417f828e8363 0x1f0420148618afa 0xae01587c48f83) (w 0x18ea450c56b04dd 0x18ee0068013002e 0xac35180cd13b9 0x4e409b8a8c8057)) (q (w 0x239e1c2835a9183 0x24d62e08563082d 0x1a8a4eec45710f5 0xb5c53546a39182) (w 0x4a407c48c1854a 0x12e41da83529407 0xfc422686b09433 0x29ac20e86b094d7)))))) (q (q (q (q (q (w 0x97c05280ad0cf6 0x1a7c2ab83d3026a 0x29ae09c813b0056 0x1af422884470c75) (w 0x6fc184828c8c77 0xd741a9805b00ae 0x12e419c8327076a 0x64423f8a7907ea)) (q (w 0x2a3650c87248d7b 0x4d435e86c90d69 0x131c54846bd8276 0x1cb424546c98996) (w 0x1ad609d81350d6a 0x11fc53c83b50971 0x113431d841f0d6a 0x1ae40c886c90d7a))) (q (q (w 0xfe44b18a8f0d36 0x29409d855707a6 0x29ac12f80ad0cf6 0xac34f81350272) (w 0x18ec2be81328c77 0x4cc14f87c48267 0x172c35841338d46 0x4cc2c5863b8d9a)) (q (w 0x1a8e06a8a688267 0x161a35ac24d051d 0x141a35ec5730546 0x97a364c39503f2) (w 0xac34f81350272 0x4e62b183f4826b 0x12022b1c0a510cd 0x15f40d841338266)))) (q (q (q (w 0x4ce09986b08363 0x4cc35682ab10e1 0x123a240c9630d36 0x120426686b90b8e) (w 0x4ec09b89630d36 0x23ea09bc5d30d86 0xcda09dc3db0832 0x113430444818722)) (q (w 0x1ab420c86b0891f 0x175c358469b8266 0x1ac452e85d88d63 0x1ab41ed85ad0d36) (w 0x294056867b0266 0x4dc015869f026a 0x294056867b0fae 0xac34f83db026a))) (q (q (w 0x18ec34d81330d5a 0x4ce18e847c8057 0x18aa09ac31d0c4d 0xc743164137863a) (w 0x189e14e883088fb 0x286a315c3db1445 0x15fc3e6462d8afe 0x19ee26d8a708c77)) (q (w 0x25fa34dc57d116d 0x15dc461469f83be 0xeae22f83aa8d5b 0x12ee25d855b097d) (w 0x259225fc3df1381 0xefc1d546b186fe 0x1ae60ac89728757 0x1b0e01580ab1251))))) (q (q (q (q (w 0x97a364c6c9022d 0x1740d446cd82a6 0x324202417d82fa 0x12b2396c33f07ae) (w 0x80610182011046 0x125601b8495066d 0x11ec3e2c33f0955 0x1f5e06a80f48f9b)) (q (w 0x100a411c7671315 0x175c3b048318192 0xca4277848690cf 0x81c28f48b78aa2) (w 0x24a60ef81569187 0x1dfa4b1c4ed12cd 0xbdc3f1472f8e5e 0x22b206fc0df08c6))) (q (q (w 0x12323f1c4ed1006 0x1394440480389da 0x1982440c5750982 0x19cc009800d002e) (w 0x7fc10385408cc3 0x25fe2a68a1292cb 0xf624c5c4191479 0x16420743d98852)) (q (w 0x134207442980aa 0x13c43e549c18092 0xac2458489070a 0x164422c85b09427) (w 0x33c23187c09437 0x33c22d84029447 0x29ae3d785b2947b 0xac22c845f0f95)))) (q (q (q (w 0x2276015889c94e3 0x1fe238ec02b0e39 0xac2ed47f98056 0x1601580048bb7) (w 0x17a22efc02b0bbd 0xac2f045e98056 0x179e01585e68bc3 0xea2303c02b0c0d)) (q (w 0xac30143a98056 0x179601585e48c07 0x71a2ffc02b0bfd 0xac39941c78056) (w 0x1f2e01587ca8e67 0x2ca4a9c02b12a5 0xac4c040b38056 0x8c601582309303))) (q (q (w 0x28524f3c02b13cd 0xac5394a158056 0x1c16015870494e7 0x2a22542c02b1509) (w 0x2d4320402b8056 0x2a3e26886bc9513 0x1af42c3856f0e19 0x179c2fd81849523)) (q (w 0x2a5621684709527 0x60a54bc5e70c0d 0xd0c2574a998bf6 0x2a763d482929537) (w 0x11fc0c884c70971 0x2a862f385f2953f 0x17e40c14aa382aa 0x4c34241838c06))))))) (q (q (q (q (q (q (w 0x2a963ac8017001a 0x12b2553c5e906c9 0x1042554c2830aa6 0x2aae1f1857f01c6) (w 0x6e2556c14d04bd 0x45a557c1bf005a 0x206a0fcc1f903ee 0x18dc220481b827e)) (q (w 0x8c5514ab18c0a 0x1c02551c25b04ba 0x169c2a7858b04ba 0x16c41ce853a9567) (w 0xa6c40c4ab58a26 0x2ade18285c09033 0x1eaa52dc57d14b5 0x5c445747ab8b16))) (q (q (w 0x118c0678402915f 0x2aee0a681ac9573 0x1e2255ec1910981 0x15f454f4abf8602) (w 0x19cc11b877e9583 0x2b1602683529587 0x1f22437c57d10dd 0x130c25c4ac7814a)) (q (w 0x2b2e03787d69593 0x8cc11a872f0cc1 0xddc1b9836d0436 0x2b362af890c8e5f) (w 0x20d2567c14d1045 0x1a45614ad182f6 0x2b560bd81aa95a7 0x16cc3cc845d1139)))) (q (q (q (w 0x22460a2889095af 0x139c27181ad06c2 0x2b6e09380f695b3 0x86c24f81451209) (w 0x8dc33084e709c6 0x24161b6837706e6 0x106431688870c31 0xce419f8711134e)) (q (w 0xdb40d5835d02f6 0x1d64036837706e6 0x86c4828327066a 0xdcc11b86610dc2) (w 0x1c4211bc36d06ee 0x18660b8817b051e 0x2a92482c06f0dc1 0xdb426a8add8baa))) (q (q (w 0x126c251837706e6 0x86c48281ad028a 0x1d9c11b84e709c6 0xf6c50f42378dc2) (w 0x1c4250fc57114a2 0x13d43e549d593aa 0x2b860bd881095bf 0x5ec3514ae381aa)) (q (w 0xdcc2e58aa495cb 0x1862573c37706da 0x1c4230cc57f048e 0x53437c861915aa) (w 0x86c48281ad0356 0xddc4d386e10612 0x186611b836d06e6 0x1c440a682990df1))))) (q (q (q (q (w 0x86c4828ad5035a 0x2492482c2370dc2 0x241430c4ae9829a 0x8dc10d8ae88c33) (w 0x1a40d549058dc2 0x13b45694ae982f6 0x8dc10d8967035a 0x12140d14ad38dc2)) (q (w 0x162c13582c30b4a 0x23e414741a3828a 0x1e1247cc247052a 0x91c0a281a312e6) (w 0x25cc566816a8347 0x68c5698785111a 0xc240ea81cf11f2 0x1e2430c84830946))) (q (q (w 0x68e370823715ce 0x5ec57280d51225 0x1e2437081a30e22 0x68e11b861915ce) (w 0x5c414680c310e9 0x1e24184821b034e 0x8dc0a6861915ce 0x27540d186f90dc2)) (q (w 0x86c0d186f9029a 0x2b0a0d1c6e1046e 0x1c44574817b1146 0x68c48286f90532) (w 0x1b8411b8ae70f12 0x15fc2b641a38436 0x69e27384e907b6 0x86c38141d5848e)))) (q (q (q (w 0xddc1b982330cc2 0x8d43bf850d06da 0x68e57387890346 0x2b7211bc43b0ac5) (w 0x158e1b9836d06ee 0x19ca30cc3390975 0xd7c370806b0466 0x218c3704703901e)) (q (w 0x12e40b8819110eb 0x23e627384e50afa 0xaa482c1710bb9 0x21d2015c0a905de) (w 0xd720d9c1710366 0x135c03781ad1122 0x3dc035866090eb 0xdcc1b681230262))) (q (q (w 0x1bc56c489186ee 0x19841e187029227 0xddc1b9836d0466 0x139c271887492e7) (w 0xce44b988758dc2 0x139c272821b0982 0x15f42b185490efe 0x86c0d981a30ee6)) (q (w 0x51c0a5802a8367 0x1be43db87d70476 0x15ec3c4826b0e92 0xce426088810abe) (w 0x5cc0d6814510ea 0x218c037848302e2 0x73c10d86e109ae 0x13640ec86c109ca)))))) (q (q (q (q (q (w 0xc3c186872b09ce 0x1c440d187730a92 0x2a92015c5630366 0x208c39787850ba2) (w 0xdcc1bb802b098e 0xae0d1877306da 0x9ac3a488130df1 0x6bc2af857b0e22)) (q (w 0x12ec25b872502e2 0x1dfc1e187030672 0x139411982350cc2 0xac187830d09ce) (w 0xdcc1bb81a30ee6 0x2b3c37c41b386da 0x5143d4826b0936 0x1bc0d581ad02e2))) (q (q (w 0x139410d81b30dc2 0xc3c18684e709c6 0x1dcc1b6837306ee 0x1262015c02b0346) (w 0x135a0d1c49b14ea 0xcd424f41b38906 0x152606c840286ef 0x198627384e510dd)) (q (w 0x354381c91b1071 0x204e1ed898a8e5f 0x21be22583db0069 0x139c272857d1579) (w 0x13a423585c092e7 0x91c147498b89ca 0x7940f4848893ab 0x8f411f87f8957b)))) (q (q (q (w 0xd1c070889e9587 0x2b362f88602913f 0x27da567c55f04d5 0x16452a49f785d6) (w 0x29561d4865680b3 0x2b4e276814d12cd 0x17ea56cc58b0b49 0x24aa572ca770bce)) (q (w 0xcdc1f74ae7867e 0x53c196848a95d3 0x13c427787ca829f 0x2bae1e0854289df) (w 0x97c3768237121d 0xd5211bc14d09da 0x31c0794aed80a6 0x1bc19c835e95df))) (q (q (w 0x19842be86e1096e 0x2a9a330c4e709ca 0x8f412d4af18152 0x25564aa895295e7) (w 0x1dfe3bf85d70eb1 0x100257ac69f152d 0xcfc57bc3d508b2 0x18c631883c495f3)) (q (w 0x9440d988f90559 0x6ce2b1877f0a62 0x1be44dd879b0e21 0x1e6417583130366) (w 0x1a4416181230056 0x162c2d188ad0216 0x1d642e8878509da 0x108c55841b38efe))))) (q (q (q (q (w 0x150c35881b311f3 0x42c55a872b09b2 0x162c27685a3115a 0x1dfc3ac85d10f0a) (w 0x1c4426b86608367 0x14c42d885370f36 0x17443c2858b0906 0x1dfc0d985630eb2)) (q (w 0x1cac26c8ab08cc3 0x9fc4dd871095f7 0x1bb40d085530df2 0x2bec1c189751272) (w 0x1a4455a853b0b5e 0x168c21188ad0216 0x17443c2858b09da 0x23fa13fc77f0eb2))) (q (q (w 0x1ac429b87cb0562 0x87c330842304fe 0x1cac26c81b3043a 0x13b42d18ab5115a) (w 0x1d642e887850b16 0x1dca0d9c6e10efe 0x1e1427681b31126 0x1b843bf87590ba2)) (q (w 0x1143cd81868367 0x126c2ff88750bee 0x1bc0d6814503ca 0x14cc2d282b110c6) (w 0x1e642d885151226 0x14c427384e309b2 0x1d642e887850b16 0x1d9c370877f0ac6)))) (q (q (q (w 0x90c2ab427f8366 0x18941b285e90266 0x1f5c22c83fb0046 0x15f42bd87110e92) (w 0x21d419c80450982 0x5c40d681450936 0xe74431806f0782 0x13943b9827f1226)) (q (w 0x1cac27384e309b2 0x17443c2858b0a62 0x1b843bf85630eb2 0x1eaa13fc1b30ece) (w 0x9fc330c87b023e 0x1d642e887850b16 0xe84407427f8efe 0x1ee4083869090eb))) (q (q (w 0x2941fa843b089a 0x15ec38887490fae 0x5c4260855d0afa 0xc9c24f81450352) (w 0x1bc40783610672 0x139c27184e50ee6 0x1d9c3ac85d10f0a 0x17443c2858b0cc2)) (q (w 0x1dfc37081b30eb2 0x42c1bf88f88367 0x16c455a85a30b4a 0x9fc0d985370a72) (w 0x1e142c5872b09b2 0x6ce3bf87590ba2 0x9fe1ce85130a81 0x13b429989130ecd))))))))) (q (q (q (q (q (q (q (q (w 0x9644c044e38efe 0x6b40208023021a 0x218c03780f701f2 0x16c427185a30b4a) (w 0x17443c2858b0e56 0x2b40ab46618dc2 0x1bc07c81ad0046 0x108c33d8ab10bea)) (q (w 0x1f2a0abc72b09b2 0x1cac26c85f588ba 0x23e4102886291f3 0x23fc0ab87b90562) (w 0x13b427a84f309c6 0x198413f85d10f0a 0x1dfc37087590366 0xb2416887ca82af))) (q (q (w 0x108c28a837f1562 0x168c2d2853d0a86 0x1364330827f02ae 0x17443c2858b0e56) (w 0x55e0d9877f0eb2 0x1ee421182f10f95 0x87c10e872b09b2 0x14d42d888ff09e6)) (q (w 0x17443c2858b02ae 0x6ce3bf86e10eb2 0x13640d982b10be9 0x13cc10f821d0e56) (w 0x14d447f858b0b62 0x1d642e8878502ae 0x16c443a86e10efe 0x1e142c585350a72)))) (q (q (q (w 0x55c3bf87590ba2 0x95411b41b38dc2 0x27b40d342378d56 0x1d2420c8237026a) (w 0xb4c12882ad147a 0x180c2d18425087a 0x169415885e50c26 0x158c2e887850b16)) (q (w 0x69e26c86e10efe 0x69c31283831355 0xac429b83130c0e 0x1e6443d85b105d6) (w 0x874015872b09b2 0x8843398131043e 0x169416185a3156a 0x1dfc2e887850b16))) (q (q (w 0xb2455841a78dc2 0x1cac26c82378f96 0xe0c1bf89aa84ff 0x16940d3842304fe) (w 0x87c0d98ab50b46 0x1e142c58157043a 0x1d643bf86e10ba2 0x69e10281aa82af)) (q (w 0x6ce30181790bc1 0x1e22156c5771315 0x1d640ab82d38b96 0x163421185a282af) (w 0x32406985e889c7 0x163c16385a48a6b 0x1e142e887588ac7 0x184e28a86028beb))))) (q (q (q (q (w 0xd4a330c1e10f95 0x6444b9828d00ae 0x232c169467386e6 0x55c14f86730ee6) (w 0xfe43bf85f50eb2 0x183c45b87668ce7 0x61425d85f7098e 0x139443d897f0ee6)) (q (w 0x67c3bf872b09b2 0x1b862a6817102ae 0x1e2444087a50ee5 0x11419c83d50dc2) (w 0x101c2018171040a 0x19cc38880d514d2 0x76436081cf05d6 0x1e6455f41cf89ce))) (q (q (w 0x7660e785f50ce6 0x73c0ec8a810e21 0xc4c0618890839f 0x22b4161829f051a) (w 0x1dcc0c88a9f0ece 0x55c01584e510f6 0x262c3c4858b0efe 0x1d243ac857f05d6)) (q (w 0xb4a015c5f5039e 0x7662fa87590f32 0x1e6c2fa402b8056 0xab43c4802b0e22) (w 0x73c3a4875905d6 0x30c52c82808057 0x139c27483db0fd6 0xae01581d8839f)))) (q (q (q (w 0x7662a081e30a75 0x139e1bf83870a75 0x211a274c3410bc1 0x19ce06a803f007a) (w 0x3ca360c5ff0bed 0xaa370c0a5019e 0x1d243ac82d308c6 0x168c1bf853a8e93)) (q (w 0x15ec3b9478589e6 0xbdc43ac7ab039e 0xac22b81d50e22 0x1d243ac877f0bea) (w 0x7560ea87489123 0xbac0ea81cf0e21 0x22443c48577055a 0x1d243ac802b08ae))) (q (q (w 0x7563608184839f 0x17d42d3884504b9 0xbc43c287ca855b 0x1cac26c85af05f2) (w 0x11942fa858b0efe 0x168a360c02b08ba 0x13b44568a7b04fe 0x14543b98a9f0ece)) (q (w 0x117436085b30f56 0x15fc206833908ca 0xac22b815709ca 0x10642fa858b0efe) (w 0xf4213fc3db0eb2 0x15043058223010a 0xdb417a85af0bca 0x67c29884d906e6)))))) (q (q (q (q (q (w 0xef43bf802b02ae 0x1134097847710ea 0xab416382cf0d22 0xb0413f87110476) (w 0x115c2c5841907b6 0x1d643bf85f50056 0xb4c0e786f90e92 0x2ec42b402b8eb2)) (q (w 0x55e0b88284810b 0x12b20e7c031022d 0x143443d827f8a96 0xb4e0c0889e855b) (w 0xdb610282090959 0xdce1d3839d0a81 0x14d42f483470809 0x109e213855687a3))) (q (q (w 0x61a26cc3a31155 0x13960d481ad03fe 0x6aa2fac0450351 0x1dea348c1a91252) (w 0x1b06149857d0af2 0x71e16a81c70c29 0x181a122c5e70489 0x12942ab46158482)) (q (w 0x1be65318602894b 0xab615688e90fc1 0x76a388c1990979 0xa4c17d82ff027e) (w 0x2622395c02b0522 0x8c0d64749803a 0x137c2ab4023803a 0x17dc272475989c2)))) (q (q (q (w 0x136c46b87828ecf 0x1dfe2c989308ee7 0x1e9a3c4c1e30359 0x1e9e0a6823b028e) (w 0x21162c982b10b69 0x8740d582070a7d 0x4ce31281328a7f 0x180a42bc579052d)) (q (w 0x2bca43ac21f043a 0x17f40c34891858e 0x227e19d833f06ca 0x6a22fac03f0be9) (w 0x17d420280410076 0xbe0178a648077 0x170c2fac5d10ec1 0x11fc2908ac891d3))) (q (q (w 0x1841ae48f98aea 0x187c2f940618682 0x36606c89149227 0x76a17ec02b05f9) (w 0xac3ff41db8056 0x19ae015866a8fff 0x209a3fdc02b0ff5 0xac44748278056)) (q (w 0x1f6601587d8911f 0x32182c02b0609 0xac114400d8056 0x4e01580128453) (w 0x1f1a00bc02b002d 0xac55b47c78056 0xae015881a922b 0x1b3c36288f90d75))))) (q (q (q (q (w 0x251a40dc13f0d6e 0x86c18948f98b1e 0x24c600686a69253 0x226648788990b51) (w 0x251e103820511fd 0x1f2a49fc5e5127d 0x7e4283497385da 0x7e608b85ab072a)) (q (w 0xe562e585c90eb5 0x24fa283c4ed1131 0x4c49848998b1e 0x140c24d4931802e) (w 0x19024c0c4cf02ba 0x29da4c4c00d002e 0x153c12d498b8bda 0x29662638a5e93db))) (q (q (w 0x101252fc9ed0b4d 0x4f41374a638682 0x3845314a658282 0x29660b08a5894c7) (w 0x21ce09f88730525 0x33c540c12501e5 0x20660b08818956f 0x29de2fb847b14ed)) (q (w 0x3400b80130031 0x2b2606188f4957f 0x1d4a215c58d0855 0x2622579c75514f2) (w 0xbec0ed49898026 0x2bee102818485f7 0x1d7a57ec19114d9 0xbea4b6c70912da)))) (q (q (q (w 0x14542d942fb85fe 0x2c061bf836095ff 0x15f453c889b153d 0x2c0e23c84c0953f) (w 0x14f2582c1e704b5 0x296c35d4b078a2a 0xdfc1ad4b098282 0x286650c84bc86ff)) (q (w 0x226c25c4b0b899a 0x91c416872a961b 0x2c460f4893e961f 0xa3c589c2eb1189) (w 0x2c5e17d87da962b 0x76c1178ac5037d 0x1c9410a889b076a 0x15a414684cd0f52))) (q (q (w 0x8be2b98293049a 0x12e2419c15d1065 0x35407945258a4a 0x2c6602586c6958b) (w 0xc4a454c50d1151 0xe3c2844b1b8256 0x25445834b1d8936 0x248e2b78922960f)) (q (w 0x76a58fc54f0b65 0x9b4139824902b2 0x2b7e2798ade9643 0x3d2591c2070b65) (w 0x142c25d4b2580be 0x2ca62938352964f 0x1ea2585c1911615 0x64452d828d0b76))))))) (q (q (q (q (q (q (w 0x2cb644b83209657 0x1ad2597c4cd1655 0x2c2a184c7c70612 0x4fc0dc46b58ae6) (w 0x60454b4b0b827a 0x2c9e19c8b269663 0x21da566cacd02a9 0x1e9a599c0d3068e)) (q (w 0x14c1a947a78296 0x2cd62f0887480a7 0x6fa59bc2130519 0x6e23eec7dd0f8e) (w 0x58441987c70056 0x12f2015c47f1182 0xbec5364833961a 0xa9412381910d72))) (q (q (w 0x2a762be8a9c8d73 0x3da586c171164d 0x51c12d405d80ba 0x21be20c886e964f) (w 0x28f24d2c57d1349 0x15e448a4a3d87aa 0x287e20d8a1e922b 0x2cba439c14110e5)) (q (w 0x27245904b2f8546 0xc2618783089643 0x13ba56fc4db15bd 0x131c01544ef89b6) (w 0x8060bf82008057 0x284a44fc341113d 0x1c4f24a1392b6 0x15ac1fa8497144e)))) (q (q (q (w 0x114c13685650b56 0xb9e17380bd04e6 0x227a015c2a50055 0x1ac07c43198632) (w 0x15642b28296892f 0x27960f4853c913f 0x97a28fca550a3d 0x1fc08b4a558296)) (q (w 0x1b3c29088d480ff 0x2a7a46ac13f0286 0x8fc12f4b39842a 0x2cf606984029677) (w 0x76a59fc03307ed 0x52c2724b41832a 0x1dc05d81169687 0x2d1e03780f4968b))) (q (q (w 0x174436d8b49819e 0x2cbc584822e9697 0x8be0c884a30546 0x133435a80570e49) (w 0x2c2610781ba8d6b 0x2a32105c20b03b5 0x2afa546c1910afa 0x2afe2298445089e)) (q (w 0x1c940a283b51611 0x8e42b487a904be 0xe145384b098322 0x20dc57f848b0912) (w 0x94e2a7855304a6 0x2c24546c8c91519 0x1c92584c57d0ad2 0x2b025a6c3250642))))) (q (q (q (q (w 0x8f41294b399672 0x181a129c26104be 0x1f52165c2c50596 0x54e0a986cd065a) (w 0xf54366c8b70c51 0x23a23eac4030e66 0x2bcc3ab875b04a6 0xbac17d833903ba)) (q (w 0xb0c2aa8313080a 0x6dc0a2826104be 0x28cc091805b0612 0x33c14f80f301ea) (w 0x17440c8857d0946 0x94e26585d10de2 0x16c58488b901e9 0x173c2e18309037e))) (q (q (w 0x1bc414f81910afa 0x21cc12985d107f2 0x2d2c1fc857d053e 0x21ce2e8870884a7) (w 0x8f412e425384a6 0x13042b48a6c916f 0x1e7c19c850b05d6 0x15f420184070f82)) (q (w 0x1cba579c4631173 0x354535850b0c32 0x17fa0abc0d502ae 0x2a4c2fb83d70eb2) (w 0x19cc0f282b1030a 0x1f5c3f38205003e 0x8ec3e487b70506 0x61606a827500a2)))) (q (q (q (w 0x1a9a2ffcb0d0f81 0x170c3804619816a 0x1f244c781849613 0x2c224c7c0d50476) (w 0x128c3eb898f01be 0x14ac260425384a6 0x4c00b831e931f 0xde619a833106f2)) (q (w 0x28e651c80ed1465 0x1f0439983a31335 0x15c146499b880e 0x2bce0678af29613) (w 0x26b25a5c191053e 0xf5431483f50782 0x33c201873307a6 0x1d9a4d6c3ab08c6))) (q (q (w 0x26b436d47678bbe 0x1a243ad84531696 0x294384871f0eae 0x174412980af015a) (w 0x186c19742538b9e 0x2d2e1be835c935b 0x1bc202ec0d300b9 0x94e1298b4f8ba2)) (q (w 0x1f0420182090f3d 0x5e4059479f9336 0x23a406f82529337 0x10e621c801684a7) (w 0x2d4622c83d50805 0x150c2a084f70c25 0x13de31488750782 0x3762f080dd0e65)))))) (q (q (q (q (q (w 0x24b22a4c3d70a91 0xea44d140e181c2 0x15742b5828e8c27 0x24b62a8840090eb) (w 0x268e152815904d5 0x1bb25a9c1ff12a5 0x49437046ed864e 0x2d56091883c8dc3)) (q (w 0x21223d6c1290f59 0x2d660bd8b57867e 0x14ac0cb834f0981 0x28041ea8aa6869f) (w 0x302553c8df0e5a 0x49407b4b5b8132 0x21ec2a6879696bb 0x2d7e27584988f2f))) (q (q (w 0x2aa25b0c19914d9 0x37c4b64aa982f6 0x2aa62868aa896c7 0x28fa5b2c50d1445) (w 0x45c36489011052 0x1b2617380bd0622 0x20a611c80c30f85 0x35e39980d701b9)) (q (w 0x14d206ec45303f1 0x87c3e541f980c6 0x18e031883e8e67 0x240628783450f79) (w 0x1b2617184530d91 0x146a51fc9790f0d 0x13525b3c5b10412 0x51424f84a108fe)))) (q (q (q (w 0x150c0d6832709d6 0x1b6110806d11b6 0x54a46dc5db0c35 0xcec3ea40b18162) (w 0x13743e687708fab 0x183c10389ee96d3 0x1f365b487cd11e6 0xd7c1ad8021065d)) (q (w 0x23ce2b084c08043 0x27be05780a90bd1 0x2da62a883fb0955 0x23a25b5c33f0bc5) (w 0x173c3aa875b16ca 0x3545544b6d8ba2 0x246e48d88de9553 0x20c24dbc065136d))) (q (q (w 0x1cb4572483187ae 0x27c43984ae5867e 0x21dc13e84b093e3 0x21dc2d7840696df) (w 0x21025b8c0d50e5e 0x17dc2fd85df0d86 0x2dd60678b5c96e7 0x2944b64b7780de)) (q (w 0x1b2434480df156e 0x167c2e788e904a6 0x37c47446c996da 0x1b2412986b90e12) (w 0x101a35cc6b316da 0x94c5b646c98faa 0x1ae62e886b88fab 0x179a5bccb770d05))))) (q (q (q (q (w 0x61a420c6c31082 0x15f44ea4187840e 0x181a4eac1910536 0x167c5b14b7b9082) (w 0x21625b1c7d511d2 0x2f43448b7d824a 0x1f5436d8b63014a 0x2db401582528fab)) (q (w 0x17443ea86b30d72 0x1ae606780f48057 0x182a1bbc16706ed 0xe3449047d58bca) (w 0x164c17785b49243 0x2db61da852c96c7 0x2dfe3c385cb0ead 0x1faa5c0c29b0371))) (q (q (w 0x2fc4714b8388d6 0x2e1e2bf87ea970b 0x2e2626f84dd0955 0x2e2e1ed84190819) (w 0x12b251aca350821 0x23f226fc4df09ba 0x47c4bc48fd8a46 0x2e3614f86df109a)) (q (w 0x30c5c684dd11fd 0x2e363c1857f0fd6 0x2ec09781cf07ed 0x249c37b82cf0d1e) (w 0x394205863f0586 0x16cc1758a350876 0x138426d85a50ee6 0x2aac3c1857f09ba)))) (q (q (q (w 0x73e2bf8b8b171a 0x102e08f812101e5 0x1d1c5bf8419039d 0x21bc31f41cf8e1e) (w 0x1d1c5c380e501c6 0x25e20e7c1cf0e1e 0x1d5c5bf81cf08ae 0x6ce0b981b2839f)) (q (w 0x13864f4839d1259 0x148c204889706a5 0x1dce25c84bd0526 0x2bc0d982310505) (w 0x1c12496c23b0152 0xa7c3ed49798596 0x5040a1856c93d3 0xbec4c281da946b))) (q (q (w 0x21bc06088fa930b 0x6b2437c3db0832 0x534037884f03fe 0x2abc03a81be96ff) (w 0x130409f8b40970f 0xbe457f4b4188fe 0x1a60348ada971b 0x29ba5c7c00701cd)) (q (w 0xc7a537c5270696 0x3ca5c8c0e501c6 0xfba00ec0f7003a 0x2e561bc8b938892) (w 0xe32593c2cd164d 0x23444254b978ad6 0x9e420148d182ce 0x2b7c3018425026a)))))))) (q (q (q (q (q (q (q (w 0x21ec5b185130412 0x13d42c588ab0f32 0x23e41fe828084f3 0x1eac09a86070482) (w 0x29cc314862515fe 0x162c13c845f0846 0x12ba13cc4f5070e 0x25ec07b803d007e)) (q (w 0xff605e8a16807f 0x22662d488990b45 0x1272036c3c300d9 0x85454e48f9898a) (w 0x25ee0e481950cd6 0x285e2c7858d15bd 0x29ce15288271641 0x2d8e09f81430979))) (q (q (w 0x234e0a1813f11a5 0x16562ca83db1469 0x50c09f80111431 0xdfe1c1837e9433) (w 0x16a25ccc3871561 0x126a5cdc3f70876 0x2e6a5cec143027a 0x1652242c327090a)) (q (w 0xe843e545958aee 0xedc1dd89349737 0xd545c549358aee 0x2e861aa8416973f) (w 0x21da5d1c3ad06a9 0x27de28687ab13ee 0x14240a1813d10c9 0x50c09e81cb0936)))) (q (q (q (w 0x3c4467897c8397 0xb744ef4865814a 0x1f563ea8222919f 0x2a5a4efc0e7082d) (w 0x5e416380af0152 0x213c4008aad164e 0x53435f86a916fe 0x1aca5d2c23b00de)) (q (w 0x39c2084ba78baa 0x2ea62e886b28823 0x72c2638b7d0c81 0xfc405288ad0d6e) (w 0x1b2c00c85a70876 0x2ea435984190586 0x14c400880150016 0xf6c2bd8a350b12))) (q (q (w 0xdc42338b9e8397 0x11ac45f8410973f 0x5042ac8b9f0b3a 0x1acc20c81d7027e) (w 0x1046008801507b6 0xfbc1ce83a10fe9 0xbbc21d843d15be 0x232c2d385a505ea)) (q (w 0x1964367858b0f56 0x64354857f0aee 0x196c1ed84190586 0x2ea436586b30396) (w 0x156600880150016 0x10442d382651085 0x72c2ac8a350b12 0x1b2c359841907b6))))) (q (q (q (q (w 0x285a0e5cba90586 0x20e414183a102e6 0x16a44f9854f0806 0x99606a86a90b4e) (w 0x1bc565810901ed 0x190432c80d504ca 0xb0c00c82a50532 0x2ea436581cb0d5e)) (q (w 0x99600880150016 0x9bc0528ab70031 0x1abc09e814104ca 0x54008800b0396) (w 0x994370827084cb 0x2c00c813d0282 0x62132c011002a 0x4400a800b024a))) (q (q (w 0x4f40a089868823 0xa644da86588ab3 0x72c2ac89c90822 0x5400582650ca6) (w 0x11341fe41cb8022 0x4f40a088ce84cb 0x116459e41cb8396 0x2a422085e707aa)) (q (w 0xff631a80af015a 0x23fc50d82050631 0x14e429981ab06ba 0x2a7c32089ab00de) (w 0x13cc35f81d10a62 0x50c09e849f064e 0x1b2c367865909d6 0x4400a800b0056)))) (q (q (q (w 0xcfc14f89f683a3 0x19640e8865b09aa 0x1adc2758b9d04f2 0x14c445685a70b4a) (w 0x162c35f86a9027e 0x2e9c01586cb0d9e 0x74600880150016 0x2c4c2be80e9052d)) (q (w 0x1b3c1fc813f0282 0x4400a802b0d96 0xac45386ca8283 0x4436781410cb2) (w 0x50635d800b002a 0x1e14538820511c1 0x9e628687ab1196 0x74416682c70282))) (q (q (w 0x1afc35486cf0b16 0xac36581cb0d4e 0x172c00880150016 0x172c35941418d66) (w 0x74452486ce83a3 0x5400581cb0d4e 0x28c41ad43198022 0xce40608327025e)) (q (w 0x110c5c583f107de 0xf6c51a859d08ce 0x75c00580150832 0x17442bf81cb03a2) (w 0x194c18c86590d66 0x2c00a80110282 0x72e27985a28283 0x14343f0899914d5)))))) (q (q (q (q (q (w 0x75e20c8aa483a3 0x15fc18cc2f70cb1 0x116620c83f28823 0x46c42c4559814a) (w 0x1bc552855901ea 0xc8c18f84c70c82 0x5041b4837506de 0x12dc109852e8ab3)) (q (w 0x65418c4213897a 0x84c2ac84d68ca7 0xc841b785ad0822 0x64429883250282) (w 0x106c1f946a98632 0x91c4138a428d67 0x22542e6859c8d6f 0xa8412388270ada))) (q (q (w 0x1afc42786a68d7f 0x64432086a900de 0xc8c0b886530632 0x84c2ac864306ea) (w 0xc841b785ad0822 0x194e29883250282 0xc8c2ea858313a1 0x1044190821306ea)) (q (w 0x5041b785ad064a 0x84c2ac84d70a62 0xc841b785ad0822 0x160e29883250282) (w 0x22ac354c5d10c89 0x16c07b811f154a 0xa7c3ed81b70186 0xbac1b483750b06)))) (q (q (q (w 0x9440b7820f0a16 0x14bc0e482130ab2 0x104419086530982 0x5041b785ad064a) (w 0xc622c1c3190a62 0xbac2c186a713aa 0x84c2ac8add09ae 0xdbc19083250a62)) (q (w 0x16b40a0836906ea 0x115c5c543198822 0xdbc19088ab154a 0x10440a0836906ea) (w 0x1aa418c865b0a1a 0xdd41b4836f154a 0x1b5c41143198282 0x156620c83ee8823))) (q (q (w 0xa0406181d7081d 0x15fc32c85b30a9e 0x14343f084570642 0x5041ba836f06d2) (w 0x160e18c857b0cb6 0x1e6423888130c89 0xdd41b7831f08ae 0xc660a083190b5a)) (q (w 0x160c18c8b8b1549 0xda41b7832106ea 0x11ac55243198282 0xdbc1ba83190c8e) (w 0x1032238c14106d2 0xdd41b7836903ae 0x504191832108e2 0x75e18c86470aee))))) (q (q (q (q (w 0xb04166815113d9 0x3541698aa682a3 0x11ec243832d0652 0x33c46f431989da) (w 0x160e0a0865c88e3 0x194e16780ad0fe1 0x197621d844d0032 0x22b42d281450821)) (q (w 0x14343e2441184c2 0x14bc17f83128d53 0x6442be84c10612 0x196c0c28659053e) (w 0x190419083250a62 0xdbc0eb89a70b96 0x4bc0a0837506d2 0x104416182c704f2))) (q (q (w 0x172c323858b0582 0x19741fa80a50182 0xc5431f832504a2 0xac3228323063e) (w 0xda41b781d7134e 0x9e62c1814106ea 0xbac32c829b0519 0x1eac5b880c302e2)) (q (w 0x21ec5b488df0962 0x19142c5833f0a1a 0xdbc0eb89a70056 0x10460a0837506d2) (w 0xb241688b070f95 0x273c32cc43f087a 0x13b4456843b07ea 0x196c52c8643079e)))) (q (q (q (w 0x18fc2c583ab0822 0x1914191831f062a 0xdbc0eb89a70056 0xc560a0837506d2) (w 0x1a9c18a85cb0c8d 0x9e62c1864104f2 0x11341fa80a50d71 0x75c4d38323063e)) (q (w 0x5041ba836906de 0x2dd400c431580de 0x9e40378583062a 0xda41b781d7134e) (w 0x100200cc14106ea 0x29320ebc3d509c6 0x119c526427988d2 0xc8e2a68404862b))) (q (q (w 0xd2c2b68437002d 0xa64471436988fe 0xf7c15f4375848e 0x63c0db440194fa) (w 0xb442d244118536 0x22922c1c3a915be 0x22b231fc2470532 0x162c46b8ab50cb2)) (q (w 0x2a42ef464389da 0x3643db80b28cb3 0xfca06cc27500a2 0x24ba24ac38d092a) (w 0xfca32dc3c70796 0x17c572465d93b2 0xd2c47e46a780ca 0x1afe4b187948d73))))))) (q (q (q (q (q (q (w 0x98236bc8690f25 0x2cfa3f8c0ad059e 0xec404447f5806e 0x12621d8c12b0122) (w 0x5143e445018a02 0xdc01986b29047 0xbcc54946b387b6 0x225605687c8909f)) (q (w 0x1e543c787e30edd 0xde45c9892e914b 0x233e1ed846908ce 0x1b9c471cb7d0d31) (w 0x23f60528161017a 0x30444383b31555 0x113c2228453125e 0xd3431643b387d2))) (q (q (w 0x11442238647125e 0x1e541678699016a 0xece38083e90766 0xd342b68433125d) (w 0x293431684910662 0xd362bf83db07de 0xd341f4c4190ec1 0xb3c34c80b50c8e)) (q (w 0x5143e487190066 0x1e521a6c701014a 0x8e41d9834d0bea 0x1f2438c825f04c2) (w 0x2940a288fd0e02 0x1bc373434d8066 0x1c0407b83b382c2 0x113434c8895024a)))) (q (q (q (w 0x1c643b083f1028a 0xdc06186cf1722 0x10ce1a683db07e6 0x21541ae83b30e01) (w 0x1e542bf83390e32 0x23ec3f5840f0d32 0x10cc3b088cf089a 0xf6c1f983f1064e)) (q (w 0x1bc4de434d869a 0x178402f89328767 0x17c02080f68867 0xd361f4834c888b) (w 0x32227c03307e5 0x220a248c451088e 0x32441c57b0696 0x233e3fa84490886))) (q (q (w 0xf6c1c680a5168d 0x2ba247ec4190186 0x233c47e892f0886 0xf6c3b084191106) (w 0x27641f748fd8dce 0x24ce20c876f07b6 0x1a64092883d0cb9 0xf6c0a28933089a)) (q (w 0x23f43bd80c30ede 0x1dea32ec7610832 0xf6c22748fd9372 0x11a4527444f8832) (w 0x110c05b892f0c8e 0x5b41f783f30892 0x113e20c83db089e 0x1b9c05280bd11c5))))) (q (q (q (q (w 0x1d84227803702da 0xdc4df834d0cba 0x19743b08419089e 0xfc20b6c34d07b6) (w 0x2482227c3db0886 0xa7c52d465d87b6 0x19761f4865c91c7 0x1a6444a88e30e31)) (q (w 0x1f4405a809b0e02 0x15ec20983510c8e 0xdc1ed81450d9e 0x51447e865d07d6) (w 0xd340b683270ede 0x49441e865c8137 0x208c38080bd0d32 0x26c0618b910e32))) (q (q (w 0x1b3c01b865d014a 0xa2c3ca409b869a 0xfae35f878e8517 0x1e3c14588130ec1) (w 0xf6c0a283ef0876 0xa7c31d86468517 0x1c6411c8699016a 0x9843e4825f059e)) (q (w 0xdb441a465d814a 0x1240df46bf82fe 0x132c1a881930826 0x8c454048238af6) (w 0x122c19686bf0c06 0x1dec23d873d0f0e 0x13ec38c82351046 0x1a64487863b1296)))) (q (q (q (w 0x98c05e843b0c8e 0x1c041f780b704ce 0x51405280330cba 0x5b404d828b07b6) (w 0xf6c1f9834d0ede 0x173c3ca416d8136 0x1dbc04d828b02da 0x17c41d409b869a)) (q (w 0x26e1f4809a82db 0x98e3e7818f0c8d 0x49423d86a701ed 0x1dbc17d89d50ef6) (w 0x1b3c0cf816102b2 0x1a6406182750e7a 0x2ddc34c428b9376 0xa2c196c6e71376))) (q (q (w 0x1c82145c09b0ea2 0x93457e434d88fe 0xfa614f81910fba 0x15c57e80a10c8d) (w 0x57414f8a7905f6 0x27c08740a18d9e 0xec44fc448b8132 0x7240f581f30112)) (q (w 0x5a414f881e83d7 0x49c33c81eb05f6 0x3d4091805b10fe 0x1a6406186cf01e6) (w 0xac3ca87010fe2 0xfd20f5c1450ea2 0x17642ae844d00fe 0x8cc0d782350612)))))) (q (q (q (q (q (w 0x1fe14f82fb0626 0x1fc31dc12f0ec1 0x1a642c086cf02d2 0x51401587950fe2) (w 0x10c4081465d8e02 0x122c218c1170207 0x7340f9863b0f3a 0x1e543f886990cba)) (q (w 0x2940a287510056 0x7ae43f870103d6 0x2bf43bd834715c9 0x9d439e819f053e) (w 0x96c2a982390036 0x19ec2d24347828a 0xec2f4865d94be 0x10141d083470dce))) (q (q (w 0x153c2aa823f0f66 0x1e540a2873d04b6 0x1c0406187510056 0x7ac0f882fb0586) (w 0x6c36786d70516 0xe8432e401b8136 0x1ecc057840507a2 0x9842a78555047e)) (q (w 0x2843bd803b84b6 0x7c400d816f02d2 0xa2c38081eb0586 0x1e540a2873d0186) (w 0x1b5c04d87510056 0x45c0f9807e8037 0x5741f5876e80ff 0x63c14686c105f6)))) (q (q (q (w 0x2d412f86470472 0x4bc03f80a50066 0x1b3c4338761089a 0x1c043f886990b02) (w 0x5143a8802b0f2a 0x2c5c4474033853e 0x1b3c14f803303e2 0x1e5438087f10d32)) (q (w 0xce0a287510056 0x1dec0d480ed0075 0x157414b898502e2 0x10ec11c80a507ea) (w 0x96c13082fb14ea 0xb0c0f882d914be 0x1fc434c873d0d9e 0x51401587950e02))) (q (q (w 0x33c034403b8dce 0x1d82034c12b0cf2 0x1a640348117089a 0x51401587950fe2) (w 0x1a40528b4880d3 0xcc373802f0076 0x1d42017c7510e02 0x98a019c02f065a)) (q (w 0xbec3ed828d104e 0xa64019815902be 0x1b5c367801b005e 0x2d54590401b8136) (w 0xa940d7818b0626 0x2f41138b20805f 0x2adc09186990626 0x1a62019c2a501e6))))) (q (q (q (q (w 0x107c24a403b8c76 0x29c54983eb0bae 0x7402d81bf0076 0xa0c189812301ee) (w 0x8e42b581fd044e 0xcc052826d1642 0x16040a2873d005e 0x26c3a880d50056)) (q (w 0x67c36b801b0e32 0x191c01c81610ede 0xbe0af82a50f9e 0x29405e8ab70d31) (w 0x354140823904da 0x26c3a8802f05d6 0xbe152801b0e32 0xbc16188671149))) (q (q (w 0x26c3a8802b02c2 0x47c203402f828a 0x19cc02280f70067 0xb3416389e71526) (w 0x200410280a9015e 0x8ec3db82830f92 0x1e1c0cf802f0e02 0xac3ca81450e7a)) (q (w 0x1c6404d875101aa 0xb1c0d9402f8036 0x200459380a9015e 0x1c0411d82830f92) (w 0x1e540a2873d0f0e 0xee37380d50056 0x1e12034c443140d 0x181c08f873b0f5e)))) (q (q (q (w 0x13040ed850b055e 0x10143238339069e 0x15741e983df0806 0x1cf43c386cf07ea) (w 0x1a4497802b0f2a 0x2865ba869880ff 0x35407b807f089a 0xe5c03e80a080ff)) (q (w 0x101419c82130926 0x11241fa855d07a6 0x1a432d807f06ce 0x59c0b280d50f1e) (w 0x41c2d4406988fe 0x138c201407f9132 0x1fc0848ab107aa 0xd741cd85390782))) (q (q (w 0x1d8403483271356 0x19e4128873d0f0e 0x3dc5ac877b120e 0x3544b0802b0f2a) (w 0x219c3c78925043e 0x6a40b88acb014a 0x514373803b00de 0x1d4400d8719005e)) (q (w 0x10ec4a740698136 0xb0c083890f0d32 0x1a43b788a509da 0x2b2c07b80a50246) (w 0x3543ca814500de 0x219c3c7803b0dce 0xac00d8719005e 0x16a200dc09b0ea2)))))))))) (q (q (q (q (w 0xcba017c2d109ea 0x119c515403b86fa 0x1fe23f88f880d3 0xfc204dc44707e1) (w 0x982050c3df016e 0x11520d7c1e103be 0x24c20f5c36706e2 0x1ba20f8c3cb078e)) (q (w 0x11244984263914e 0x164443d428b88d2 0x15602a80e6855f 0x10244bd889b1539) (w 0x30600380c085b3 0x168a196c4631195 0xbc42c18adf0882 0xd94308863905f2))) (q (q (w 0x259a1a7c58b068f 0xe5e27888eb03be 0x6ca1f5c3510c59 0x163450a44558482) (w 0xbbc17a893e8927 0x13c610f8542892b 0x1bf42aec5d50de1 0x23fc09088aa8c23)) (q (w 0x18e65ca89308243 0x1bc231dc57b0d71 0x17c2f046478832 0x17dc57d465b80ca) (w 0x170232ec2830502 0x106c5254673948e 0x1874010467b8ae2 0x15ac14484168d73)))) (q (q (w 0x103419c84aa8513 0x29821e9c3d30aa2 0x130c31d440d86ce 0x1afe5b385b48c77) (w 0x28ea360c2191019 0x38c14946cf86a2 0x232a36bc57f049e 0x2ec30c46fd88ae)) (w 0x18ac04c83208c33 0x39dc67b14a2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(13,17047003262),(14,2147663877),(16,1459221260218761286),(17,26391030702085),(18,486444287844851717),(20,7674638256168252850309),(21,2072663),(23,563012082002665501),(25,391851654716334102),(26,120960776290437),(29,1459221260285812740),(31,463926293533294599),(40,1491011),(41,117661570228367),(42,100066766545042),(44,9076770979996205637767),(46,47831507533831),(48,47833319546887),(49,29139809861637),(52,9076811514592278274198),(54,74962256284679070644772881),(63,1121523316177797284),(66,1031445275443699845),(77,986407079744086164),(80,120960776052883),(81,8080475631340185878675),(88,55528894210053),(89,19949194611137382822494212),(96,810733704834072711),(107,1787980734951604228),(108,26296424220596698611761156),(110,626473226597592412882832957588),(111,8523538487),(112,391843407506776071),(129,121508518387858),(136,66498483964537087903039633),(144,69827377872919),(153,262474119626695511910847709250),(154,218259904036963),(155,224307217989731),(156,138003474841748),(157,139103322169492),(160,1335409),(167,55531914207237),(168,563012082606710829),(169,55528894136325),(170,10773348923201055662084),(171,8560329651539981877303),(180,810742502202318980),(181,1026915284316102788),(182,3691249671),(183,1026919682631049348),(190,56627600588807),(193,262460819745340580137078677510),(194,3763527634444456624148),(195,10847185470978571689990),(205,609136625549358428175966994566),(206,1035923583082487942),(209,71335183677961894102401192),(211,283753167957860360),(215,29140346839060),(216,8781695141208258961583),(217,2150098843603716459575852614696964),(227,37480611392548597035008028),(229,563017031214661709),(231,7181353014),(232,534855084039571237545540304951),(234,262474118076930293647676858374),(235,563009333156831302),(236,62129789599789),(237,102266259734690),(245,1135030266232430748),(248,8302016732799110881332),(252,15089828501748629823497),(256,56628540219439),(261,860289795288826018),(263,1144046262788145329),(265,628947897750361596845895565510),(267,131957436235919),(276,102266460979345),(279,9187518997881305768086),(280,1787965339640979460),(283,20771337599841348607243369371532640300),(290,163425616602537183589726994436),(297,139103724535895),(305,6715425560590581162036),(306,123709488013469),(316,74357239914028594649227399),(319,67627347927078),(324,74357129229051205103542439),(325,68010305596595144383430708),(326,855785096552431766),(330,1107989974220185750),(342,55617339886213690410459230),(343,572019281996005467),(351,1108009767241474203),(352,563017031214342189),(357,14905446626656480772125),(361,56630687752199),(364,42207857218949957066952125215829057702),(371,139100570427549),(381,105015642783906),(382,140200551743650),(386,1148522920622260386),(388,9076622340315030012066),(394,74357239927539943622721671),(396,309519165886922851918186823735),(399,887298196832829572),(400,896305396087570564),(401,67625804152854),(402,124804368744580),(406,572025879736934487),(407,1459221259950268420),(411,125358017388676),(419,21104030036377521592302941316875567167),(420,12027736550504854511622),(422,8560329707622524969126),(423,2576175538829649008133778822414399),(425,117661570228358),(426,126457663250566),(434,15053020595190753755202),(436,40878446674046132131719805835955888275),(438,56631426015279),(439,932334193106534532),(441,62128782958640),(442,1031424932129702021),(443,1062975421308903557),(444,125908712800453),(447,6241755206),(453,594278926303732231058777817224),(454,118761350340756),(458,2089072),(459,572019281996062765),(466,38387453479846891496267846),(468,1842030525603495980),(469,69826572378191),(472,7637744766371566289032),(473,56628540153892),(484,72846082666534655126773920),(487,563017031214735452),(488,123616465476733269268643844),(489,74357129233564145680179283),(492,1801492083522560018),(498,1031424932129874068),(500,8560329686181041479816),(501,1040450275608289415),(510,1002769818647417039808016850965),(512,9076816000597370257555),(517,6375858196),(518,139653010940109),(519,999917878962077846),(520,55315034761450421757214855),(522,16913473660),(531,441403896880578610),(532,999917878961823879),(533,4612109407376003186714),(536,465521675725580317569332691084),(537,1787965338097434628),(538,122608030015634),(540,75566055071188231870718099),(546,2617507847),(551,1013430327178879124),(554,2150098842696874520912291057254404),(556,1013428127752814740),(568,6912925778),(574,216060880781411),(576,125357547167876),(578,65287455058441276850929701),(581,6936696433976968110220),(583,1013428677843853460),(584,121509860581509),(585,2535605765746125606070615756259332),(586,314468808837270880602240155676),(587,2147647505),(594,4501505510174121058354),(605,1071984270166769830),(607,125358822563987),(620,572025878461669447),(623,7181492262),(624,463918595811434566),(625,68726725271643),(626,88859811120683203371794438),(627,62129789706317),(628,14647106646730057334788),(631,279807395833728110513388732462),(632,508966136889843753),(635,8032148673972105493696688343695401),(638,13429734148748914294828),(640,8892375604550803497156),(643,55617266090229096805867612),(644,1135039063399170220),(648,508963389318750249),(653,13503521126143398363182),(654,13503584177088541343790),(655,311994441502579288907440308268),(658,74357830281905344559308966),(662,1080995317645164718),(663,1144046262788145326),(666,1842020080779714564),(671,4169450593401734242312),(676,51682885427219),(684,1013430876867543236),(686,16711581748),(689,68726724976693),(705,556722723944823243670832252445381093605405),(714,140204712845475),(717,9076816018191838306482),(718,1144052860663316666),(749,1751936540138848260),(750,8523276326),(751,1769950938648330244),(752,1787965337157812228),(753,4698177577),(754,1751958533056086060),(755,1823994134176776196),(756,1842008532686258180),(757,7748447747163028619411),(758,56631425687559),(760,3252517),(762,17047724158),(764,3252519),(766,3350823),(767,574473998380395573308752715798),(768,14646976032994075500562),(769,1783483730447679532),(770,14352044320389790793794),(771,1819512527466643500),(772,120960776331412),(775,14499618272979467206722),(776,12080578612),(777,277332120402588641210264829996),(778,14905446623357811671084),(780,810734254589788212),(782,3252549),(783,3318085),(786,14942340130748496445506),(787,1121500773102297223),(788,14610298737421724516418),(789,136904097587350),(790,972895730301067399),(791,3285359),(792,277330608654923736974124138512),(793,3318097),(794,3318109),(796,567044548113810797914299465780),(797,1085494519158989007),(799,140200014946439),(800,756685010740740136),(801,38388006967747942472499229),(802,1134987379439861884),(803,119311441494068),(808,1080944183911415920),(809,68725651185693),(812,14499438108649581494276),(813,218257487446025),(814,118478493705750165850341382),(816,2150158270771006118243477641109550),(820,69827377520690),(821,8523251547150365327510),(825,631424986976067842364865790022),(829,136904097587398),(830,101167217795100),(834,123155101302916),(840,88255274414892394825711620),(845,4726373431238916359465472586301590),(847,68726255132717),(849,51682885427238),(851,31133455808764603409956873),(852,572019281996038231),(853,486444288650321940),(854,5172633490890096238072543470485671),(856,68726255394893),(857,136903627415685),(858,75264155684703895750516887),(859,9187302806956646088852),(860,1787984033016807494),(862,1121523865061089449),(863,110621398517234025747955790),(864,5172635966768994041551097521520782),(865,1823994134915096582),(867,1116972980930379896),(868,279806489139381418887819214852),(870,980482667179589947666675122242),(871,8523368657784918950023),(875,968375087236694163),(880,9999933469),(886,887268506998317097),(892,262474118076966323544475885574),(894,1004372544281518183),(897,391851654649405462),(898,2150098844208105591415719610859524),(904,74357498236005667501957255),(910,2150098844208105591415721020260358),(912,8560329705973257527462),(914,8560329705973257527465),(916,69824827285557),(917,9076626847213796294806),(918,6912925715),(919,47833453936695),(921,18777495598732707710884516554229530665),(923,8781695141206178586793),(925,9187478466033005797508),(927,8855473082259450224692),(932,22542538678277),(940,7181320242),(947,2068969203979667413389927084244996),(953,40878649505574645177769134382422311078),(959,8523595835),(962,563017031214809165),(964,490917101146767368),(971,572019281996005463),(972,69827377741886),(973,69827377741879),(975,314470623664994976676175855620),(976,1135039063399170237),(977,463909248217432086),(978,56631157776406),(979,21103644531929143198848045331077283846),(980,1071984270166614182),(981,572025879736934462),(982,1946337297),(983,67624126308374),(984,8523595831),(985,51682885394454),(986,34088551882774),(987,47832917008437),(988,69827377725500),(989,2039932),(990,60480052568134),(991,2271904730338006202848682145497134),(992,572017632124526614),(993,9408695262688423854230),(994,60480052543575),(995,102266461036706),(996,30240126828564),(997,262470492037476332793191841836),(998,38217860739756093822885803305158148162),(999,103366442524819),(1000,896315842521899142),(1001,9076653869361651695763),(1002,32038674262801896899411984),(1003,47832446959624),(1004,105015844151461),(1007,950360688727212182),(1008,572019281996005438),(1009,563012082606768164),(1010,7932928714643804045462),(1011,32989040254996),(1012,121508719468666),(1013,1108009218291196054),(1014,100617462030469),(1015,454896551270432809),(1016,68723033800733),(1017,1121531562716496053),(1018,120960775921797),(1019,34088551882790),(1020,2150190453584585897409895756611588),(1021,76171182117838041390874820),(1022,115461875015701),(1023,76171182117838041390874757),(1025,563012082606833700),(1026,828762948898160788),(1027,62871706505693199774892168),(1028,9224412492627606724791),(1029,828761849185247365),(1030,1148555905367113890),(1031,5369282601),(1032,30240126844950),(1033,139103322169540),(1034,5838807072),(1035,563017029805252677),(1036,1031427681043259561),(1037,734156016010969188),(1038,7674606730970861240456),(1040,1121496924677243013),(1042,563009333827764284),(1043,103915996954786),(1044,9408695262688422813719),(1045,1121499673590669445),(1046,828761849185280148),(1047,123709488136340),(1048,6308945939),(1049,628947897750361596845895303334),(1051,69825297104947),(1052,47834259308599),(1055,29139205685253),(1056,14942159954874275610630),(1057,118761349873757),(1058,69825297096763),(1059,391851654179504150),(1060,47833453879334),(1061,1044961022799282309),(1062,2751725590),(1063,2068969206700267034382850647441412),(1064,62870636653085369849487502),(1065,68723033915421),(1066,68723168157725),(1067,9408695262138332397718),(1068,2751725588),(1069,8117513256110117003314),(1070,55528894308390),(1071,1126035161940942995),(1072,1040432681274720431),(1073,3221561382),(1074,990910120890474517),(1075,17047625854),(1076,17047691390),(1077,118761685811348),(1078,2039934),(1079,9335065929422772338834),(1080,136904768676024),(1081,16980033590),(1082,950363987329343654),(1083,495452589698629654),(1084,7583875089),(1085,572024230469492830),(1086,1121523316177813670),(1088,631419243840446821342454792354),(1089,8523409190731657134287),(1090,9076811514592278274246),(1091,972895730301067411),(1092,1108004270018969750),(1093,9150553435095270719608),(1094,103915996954748),(1095,103915527094429),(1096,68723436593188),(1097,4685981960860659916841),(1099,9076694401758298259591),(1101,1144046262788087982),(1102,314470321470415540720478142508),(1103,1130507972356915350),(1104,950360688592978068),(1105,572019281996062758),(1107,69827377684535),(1108,572024780225306694),(1109,69827377872990),(1110,563017031214735420),(1111,9076870067985173766183),(1112,105011884302430),(1113,1144052852139483223),(1114,1144052858179518559),(1115,32989308690452),(1116,571983915489803958286568579094),(1117,1121523316177961144),(1118,7583858705),(1119,1148519072331612326),(1120,125906632220841),(1121,13503584176538181550119),(1122,69827377684542),(1123,1080981565830127687),(1124,9076843046387410083975),(1125,572025879736934494),(1126,1022420481855627428),(1127,1013428677239939205),(1128,8560320675683117465733),(1129,1071983719337214115),(1130,1085495069048594558),(1131,69827377856604),(1132,8892371100950437871782),(1133,1463706163987136516),(1134,8523224525002509566087),(1135,56630687973398),(1136,60480052453414),(1138,9076874545743393079471),(1139,59928753053766),(1140,2072702),(1141,572019282331623472),(1142,62129655119889),(1143,66497856797758229383905413),(1144,56631627399206),(1145,9261373541367915528358),(1146,140200014946454),(1147,6494006103054195196039),(1149,1139534415280095380),(1151,69827377872958),(1152,508963389520404559),(1153,8523669591),(1154,11208220727),(1155,62125158727697),(1156,4612194980714644938793),(1157,4361173682034490242070852326752391),(1158,846777897163571333),(1159,563009333827960868),(1160,846777896827879487),(1161,2662693),(1162,77078245444448234050519202),(1163,4161200147),(1164,103366375415972),(1165,463918594536169494),(1166,3691249672),(1167,3691323424),(1169,1121523315305283753),(1170,3221561380),(1171,990910679371653253),(1172,855787295642746929),(1173,572019281996062790),(1174,8052379075887457752606388582162453),(1176,981897982156111924),(1178,77077212323189069018480783),(1179,4161200178),(1180,563012082607079492),(1181,138553766846531),(1182,572025879736918076),(1183,32038784983802034472189980),(1184,5111781310923520660451726948958368),(1185,68916889231285583149793437),(1186,8389484636),(1187,69827377356839),(1188,68725651243067),(1189,68725651234845),(1190,9408965508355497582782),(1192,69827176046639),(1193,33853833920188962826453008),(1194,2576143350271125651360332959236112),(1195,103366375415956),(1196,548905),(1197,7181475876),(1198,9298127387684947132540),(1199,8456732784),(1202,62127776063527),(1203,59380540940324),(1204,56631426277455),(1205,103915996545052),(1206,1008905832266432566),(1207,59380540940356),(1208,2751774756),(1209,2150158270771006118244576951386156),(1210,55531578957860),(1211,9076653868811761893542),(1212,67128163885980343808785914185186852868),(1214,120960709066900),(1215,572019281391935567),(1216,1085493419445690537),(1217,7268863942938726662278),(1220,981897982156013608),(1221,88859848212345678522023959),(1222,55528558764037),(1223,74357461319989076585472166),(1224,968378385771700374),(1225,9297974246605583335548),(1226,91812442480648),(1227,990910128676315293),(1229,1338775222962880103470760982626308),(1230,7181475908),(1231,69826370846779),(1232,3691397158),(1233,846776247694762153),(1234,8892375605650314944687),(1236,140202094755926),(1237,5369266217),(1238,1747451636101980164),(1239,9408947493957323702462),(1240,614085362838499057492575682680),(1241,1108007568553853078),(1242,3691249684),(1243,6778568709),(1245,12282405021),(1247,1026939476390346884),(1248,999917878961578119),(1249,74357129233564152391712914),(1250,136903963369620),(1251,52231030439944),(1253,1130504673687797908),(1254,14462706768234515324934),(1257,69825901027369),(1259,66498484090639526938181777),(1261,1144046262788169902),(1262,1004372544080191591),(1263,609133602644441523650286469254),(1264,68726255534157),(1265,9076798002144061571143),(1266,508967235126427693),(1268,855784546259771542),(1269,7248584771),(1271,1842008535035191302),(1272,131949919002691),(1273,68725651431484),(1274,2089209),(1275,3732416503301393357200823033716806),(1277,563012083211083824),(1278,609136020865042665328319053961),(1279,74357424381469331744276614),(1280,62129319985231),(1281,15944260919304),(1282,68915560935102388437680260),(1284,8892375604550803300525),(1285,572025879736918108),(1286,1121526065091354820),(1287,815243901531111464),(1288,9187519006128649724039),(1289,2292162378722577750530310229311524),(1291,37783470270965980770877486),(1292,1108013067185864867),(1293,69826371084375),(1294,5839020087),(1295,1121522765952377038),(1296,9224480049372071608498),(1297,8523726935),(1298,29139205857302),(1299,66498668558093459783843974),(1300,8117513249521168261254),(1302,7932955736241568268438),(1303,13503584177088541343783),(1305,5839020054),(1307,463926291520200745),(1308,5839020053),(1310,745559),(1311,17046528094),(1312,9076770979996205965462),(1314,4161200181),(1316,8523276341),(1318,9076798002144061571207),(1321,9335137996365948010660),(1322,238718270792957957),(1323,6308945987),(1325,8523224525002509721750),(1326,1013428677508309140),(1327,563000534983155748),(1329,47834259185671),(1330,101167217795220),(1331,8560320698775277699221),(1332,423386197419933718),(1334,8523251547150365376678),(1335,9408884439714182652111),(1336,2576128491667288936085707345477676),(1337,815247201408401556),(1339,118478530806414892184436742),(1340,1040457421293019305),(1341,563017031214538822),(1342,99516138307731),(1343,423386197889835030),(1344,1946337300),(1345,3557007382),(1346,170161456337575601869779096912309474443270),(1347,563017029805056045),(1348,6198813155830516449320),(1349,563000534513369133),(1350,609136625549358436972127133833),(1351,1121522215793647785),(1352,75264192533139553281425462),(1353,252559716987521837668862312452),(1354,1144037465621504206),(1355,262463237744553761983627837444),(1356,14905212431228647825414),(1357,56631425810439),(1358,71939646596753318401589398),(1360,1319590975911280644),(1361,2028404386586195586886435954900998),(1364,4685981958110806728745),(1366,454892702778335252),(1367,8560118009301034123397),(1368,32039965719552235623956508),(1369,9371756706103030153236),(1370,572024230469533775),(1371,5838708756),(1372,8523538514),(1373,454892702644117512),(1374,55531914371117),(1375,139103053660188),(1376,1071983720276615337),(1377,2150190453584401461496005454520324),(1378,47832447057940),(1379,81917307691044),(1380,140200014946327),(1381,47832447131668),(1382,262473513614020486333089488900),(1383,1112492474403037348),(1384,56629010030633),(1385,4612194981816908029993),(1386,463901001410486280),(1387,2576175541549621358745259415650348),(1388,69827377856572),(1389,1476534280),(1391,309519165997544756919495245870),(1392,463901001746030614),(1393,463918594066391081),(1395,572019281996062807),(1397,62129655357488),(1398,126457663250575),(1399,30238717411347),(1400,2150158270771006118239077111218180),(1401,8523224525001704071255),(1402,20771337619641134942900394858547036164),(1403,69825095983174),(1404,69825901322327),(1405,10847144917140509089798),(1406,8523251547150365376681),(1407,572024230469156911),(1408,51132458631176),(1409,9076870067983295496291),(1410,490925348289396781),(1411,572024230469533743),(1412,7342659926432953974919),(1413,1044936280432255139),(1414,1044962114592628775),(1415,9076626847213997441172),(1416,32947139568993738032529436),(1417,105011884302423),(1418,609122116668419431171762397271),(1420,9150337241971252297848),(1421,7010609525906457469073),(1422,623994323909329235073576566948),(1423,69826370846771),(1424,6936804533563708219540),(1425,572024227046481959),(1426,1476558855),(1427,562979093835259945),(1428,9408915964910768808070),(1429,77077581330115492394115222),(1430,609126650177158998776142250116),(1431,9408961000904961892502),(1432,17614360195764928077432756408097587204),(1433,60480052453383),(1434,2292174748450383325177172637827076),(1435,8818399452329718177942),(1436,76775645023141754001875113),(1437,29139474219027),(1440,609138438938101360918879723692),(1441,727939572700690847966047551493),(1442,8117414157133615865989),(1443,2751643668),(1444,5838807060),(1445,44535388880904),(1446,574474000446768720772995268740),(1447,16980017204),(1448,69825095983126),(1449,33853833920188962692194320),(1451,56630687752230),(1452,56630687752233),(1453,810733704968315012),(1454,1946337288),(1455,1044961022799544429),(1456,8523251547150365376647),(1457,1108013067185733795),(1458,69826572509271),(1460,495452590235639891),(1461,56630687858729),(1462,1080995317645107374),(1463,4058747614811174461495),(1464,572013783363928119),(1465,10883876258658174255110),(1466,5838708744),(1467,5838807069),(1468,819740899927310377),(1469,2150098843603384418177577369354246),(1470,2751701012),(1471,55528894357545),(1472,70124449861227770748911780),(1473,1148553160010948758),(1474,1031425481885761669),(1475,70124486732194071538958470),(1476,7181492294),(1477,1108009218291196102),(1478,69827176570927),(1479,100065692762245),(1480,7932987261437885997188),(1483,118761014583444),(1484,32947139713126520039424028),(1485,2150170653798176453410861072367660),(1486,129757943210147),(1487,9076834035889151336582),(1488,609136020754357694537386868870),(1489,126457864577158),(1490,6014201573511763763241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2e216828b0de1 0xfc2216c1e50919 0x23fa145c3db0516 0xd6c17b8381113a) (w 0x103c2bf83390dd2 0x181a207c6eb0fd6 0x177447f86c3040e 0x1ba417b816d01e6)) (q (w 0xcd420780c31722 0x1bdc3758459064e 0x23ec37f828b0d42 0x16ca145c12507b6) (w 0x13e444e87cb06da 0x1bac14586f308f6 0x23ec37f858b0dee 0x175c39f428b87b6))) (q (q (w 0x235c145845d1156 0x1bfc3dc82c905a2 0x1bd41cc868111f6 0x110c49883db1106) (w 0xfc4378843b089a 0xa2e1ed838d07b6 0x2072164c4490de1 0x1b4403586650262)) (q (w 0x49407c805b00de 0xfbc05283890722 0xf6c37882c90516 0x115c1e4873e8713) (w 0xd3a1c8c79911fe 0x232c1e78a010846 0x4bc1c885d70df6 0xb241bd86f70dd6)))) (q (q (q (w 0x1bcc36786f508f6 0x18e45a786ff0b16 0xdac1ed83670de2 0xa2c1c486810c32) (w 0x19940f888068593 0x13c0798123024e 0xdac05286190092 0x175c37d41f18186)) (q (w 0x1bcc37b86eb0c86 0x7c443786ff0d02 0xdac1ed83670c72 0x1bc414582c90132) (w 0x30600780c083e3 0xb2623384691261 0x3343f5857f0dd1 0x4941bdc0f30186))) (q (q (w 0x1bc4164828b014a 0x48c1bd438983e2 0x7421bdc44d08ee 0x19941e686fb05ee) (w 0xd841ad806b0672 0x1ba4193837b077a 0x15ec2bf83ef0dea 0x1a042268619149a)) (q (w 0x7c437882c90712 0x7461ed828b014a 0x7c614289171335 0x1c020e8c64703a1) (w 0xb260e8828b8b96 0x27121bdc33512f9 0xf6c20d80350e76 0x4b609684768713))))) (q (q (q (q (w 0x19621c8c2150a5d 0x159414743c9815e 0x13821e6c5790b82 0x7b4105440f8736) (w 0x7c3e441ed8572 0x135a105c83f015e 0x5c425d84c108fe 0xd7429b83390356)) (q (w 0x1166037819f1356 0x235c56c81d7046d 0x138625187cc846f 0x186606280cb0bc1) (w 0x17aa31cc02b0e71 0xa1e123826d050e 0x6540d88215052d 0x38c1a941b18afa))) (q (q (w 0x12e414b83b50bd7 0x15b415e800f0e42 0x15f423f824707be 0x191c05b82868c8f) (w 0xf7c2b682bf0576 0xa1e123847f0afa 0x7dc15dc0b704e1 0x6540ed81650936)) (q (w 0xa1c00a824708fe 0x126c281839087bf 0x15b40ed82670b7e 0x2740d882970526) (w 0xa1c00a82470132 0xf7c25c8721076a 0x9c204ec57d08fe 0x7de0b2849b03ee)))) (q (q (q (w 0x7dc0ed85eb0361 0x1c8425c83b5013a 0x3c00a828707be 0x276123847f0afa) (w 0xf741bc85010025 0x15c14b82bd0ada 0x76c12384b506a6 0x286423f89a51412)) (q (w 0x1902133c5230afa 0x5c40a2816712e2 0x212c18f42878332 0x29e414342bd893a) (w 0x99c25e8199057a 0x15f450c847f013a 0xc840b382bc84cf 0x11fc25c84b70332))) (q (q (w 0xa1e2be8a19013a 0x59c18fc0190ca1 0xf9c24e43df857a 0xc142b6816503ee) (w 0x6c414b889b0b7e 0xf7c0cc872100ae 0x286404e824708fe 0xa1c13382870afa)) (q (w 0x23640b8897083ef 0x5840b386410642 0x27415e83df028a 0x1902133c47f03ee) (w 0xce419385e31702 0x2d8c24e84b90a8a 0x4fc0a086c5173a 0x274133800b027a)))))) (q (q (q (q (q (w 0x1c4204ec57d08fe 0x27409ec57d06a2 0x1b1204ec47f03ee 0x3a414941f78282) (w 0x91c2be8299112e 0x29b417f882681d3 0x91c14c80e90f9e 0x401384e481d3)) (q (w 0x18142fb861b065e 0x12cc07442678c1e 0x3a604e84c303ee 0xddc21783930019) (w 0x1144080428786f6 0xda421b833107ea 0xc840718a7d0802 0xf6c3e8856d050e))) (q (q (w 0x15f407483510696 0x130c0fb824708fe 0x23945a040e9813a 0x255c41682d7104e) (w 0x7dc123857d0532 0x2dc074809d0986 0xa1e2cc88808203 0xa5e2ce83710a5d)) (q (w 0xbec41381651231 0x130c0fb8215057b 0x11fc2be81990982 0x91c4bb809d01d2) (w 0xdd2074c57d0332 0x130c074831f017e 0x237204ec101013a 0x11244c440e981ca)))) (q (q (q (w 0x9343ec41018886 0xc861588b10860b 0x298a1b4c0ad1405 0x29454043758aaa) (w 0x1a741528a650cfa 0x3343da8ad10d42 0x26dc09281f086ef 0x2e9403780f701ea)) (q (w 0x234c26583390d3a 0x1aec40d88d50a42 0x16b42ca86cb06ee 0x7c606681410d8a) (w 0x148426083390e5d 0x4fc1bb86bb0aea 0x1abc0a086c50286 0x1a9402882eb03e2))) (q (q (w 0x1ef209fc30105fa 0x2e0a0a0c8f1145e 0x2bec14141438aee 0x152c33941f18502) (w 0xe0447342fd8b12 0x22aa1bbc37f11ae 0x27a21bfc7990412 0xb6c4d1438185fe)) (q (w 0xf9e05f88d08727 0xc521dcc3b91269 0x1064227431587c2 0xaf617f82bc8803) (w 0xc82143c561050d 0x1374309432189b6 0x10de0548b3a885f 0x1dca06bca5701ad))))) (q (q (q (q (w 0x1ac56d444f8afa 0x12d603786a68967 0x1b226dca570d91 0x834041406d833e) (w 0x2bf2041c0910116 0x28a106c2fb053e 0x1d641b240a3849e 0x32406a8535048a)) (q (w 0x3418f40c981a6 0x1d640998556848b 0x160c22088d68267 0x18dc1b2858b15be) (w 0x108c2d345018c0a 0x38c5d045038b1a 0xa3a291c57f001e 0xa022a2c29905f6))) (q (q (w 0x2932159c2b30562 0x248a2b6c57708d6 0x15fc38645838552 0xf1c23484768b2b) (w 0x1666015874488ef 0x72a1d0c3a109b1 0xcac31244d98706 0x100c3cf865507aa)) (q (w 0x1ee218bc3170d7e 0x22aa195c1070212 0x76a1cec39f073a 0x39451645bf9302) (w 0x15a412685be8bd7 0x184e01586e48b7f 0x82610282090961 0x12c61af803b06b9)))) (q (q (q (w 0x12c230dca490f29 0xd4c109463791b6 0x23043e381b88427 0x113a323c2a502c2) (w 0x2ce41f4444f8322 0x194606f879487d3 0x1f9232cc88d1231 0x1242084665848e)) (q (w 0x2bba1c0c3810c8a 0x114c4cb44118d86 0x19f617b89368ce7 0x7e607981f901f1) (w 0x1a9627d8abd15b1 0x183c32d8b4b06bd 0x183e28e864d0c9e 0x12ea327cb4f0dfd))) (q (q (w 0x1a9e19c8359132a 0x74438081430de1 0x3dc06188150dde 0xb24378414380de) (w 0xf3e24983ce8593 0x16342c780c90805 0x17ec0c340c98a9a 0x3bc06a85e70356)) (q (w 0x10940eb84030086 0x324456810b1562 0x150c358839f079e 0x1bac37b898d13f6) (w 0x1bbc327883109da 0x24fa064c1430592 0x1c0449e8643108a 0x32410e821f0b96))))))) (q (q (q (q (q (q (w 0x1bc432786eb0dee 0x13640d283608193 0x117c55889750d62 0x1bdc2c588d70c86) (w 0x193c27684e30dd6 0x1bc416486ef0516 0x1a9c11b40ef8192 0x135c0a482071186)) (q (w 0x67c241892510c6 0x27ec28585810a62 0x195427685430d62 0x150c1b986b10c4a) (w 0x1bbc06484e301de 0x13b437586f70592 0x32632786110dea 0x1bc2077c3271005))) (q (q (w 0x50e380810b8b96 0xd820c3c1d10ddd 0x101a0d2c3290d62 0xccc1fb4237819e) (w 0x2cbc2048a788653 0x14b440685c086e7 0x235c19085a6873f 0xe8411b43218b16)) (q (w 0xf3e22f82530dfe 0x132c3d4850b1445 0xa7c58a44938322 0x1bfc2be81910926) (w 0x1efa249c6fb04a6 0xdfc18b83211602 0x28f44628a2316ea 0x1bac37b80cf08c6)))) (q (q (q (w 0x1b44251806f0b16 0xf3c24982530dfe 0x131c54683e8862f 0xc4a1e7c57d08fe) (w 0x1a0409783091626 0x1bcc45686430586 0x1bdc350829f079e 0x162c1fc857d0dd6)) (q (w 0x1bc40c885310e02 0x1c0418b82530dfe 0xad404b8600879f 0xffc314813301ea) (w 0x286c2d9878507f6 0xce4260850b1156 0x162c25186eb0dee 0x1bcc23f82530dfe))) (q (q (w 0xddc57b8266812f 0x1a42099c06f0bc6 0x142c22c80271542 0x14c437588311156) (w 0x1bc0d484a30192 0x118c2ae82530dfe 0x4cc1a0809702e2 0xf3c368806f0192)) (q (w 0x9d437586f70756 0x94c37f857d0946 0x1c040c38701062e 0x32644f85c0812f) (w 0x202204bc10b012d 0x322085c1db101a 0x12ac257850b02e2 0x175c37840c98af2))))) (q (q (q (q (w 0x1cfc51186ee8267 0xa2c04b813303a2 0x13d427840978de2 0x61e0688b248267) (w 0x1f52096c44d0259 0x74629d854103c6 0x50c327809704c5 0x2bb204bc2c90dde)) (q (w 0x209c04b4143876e 0x94e16f809683c7 0xe02131c383102d 0xf943f68659016e) (w 0x99e36588c10f8e 0x142c3ca855f0b81 0x2da45b8826f1396 0xcfc05282eb08ae))) (q (q (w 0x1f5c48d88df0f4a 0x6dc263805b0ef2 0x58415280d50c8e 0xa2e36588c10f8e) (w 0x223405b818b0c89 0x8e4135826f1016 0x35414581710506 0xa2e0b082a50056)) (q (w 0x209c53987cf1325 0x1c5a15ac2a50d96 0xac0b0828b04ce 0x30c45a87a484cf) (w 0x22fc1c982fb051a 0xa9436583f9048e 0x183a145c02b0ef2 0x16bc1ea85e10d9a)))) (q (q (q (w 0x101439683a7136e 0x5fc3978877080e 0x1c5c06a82d31092 0xcfc133876d0516) (w 0xac39c87830ef2 0x99e01588b282ff 0x6360c9818d0569 0x29cc05e86e10d2d)) (q (w 0x832145c02b0d96 0x1f5a164c2470726 0xc4c4b580ab00ca 0x114549801d0246) (w 0x101c351854905d6 0xa940cf873914fe 0x14a169c0d50946 0x170410c8287076e))) (q (q (w 0x99c2ba83030a52 0x7f411382d308ae 0xb2438b828b0392 0xac36583f9031a) (w 0x5c45ab877880a7 0x636029817f0056 0x1c5c0c4818f0569 0xac029817f031a)) (q (w 0x209c370895680a7 0x1c5c4dd86970d96 0x30c092884c82ff 0x26ec34b8299051a) (w 0x5144b8418d8e2e 0x6340b880a504de 0x1c5c17f8299048e 0x264a0bfc17f0dca)))))) (q (q (q (q (q (w 0x5fc55b418d816e 0x5fe38b89bb0d2e 0x9bc01b882f0ebd 0x91c072895d031a) (w 0x10643af40378e9e 0xa4c587818d00b2 0x1d3c1ed857f006e 0x1c5c14c824702fe)) (q (w 0x2940668a80806f 0xd7423489e282ff 0xfcc2218327001a 0x1bc20c8b9707e2) (w 0x8662b5855f0ebe 0x178c4468339131d 0x6341f983271306 0x99e221800d08e6))) (q (q (w 0x99c5138b7712d5 0xccc1fa4267831a 0x1d7c0c682670892 0xa0c0b8817b0ef2) (w 0x8e410c874f01aa 0x15a42b5824b0c8a 0x247210cc18d0abe 0x9b44b58267824a)) (q (w 0x63437280370432 0x4a10cc6e500de 0x9ba13cc31504f2 0x1de41d9814502fe) (w 0xdc372855f0af6 0xe32145c2650d2e 0x1a5c145827902fe 0x86401b841904ca)))) (q (q (q (w 0x19420bfc75f07b6 0x5fc3a7875f0b96 0x1d24059417f806e 0x11fc2618a088433) (w 0x99406f874e84f3 0xa2e01b86970ebe 0x1d7c14585cb0f29 0xad6092891e8517)) (q (w 0xde14580370dca 0x9ca070c37501c1 0xc7a145c8cd14ce 0x22a443d42c98d9e) (w 0xb7e224832885a7 0xc7a181c24308a9 0x6a218bc0bb016a 0x3443d387c901da))) (q (q (w 0x1fdc57082ef018e 0x514563437582f6 0xe4e524878e8703 0xfda1e7c2c71291) (w 0xf9621d85a10dda 0x2cc21f4c8f30b81 0x8ec3da8283040a 0xfee015878c87e7)) (q (w 0x19921ffc299012d 0x38c18f42998532 0x124146440581ca 0x10c408744558096) (w 0x25a170c2e10863 0x79c13044599376 0x124e1668ad908e7 0x14e3a7805302fd))))) (q (q (q (q (w 0x1d0a0bfc02b0e81 0x171c29744d98056 0x2c7403f44f18ba6 0x13d60b484c508fe) (w 0x2bc2296c5d50e11 0x16fc227452f815e 0x269415185471616 0x2842227c47f098a)) (q (w 0x2a8a2a1c1991612 0x8ba2a3c25d0152 0x27d414b422f8d6a 0x72423f856f10be) (w 0xa5e04e84f5039a 0xb620d1c5090345 0x2a3c53c822f06e6 0x131423f82a30322))) (q (q (w 0xdce2278a8e85b3 0x28443ff829706dd 0x11fc278889b06ce 0x171c2e681f7098a) (w 0x21f42a18352852f 0xa5c0ca852b042a 0xa5e15088bb0836 0x5a41b380070425)) (q (w 0x283403f87fb03ea 0x1fe262847f0ade 0xdc40e6859d10bd 0x6641a981a3063e) (w 0x12e425b8331066a 0x11fc2b7829700fe 0x17342e9809d098a 0xa8426288710b8e)))) (q (q (q (w 0xdcc16c407f8a5a 0x1fe296807f1582 0x15a43928409045d 0x2cac2dd828f0347) (w 0x1af40c882a30ade 0x68c1464213899a 0x644151856f051e 0xc220d1c4cd0d7a)) (q (w 0x8be0c881f70ade 0xa5e0f9830b0119 0x76c0b782b91641 0x1d45a68099052e) (w 0x2abc0dc81bf0092 0x276c0c881f7045e 0x15a452d83910776 0x68c10a889b0e4a))) (q (q (w 0xa8c266807f0426 0x2e1c14b820c80eb 0xa8c0fb822f0372 0xedc1d681a30322) (w 0x133435e840906a6 0x1cdc54e87a900ae 0x1334151819100ea 0x2a4203ac41d0e12)) (q (w 0x1d426684a30556 0x1aac05283e480eb 0x266484814d121e 0x2620b7c02b0e0d) (w 0x5c442e409989da 0x17543ad41a3917e 0x84e20282c8841b 0x93c34d4215806a)))))))) (q (q (q (q (q (q (q (w 0x1692117c4050426 0x1f7a14bc25d0a9e 0xa8e10980190332 0x209a155c6b31041) (w 0xae6123882b10c2 0x189a00cc0b70031 0x1adc15c80191626 0x1d840fb824710c2)) (q (w 0x1d7a00cc7410b8e 0x1d0400c82b98056 0x21c4155822e8033 0x6600c841b07b6) (w 0x136a081c103021d 0x33c0d1876108c6 0xc9c1fa856b0eae 0x106c3a0814d1006))) (q (q (w 0x2bc05286db0132 0x53448786ab0876 0x14b400c80970db6 0x1d4c10684ed00ea) (w 0xa843dd85d500fe 0x11143b340198a5a 0x1fe1d1842e80eb 0xaea00cc5d30031)) (q (w 0x684141410f8496 0xf6c20d83ee8343 0x3424883288347 0xa862ef89cc845f) (w 0x14414083030509 0xf7404d42ab84ea 0x209424287e28137 0x178c36d42bb89da)))) (q (q (q (w 0x1a1405f83f7064e 0xb2605085830672 0x2fc3fa82a71141 0x13240cd42d9924e) (w 0xb2416c8325063e 0x160c00c82750ade 0x16e420640a18142 0x1640d184c1066e)) (q (w 0x1c2b783db0cf6 0x26fc2b58a0480b3 0x1b6c56587408337 0x16140cd80a50032) (w 0x160c0508007098a 0x131405080590337 0x19ec2e3840c80b3 0x159c1f783370336))) (q (q (w 0x1314050800700b2 0x16606f8868800f 0x1fca0d1c56f0fe5 0x66a003c56f000e) (w 0x68c050800706a2 0x912003c0970baa 0x282c3a940a18026 0x21a401b843b0eb6)) (q (w 0x174c2e685c71176 0x1c2c185d5054e 0x5c0504007812e 0x2863f18752806f) (w 0x16600c85c700b1 0x1c02c841b0e81 0x87c0a4892480b3 0x1c20e80588337))))) (q (q (q (q (w 0x16605e8096800f 0x640038a4910d9 0x661e4865c800f 0x144301892d1595) (w 0x354141817304ea 0x18144d640bd8476 0xb3458285a48347 0x8ec59380bc848b)) (q (w 0xa9e1548096817b 0x2e3a154c2dd012d 0xde41f740098012 0x59416d826a8593) (w 0xb66486809682cb 0xb7603280af01e9 0xc0e36d85cb0dcd 0x1b72184c0cd0965))) (q (q (w 0xc2e37183030f56 0x2144044804d1745 0x2a22192c14300f6 0x99404b43298176) (w 0x92e125809684cb 0xd9e28a89510a81 0xb1c11e893d0a8d 0x1e0a1b7c58b0582)) (q (w 0xcfc5b843738056 0x79e0f388ea8723 0xe8e13183c106c1 0x25a172c2e5012d) (w 0x9ac04b415982b2 0x9be137809684d7 0x25a136c26d012d 0xb5c04b429d853a)))) (q (q (q (w 0xb6e16d809685af 0x25a138c271012d 0x2e404b427384e6 0x2de05b80968173) (w 0x25a05fc0bf012d 0x57c04b42a5854a 0xa6e14d809682bf 0x25a123c247012d)) (q (w 0x58404b42498492 0x59e0b3809682c3 0x25a0b4c25102d1 0x23d404b426984d2) (w 0xede4668096875b 0x25a14ac295012d 0x265c04b43bb9322 0xf9648c809687bb))) (q (q (w 0x25a1f7c943012d 0x283c04b4409897e 0x10765148096881b 0x25a227c805012d) (w 0x94455944858fa2 0x12fe56780968923 0x25a260c507012d 0x25b404b44c5961e)) (q (w 0x133656480968993 0x25a278c819012d 0xf9c04b42e785ce 0x13d61288b5a87cf) (w 0x25a283c7cf012d 0x27404b45438c7e 0xaf615e8096813b 0x3021efc3df012d)))))) (q (q (q (q (q (w 0x2e1404b40c184a2 0x15162a2809684a3 0x25a2a3c665012d 0x14c04b45498ce6) (w 0xa2e145809680a7 0x25a087c10f012d 0x9e404b418d831a 0xa6614c809684f3)) (q (w 0xd7a04bc165012d 0x1b20b2c39d0742 0xd7a036c5310b02 0x9821d0c1ab115e) (w 0x1ac1b4455d828e 0x15be2eb874a86d3 0xda195c32b01ed 0x29522c1c44708a2))) (q (q (w 0x86c4314585815e 0xac44a886608b3b 0x2b6455a853d09c6 0x162c3c288ab11fe) (w 0x1174232834e8b73 0x159c35684ba869f 0x29bc29387370ac2 0x1f8a25dc34b08de)) (q (w 0xf6c16445678586 0x15dc4d942c98832 0x16fe2c58ad68b77 0x177e53485ff080d) (w 0xb822ffc2c31689 0x51c3c442e1839a 0x13f61c384fc8c03 0x2b32302c23904dd)))) (q (q (q (w 0x2a2c2d4858f09da 0x92444046118b4e 0x158c0a684fc8c4f 0x1c120e1c1c31122) (w 0x51c0a585530a22 0x19ba27ec26104ba 0x65c2924511824e 0x14962ad89ae832f)) (q (w 0xeea2adc9a90ea1 0x1744f7463f880a 0x2a0c33f41f983f2 0x103432080c30176) (w 0x15fc31688871112 0x124c5c68606881b 0x179c2e886e50b16 0x3e406580c500ca))) (q (q (w 0xca433f81251506 0xb4c36e8351090a 0x1ec4369840d0672 0x1b5434e86df0efe) (w 0x2942eb86e30832 0x1fac2bf86d285a7 0xc2a206c0c3019a 0xca43728a4d0af6)) (q (w 0x3cc092867f0ba2 0xb4c22b840b081a 0x2942eb841907b6 0xf6c08083f10606) (w 0x1e141a741018832 0xc2c2c5850d1196 0x1b8c36a86df0606 0x175c47d86e50dba))))) (q (q (q (q (w 0xf6c20c81011106 0xc2c20588ca85a7 0x29436e86e30606 0xf6c20c88830bae) (w 0x3ca185c2d30202 0x198c23b8123081a 0x204c2258327117a 0xb4c052830b0dca)) (q (w 0x175c371810108d2 0x4945bd41018832 0xb7454b42d185a2 0xb4433f8459059a) (w 0xbc41eb82370682 0x2ae423186d305f2 0x1b7c45388c5019e 0x40436c86130daa))) (q (q (w 0x14043df42d18606 0xbe417882370676 0x28f44818a2308c6 0x162c2d38387118a) (w 0x184c18182d115b2 0x40436c86df0daa 0x2a421941018db6 0x11444eb42d1815e)) (q (w 0xb8c0958b4485a7 0x1140c1430388a6 0xd9c4b2827e8617 0x11941b243298a1a) (w 0x7fc13f436788ba 0x38c20b41ff92a2 0xf4a1ebc57f07c6 0xf4e286854d13ba)))) (q (q (q (w 0x1e4a206c1e90859 0x2c8c3fb442d9492 0x18c435c42f585ea 0x117c1d244338c52) (w 0x4021d2c39d0a2e 0x1fe454d444b89e2 0x8f411f814b09fa 0x13c612e82610aa6)) (q (w 0x31e06380d10bb5 0x34625c8b290979 0x40227ec04506b9 0xaa413941c18382) (w 0x184e129826c8a2f 0x9b2320c2bd0c7d 0x58408046458ad2 0x1a62323c75302c3))) (q (q (w 0x9ba327c6830f36 0xbec1dd46518496 0x19562b2826c8777 0x3be21d80ef07e9) (w 0x27cc50b84610805 0x1d4a32cc5a70b52 0x88403688ed09da 0x19862e387608cbb)) (q (w 0x211a0dec1bd0201 0x12dc25c833902e2 0xac44cf44b781aa 0x25f416983368563) (w 0xcde22983030256 0x3d456180410df1 0x2b41628aad0f92 0x2dfc19b86890162))))))) (q (q (q (q (q (q (w 0x1d5c42e806f0336 0xb0c0bf84830e3e 0x2c60a689070cde 0x10c2045c02d0115) (w 0x734172807b0916 0xb9601586868337 0xcde27c826312dd 0xc7a218ca450e31)) (q (w 0xc7a245c6850bae 0xa9408044f98ba6 0x2b455f83f4854b 0x1c50f4663814a) (w 0xa262af82888ccb 0x1512117c0bb045d 0xf8c2914545848e 0x147e26e851e87c7))) (q (q (w 0x7fa0fbc1f707bd 0x15d406841ff8406 0x80e20282a281a3 0xfa151c3450749) (w 0x8ac080403f88f6 0x8b611681008457 0x4020adc15b0201 0x89c080415982b2)) (q (w 0x8ce1198100844f 0x40211ac2350201 0x133c080434589a2 0xf7e2638100874b) (w 0x402263c4cb0201 0x1cc080429f853e 0x1c6038810080e7 0x4020afc15f0201)))) (q (q (q (w 0x624080429b8536 0x62e0c581008313 0x4020c9c1930201 0x57408041918322) (w 0x58e0b1810082bb 0x4020dac1b50201 0xa9c080418f831e 0x6e60dc8100854f)) (q (w 0x4020dbc1b70201 0x6ec08041bf837e 0x6760cf819c8203 0x5a20b5c19f02d5) (w 0x67c26b4169833e 0x67e0cf84d48377 0xa52265c4dd0c1d 0x30c5ae4295857a))) (q (q (w 0xb343008ad8899f 0x2684120895289a3 0x8041d981df0612 0x58424e42018356) (w 0x12740fa816889ab 0x8d40df41698932 0x1266062865a83eb 0x127225ec1910979)) (q (w 0x1ff413043818702 0x153c42d44d794be 0x13ac2d485a50876 0x135e26b8145093e) (w 0x2bd225ec57d0979 0x2dfc55d88910082 0x148e037814d10ba 0x9842a985a10911))))) (q (q (q (q (w 0x1a7c5a945a184be 0x223a307c1ad0352 0x13e436346738312 0xf541e8865689f3) (w 0x1cb419f84e10282 0x8c4cd81aa8283 0x14a011c27500a2 0x175c3af44e1854a)) (q (w 0xcfc16e8a928cf7 0x7c12f467f808a 0x122a00fc0af01ea 0xb601681b50dae) (w 0x22fa0dac29f03e9 0x15620fac191053e 0xa7c147455987b6 0xd4c02b866a8d03))) (q (q (w 0xd4e25e82fb053e 0x12c2335c5cb0f25 0xefc01046858c42 0x196c2f486290c42) (w 0x2442010c06500be 0x8e412482810452 0x244023808c8453 0x23602c8516808f)) (q (w 0x2042048c4750625 0x154406a8839094e 0x88c2798aea88eb 0x179431e860b0882) (w 0xefc31442238752 0x1841b085e10782 0x29405483f7064e 0xd8616e806f01ea)))) (q (q (q (w 0x6640ed80fd0915 0x25fc27b40fd832a 0x28fc3bf80d70f3e 0x6565a884631572) (w 0x22d43a787970ef1 0xf542ab45178f1a 0x1ecc00f80d68bcb 0xb041bf8603019e)) (q (w 0x1dfc2d68a3f0b16 0x644579460b88c6 0x145c0ca829f0c7b 0x143400f802b0e2e) (w 0x182c0678a230f66 0x16b4231872914ae 0x2d0a00fc3f90a62 0x17e406b800100ce))) (q (q (w 0x35e0b181b880cf 0xd3a0cac443006d 0x232c3c282f7039e 0xd3e2c5850d0f56) (w 0x110e0c780e50519 0x8fc56180410ecd 0x534556815301ea 0x203a0a9c85d00de)) (q (w 0x1d9c29c8517808a 0x1bc2a98ac30912 0x54c05780a910ba 0x14e60a68925043e) (w 0x14e43f780b10bb1 0x249410f8153014a 0x16b42c087570e3e 0x159a058c14d0eb6)))))) (q (q (q (q (q (w 0x2ec39d4539828a 0x114419883f68acf 0x11fc0b1884a8663 0xc0431f416387be) (w 0x182e48487528bf3 0x9b231fc33510d5 0x24da34dc3f10fd2 0x155a34ec2f7163e)) (q (w 0x18b427c43d387a6 0xf6c4ff44f9965a 0xa44108819c8c5b 0x67612780e30dae) (w 0xa341498305037d 0xc161be86308423 0x22da227c161089d 0x147c29d4631858e))) (q (q (w 0x29ec4b941338266 0x1a7e5b287608a3f 0x196a108c2110379 0xdb45cd46a18e5a) (w 0x22742d987bd1156 0x25f2353c58b08f6 0x6242a246ab86f2 0x16ea356c2db03c6)) (q (w 0xa7c22145bb86aa 0x5640e044438602 0x62e0c5804b03b6 0x1abe1d281610941) (w 0x50201dc6210075 0x27844db835f081e 0x50623d833f096a 0x12141f8838d0329)))) (q (q (q (w 0x62e0c581b8832b 0x5c009800d0915 0x4e22a81b6801b 0x57403d822d03f5) (w 0x5760af826e802f 0x7ee0c78071036d 0xa6c0c780e50a8d 0x120c2698100845b)) (q (w 0x6fc0b084d2871b 0x10942134485836e 0x1f40408036884f 0xda023c047011e) (w 0x20602383cb078e 0xf841aa843913bd 0x15dc1b8836b0b2e 0xdae0b888e0811f))) (q (q (w 0x1e8a1e3c2070305 0x36e1a180db0302 0x5a0c0c171036d 0x8cc58d40178a0a) (w 0xf2c33981be8797 0x15e4356844a87c3 0x97441480f28873 0x18c41668acc8a0b)) (q (w 0x2ac2339c7e70f92 0x1c22273c42709ce 0x12de23f809d096e 0x34402680570421) (w 0x15d423f83df069a 0xe3c3d040578322 0xc1c59b891481a3 0x2db414442118392))))) (q (q (q (q (w 0x84414687c3129a 0x16b447442118aca 0x2e447782708513 0x5c40cd88808173) (w 0x15ac12489a1082e 0xc1e2bb82390ad2 0xaac17682f30c05 0xd36441800c8557)) (q (w 0x2c32124c2490b35 0x218c40785410376 0x160411083c300da 0x3b42f7869080db) (w 0x24b2063c749018e 0x291415580f505da 0x14fc0994221819a 0x90c04a82828267))) (q (q (w 0xaae11d8b268487 0x7a62d381e90b45 0xc7a1eec32707b9 0x122a039c07100e6) (w 0x2e00a800b0022 0x1014123829b02b9 0x89c09f839e8023 0x17e200ac00b0456)) (q (w 0x57612386ad05b2 0xe2a1cfc5c30ebd 0xc24337453f8256 0xd54026853f0e12) (w 0x2154344404d8286 0x13602683558e12 0xe2e02780490715 0xdc05a809f0221)))) (q (q (q (w 0x4ac1c5808f01ce 0x1c242c183090cde 0x541cf804d082e 0xe7c1aa857707b6) (w 0x23e360894c809b 0x105c1dc83b5064a 0x23a04fc00b0aee 0x11c04483af00f6)) (q (w 0x2c1b8804f0092 0xbf425484e6808f 0xfcc54582450a96 0x27c02380e70126) (w 0x19bc0b882330256 0x268416e82eb05da 0x1a240668a450612 0xf6c2bb87570eaa))) (q (q (w 0x215411d839900a2 0x1d6c1cf804d0e12 0x1cc1f040478b96 0x12cc1bd866f09a6) (w 0x2a0c34485830176 0x30c005829f0b02 0xf8c00a85bb063e 0x11c22183010aee)) (q (w 0x1cc03b83b0802b 0x84414840498466 0x19ba026c00b0aee 0x2a0c25986890092) (w 0x38c20280c3002a 0x11c180829f009a 0x172c3af40158b96 0x2532024c5c3008f))))))))) (q (q (q (q (q (q (q (q (w 0x584050404f827e 0x141c13782c3028a 0x105a044c0b70496 0x5c43d1833900aa) (w 0x8cc0448073090a 0x1c2406683090cde 0x15dc2c080490eaa 0x5415285cb07b6)) (q (w 0xa942bb815c8093 0x1243ad40558016 0x5600a80550b96 0xf7c1bc838112f9) (w 0xbac0b883e88093 0x105c06187b51022 0xf6c2bb85270696 0x2ac454587ca811f))) (q (q (w 0x27e05281868127 0xdc16082d303aa 0xf0404984210b1a 0x14a40e8888f077e) (w 0xbac09585c10a16 0xbcc17689a10cde 0x1d6c2518309148a 0x2154344823b0eae)) (q (w 0x170c3af85770016 0xb4a050c015011e 0x19bc0ea812b013e 0xc2452282f31342) (w 0xb0c04fc23b0eae 0x1d4c27688ad0ac6 0x165c02482c1006e 0x160c05085610b12)))) (q (q (q (w 0x1d7c04788550d12 0x144251875b0e12 0xde2e580150b86 0x215c1a8824f0915) (w 0x6442bb8405082e 0x23e02d81b68093 0x16c039851101ed 0x42c115815b036e)) (q (w 0xa342b485290186 0x7d402486d7079a 0x6441ed8301053e 0x172c0058037002a) (w 0x64c1a88626806f 0x10740ac826d0c8a 0x23415480590b06 0x12600582a507b6))) (q (q (w 0x56432a8527009d 0x23415480590092 0x13e01b82a5002a 0x58416188ad0ea5) (w 0x8e42a7826f04da 0x29c5b980a183e2 0x334079816d014a 0x1c243af8689024a)) (q (w 0xdc15280510946 0x1d6c02780150b86 0x122c05f8010809f 0xa6c11686d70a8e) (w 0x220c0ca40118322 0x15dc20c856d1716 0x44027800b07b6 0x462e48015006e))))) (q (q (q (q (w 0x210200ac2311021 0x2ec1bd40378822 0xaac2c28220809f 0x1c2403780bb8476) (w 0x44028839f0eae 0x44623f84d681cf 0x42c16181d30205 0x11fc1bd833509ae)) (q (w 0x5a2081c00b07b6 0xef419384790052 0xc4440785e30192 0x13419c8143061e) (w 0x67c1ed8577082e 0xa618085810022 0x128410b83af0115 0xb843ff85090a4a))) (q (q (w 0x1a2403b858308a2 0x2944be83351506 0x3dc07a83350246 0xa4061840501c6) (w 0x19743a9866f0602 0x16040cf875515a6 0x1bc3ad839f0b3e 0x18da014c0e70022)) (q (w 0x3dc05480cb0a46 0x136037885900c6 0x22e18b858312f9 0xf6c20b834b06a2) (w 0x4443a940c98aee 0x32434482cf1212 0x105c19c85e3064e 0x1d6c1cf83db0aee)))) (q (q (q (w 0x17fa064c0290022 0x1d4c25d89090b06 0x1dc17081030376 0x294056866f0d12) (w 0x3dc07a8123024e 0x324061840501c6 0xe7c2c0806f0052 0x1724008875b01ce)) (q (w 0xde0b680368053 0x5ec06d82430431 0x178c2c183dc80ef 0x2882064c3390696) (w 0x6a40b58171050e 0x240cd8271028a 0x1d540648417060e 0xf6c06680f500ee))) (q (q (w 0xaa4082806f0e3e 0x1974337812b00b2 0x4438485c90eb6 0xa414485770ebe) (w 0x99c34440098016 0x1c24037800900ef 0x116434440098022 0xeb2064c0290012)) (q (w 0x2403780c9099e 0x262e580110052 0x46004846b073d 0xa6004846b0e11) (w 0x27c08084a309a5 0xb0c16681450906 0x1f9c3e4867300e2 0x1d5c2c080a5062e)))))) (q (q (q (q (q (w 0xbcc16e88530d12 0x26840b8893705da 0x12cc33782330476 0x1634111409f819a) (w 0x54445687e30c22 0x1aac16987530586 0xbb4337812b013e 0x160c16e84b305e6)) (q (w 0x1d6c34480cd126e 0xa411d88530eae 0x11bc236800d08d6 0xa62e480110012) (w 0x122a04fc6d70425 0x1412064c4050fa6 0x1a2416780ad024a 0xc0406483330116))) (q (q (w 0x11ac2bb829f0886 0x24237846d001a 0xa62e480290022 0xd5c13789390c8d) (w 0x26843d182390aa6 0x16043aa848502e2 0x26d405280cd01ee 0x17ec050408b8eb6)) (q (w 0x128c02486890d86 0x26d40b680a50116 0x1cc11980cd0e3e 0xc2433782a50112) (w 0x11bc01480550e12 0x24235875b0022 0x16f415483ca8023 0x19bc00881250d12)))) (q (q (q (w 0xa9402a87090612 0x1724004846b0052 0x16415482d28023 0x126298895e8053) (w 0x1d7c51b83270cc5 0x1d4c0a6852309ca 0xf2422885f70d56 0x2a406680cb0d12)) (q (w 0x3dc03180a5015a 0x11b400683db10b2 0x1bc38f875708de 0x156004846b0022) (w 0x22e0b8859d11ed 0x97421a82c30229 0x22c2f58239049a 0x3d406687090602))) (q (q (w 0x1bc0528317016a 0x11b4006807d08a2 0x182a03ec46b08de 0x1f416986ab0586) (w 0x11443af85c90eb6 0x49c344866f0b86 0x3402a8123024a 0x11ac008846f08da)) (q (w 0xeb438440558012 0x1bc07b80c3019a 0x154004846b0022 0x1a24014866e8023) (w 0x440918125024e 0x11b4006846b00aa 0x71a004c00908de 0xf2431140118562))))) (q (q (q (q (w 0x30431640298692 0xf7c24d405589ea 0x271401a805480fb 0x15c400383db0836) (w 0x5e174801680ab 0x15c4003800f0339 0x22e18b83f0801f 0x1d6a050c1b11065)) (q (w 0x1c3aa84151196 0x174c1c484570b9a 0x157205ac00b0876 0xd0c29740c1859a) (w 0x2d433040c9867a 0x36e5248714816b 0x1d72073c027065d 0x26c406d40b5816a))) (q (q (w 0xf6c21d803501b7 0x40605a80358832 0x40e23384690591 0x10ec08188ad0ed5) (w 0x17443c882cf0b16 0x1e2c05a86950202 0xf6c02780da8203 0x64404f40db8832)) (q (w 0x104c19c892b0eee 0x1c542bf829f1116 0x40c117876b1492 0x106401a846908ce) (w 0xd63c5843b07b6 0xd2c245820f01ad 0x12f409e86d70972 0x27e2bf847f0322)))) (q (q (q (w 0x35e36b819113f9 0x2d43c980350201 0x27e1ef809e806b 0xd605a85cb0069) (w 0x1e4c080843b01b5 0x2d421d8103016a 0x1e2c20c80988203 0x22a085c5d10f22)) (q (w 0x42c3b5411187d6 0x172c01a80b50202 0x175405a85d7016a 0x111c0064035816a) (w 0x254c0d540b588a2 0xd43dc87928203 0x1d742e88791059e 0x42e3ae86950b96))) (q (q (w 0xf6c03980e301ad 0x36a06bc57f0832 0x282c3b540db8206 0x17443c8803501b6) (w 0x42c3ae844d0f16 0x76a06dc75d0cd6 0x2c0f1410b8016 0x4fe005888e822b)) (q (w 0x2e420a1c00b05f5 0x2c15e415d8016 0x65600581ec82d3 0xeea0cdc00b0a89) (w 0x2c14a419d8016 0x74e00583528363 0x19020edc00b0871 0x2c2b341e38016))))))) (q (q (q (q (q (q (w 0x83e00584f883db 0x62a108c00b0451 0x2c07e418b8016 0x2e00586ac81fb) (w 0x36e3ae85d701b5 0x6aa109c233036d 0x36a0bbc17703fe 0x2a5433241ff8836)) (q (w 0x101202ac05503d6 0x1bf431581ed0c7e 0x1c3aa841500aa 0x292438487610eb6) (w 0x3202ac5cd0ec2 0x7ae23481030892 0x36c0ff85d500a9 0x1d4c50587ba80ab))) (q (q (w 0x1542ea875b0ec2 0x36c2e380db006a 0x1565248760806b 0xd606d85d30069) (w 0xcfc286836b13ed 0x72429581d281b7 0x15f40c888330972 0x1dda0e4c47f07be)) (q (w 0xd43a681c916ca 0x1d320e9c78b0f26 0xa7c3c980350c7a 0x74c3b58ae70eee) (w 0x1e4c3c5842d0e2a 0x1d720e9c0350e9a 0x2b45a341ed8ba2 0x14d40a587f083ff)))) (q (q (q (w 0x10f421f836503fe 0x19e23180668297 0x2ae20ffc3831601 0x52c0ff8ab1084a) (w 0xd43a6806f0756 0x1e2c3c987350f02 0x74e0e981ed0f22 0x7fe289845f1155)) (q (w 0x1ee410bc1ed0f21 0x1d3210cc1d30f26 0x88601a879308c6 0x8841d5837f0f95) (w 0x1e4c3a687810e6a 0xb3416380350f16 0x74c0e58219042e 0x85c3c9858b0f16))) (q (q (w 0x72e01a874d147a 0x72c0e9c5cb0eb9 0x3d412c89248397 0xa7c02b421780de) (w 0x86612c890e80af 0x13ac03ec47f00f9 0x1d742eb81ca8443 0xc409c80dc8397)) (q (w 0x122a018c11702c6 0x3ec21540a38146 0x17443c840dd88b6 0x126c115850881f7) (w 0x292438441398382 0x8ae2e884148453 0x8c62868b6f0f55 0x1d5201ac0350e81))))) (q (q (q (q (w 0xd45b281cb000e 0x17543ad81cb10da 0x9642d440358396 0x174c01a4243921e) (w 0x17543a040358396 0x8ae11587088397 0x1d52126c1250d11 0x1a12143c0070baa)) (q (w 0x81c25742898a6a 0xaae06f8716852b 0xc41fa8481022d 0x12c2018c45307b6) (w 0x75400a42b1808a 0x5613a80510c06 0x2792018c03102fd 0x114c43241d583c2))) (q (q (w 0x1c1c0e48742857b 0x23c07c42c98e8a 0x27a047c25f028a 0xd7a04fc1c9053e) (w 0x23a0e4c34300be 0x30c11982930472 0x494541808f8cde 0x6442be80ad06d2)) (q (w 0x125c0474293853e 0xa7c0c8857d01e6 0xc9c45e866e811f 0x114c018897d0256) (w 0xb8c0bf875b014a 0x122c11c890a8063 0x5140ad807b04be 0x1cc1e581b70286)))) (q (q (q (w 0x48c093866f0466 0x1a241718031011e 0x6440bf86d70526 0x160404f85d9053e) (w 0x1543848755006a 0x32422e82ac8063 0x14ec1af80c3070a 0x1ac45e84b3092e)) (q (w 0x7420adc50d0786 0x18a44cf83c10652 0x196c22e84650816 0x3e406180c5055a) (w 0x56c28680ad1506 0x5c403981be83a3 0x115c13f84d307ae 0x1f842d98017064a))) (q (q (w 0x5e1e582eb0286 0x74434482e30256 0x5fc0ad866f0466 0xd438f87570b02) (w 0xa7c3ad850d0946 0x1c7c06d834e8257 0xb8c119801682b7 0x49409386890cde)) (q (w 0x1d7c0bf812b0246 0xd42c0829f02b6 0xc43ad850d0946 0x5e02a87090ec2) (w 0xe6c018c0430051 0x25f419385e31356 0x294056868908a6 0x1bc4ac885901ee)))))) (q (q (q (q (q (w 0x934021c17f0056 0x161430c84f680ab 0x20dc3bf85130b22 0x46c08e85b70b6a) (w 0x93c21a84168257 0x50c2f18a2d0672 0x1ec19382bf01fa 0x29408b897d0226)) (q (w 0x1d4c23f812b01ea 0x292438480b1080a 0x256422983db0606 0x1b4337875700de) (w 0x1d6c3aa817f0af6 0xb8c01a80430246 0x1d8400b875f00aa 0x1560568b7c8087))) (q (q (w 0x27bc1b28457055d 0xd0c19e83c1082e 0xc9c2f189ab0672 0x30c22983db12fa) (w 0x1bc42c80f7014a 0x1d5c1ba87090afe 0x5fc02a868912b2 0x32422e82ae80db)) (q (w 0x25f41e083270bc6 0x4ac07a80a5057a 0x154344806f08a6 0x25643ab806d02fe) (w 0x1d6c3b0875f0086 0x144c0144043802e 0xfe4090804d0196 0x1bc07b875710b2)))) (q (q (q (w 0x95c2f2402992b2 0x7e43b3813706ca 0xa43a083ab00ba 0x3dc05485231492) (w 0xe8c4ac806310b2 0xa63ab806f0b16 0x14cc29b821715b1 0xce420b84571156)) (q (w 0x25f443283270bc6 0x1bc07a80a507b6 0x179c15881a8809b 0x169c30382590c3e) (w 0x13202ec959079e 0x17421d804f080a 0x2e3416e80f50152 0xb0403789590256))) (q (q (w 0x1d5c02a86890b16 0x1d54384857d0052 0x1d6c52480b10ea6 0x69c57f4029806a) (w 0x7c3a0404d843a 0x203a014c75b0052 0x108c0648ab1073a 0x18c42c80a900ba)) (q (w 0x47c2c5806f12b2 0xa456987ab1196 0xb041d18055009a 0x1d843ab80430b16) (w 0x5e00b806f0eb6 0x1a5a014c5990ef1 0x5b400c404385ca 0x6611d818501aa))))) (q (q (q (q (w 0x13b415d843b0431 0x21d43a980a507e2 0xa7c02b8301011e 0xd4004817f0ebe) (w 0x1c7c00c87090322 0xd43ad80090e82 0x19fc019406d8eaa 0x1edc0548811040a)) (q (w 0x24a2019c18501aa 0x142c294853d027e 0x1a2426d8457079a 0x30c276885305ba) (w 0xc0414687530472 0x1d5c14f805703ea 0x240bf875f0e82 0xcc3848191006a))) (q (q (w 0x160420f806d0246 0x243a0871f0eb6 0x15e3aa8035002e 0x1b619d83bf101d) (w 0x2cd203dc14b0ca5 0x1bc40783a10682 0x68c03085e8811f 0x149c04783c106ca)) (q (w 0x10ec2c180a9079e 0x33c1b082dd01ea 0x1d5c03d8689147a 0x1d4c23f806f0e3e) (w 0x1d7c3aa85750132 0x1b42c0841f02fe 0x5c004874100ae 0xd9202bc0350eb6)))) (q (q (q (w 0xc8c50083d514f6 0x2b1423a883913de 0x18619f816d01aa 0x1ee05682cf0a09) (w 0x29432c88751085 0x14140fe8189019e 0x1a241e582c3027e 0x1d6c14f830100f6)) (q (w 0x5fc3af87410e3e 0x18438480350012 0x5fc3af871f0eae 0x1d0419f88790cde) (w 0x18601a875b0012 0x28041ea82c10a3d 0x11d441c832306da 0x1ee19f80d50f6e))) (q (q (w 0x1692047c55508e1 0x21dc191835f0a66 0x23c12e80eb01e2 0x8cc14f89410586) (w 0xcfc43c866f0b02 0x5fc3af807b0e12 0x1d5c38f80090e82 0x18409180350eb6)) (q (w 0x2402b8581083e 0x68a030c035002e 0x23e16e88df07aa 0x1b440783c1019e) (w 0xcfc0308b6b0132 0x1d040bf875f00ae 0x107c3ad87570e3e 0xd42c080170012)))))))) (q (q (q (q (q (q (w 0x15e2e8861a802f 0x3dc054805f0541 0x1652030c2dd01e6 0x57438b40b18af6) (w 0x2941fb813b05be 0x30c00680f30892 0x22145c5888908d2 0x233c0db40eb8832)) (q (w 0xa7c11986d70406 0x1c5c33b88830322 0x16c19388130ef2 0xce443c835f06b6) (w 0x106402b80b101d6 0xc407c40fd87b6 0xc61df835900c2 0x18609d8a5d0d2d))) (q (q (w 0x3cc5128137814a 0x80a09fc3db0832 0x35c04186d700f2 0xd440c8829f0262) (w 0x17443bc87170cee 0x30c0348a41001a 0x15c05880eb027e 0x106407e83bd0786)) (q (w 0x1134045407987b6 0xfac07ec6970107 0x17443bc8717024a 0x5c02b83db0832) (w 0x1d3a03cc01700f2 0x5c03c813f8ba2 0x52e2e8801680f3 0x203c2f1814d0075)))) (q (q (q (w 0x32c19c876713de 0x216407b80eb0152 0xee037895900c6 0xfac01d812501f9) (w 0x10641ed80570e2e 0x1e43bc874f0af6 0x5201dc14b002e 0x5b410582f506de)) (q (w 0x8202bc58b0582 0x10f445688890672 0x153c11f80c3087e 0x2a0c07c84910162) (w 0x2b4167885510a6 0x3cc24c860280f3 0x1a32075c63101f2 0x3f61ed841914ba))) (q (q (w 0x344ba84210125 0xb1c12a8259156a 0x24f42768a0b05be 0xfac36b868b0916) (w 0x1a0c0c8829f013e 0xf6c44180a50b16 0x3f4049ca5d0832 0x2e3416080eb014a)) (q (w 0x1e41ed858b00ae 0x2a4427415b8832 0x82c4da8a451342 0x1c620bfc23b02da) (w 0x1a64226817f0222 0x106403c815b0ef6 0x27c49d407987b6 0x167c03c80510e4e))))) (q (q (q (q (w 0x61c166801480f3 0xc9c27e40158fce 0x2a407883f71526 0xbb42268015014a) (w 0x268434c82dd05e6 0x8ec52480cd148a 0xc540404015824a 0xa7c18b823301ae)) (q (w 0x1c3434680fd0ce2 0x1682078c0b10832 0x1a2c0db8a0b028a 0xa7c04f823301ae) (w 0x3f6341865f0322 0x1c618a80710101 0x106433382330116 0x1134088844d07b6))) (q (q (w 0x2061ed841901fa 0x2e3404080a50125 0x2061ed84190b16 0xa7c11980d7036d) (w 0x1c6433c808b8322 0x2c407880810036 0x10640938125002a 0x28200ac0790246)) (q (w 0x11fc1ef8239080a 0x15fc0c8866902c6 0x144393873d1276 0x3aa00ac59f002a) (w 0xb1c583860305a2 0x15c164893d09da 0x1d442c582c10e36 0x11744584057802a)))) (q (q (q (w 0x49c33682230796 0xb0c1638b070d0e 0x24f42768a0b0c86 0x162c16082c9053e) (w 0x1d4438d8a490e0e 0xec00b801500ae 0x11241a6868c802b 0xf6c2008609089a)) (q (w 0x216405280ad0832 0x2a4421805c80af 0x1bc16e80f5014a 0x134160812b07b6) (w 0x15c03789590b16 0x5400b84190132 0x20c34c40798076 0x2ec38c83eb024a))) (q (q (w 0x10641ed80790ef6 0x5402b806f12b2 0x109a02bc0170076 0x11422081a904ae) (w 0x4d42f086350962 0x256430186070c3a 0xada022c0a900de 0x8f43bf82f10232)) (q (w 0x17203cc58b058e 0x1bc1d182c1008a 0xc44d540458152 0x13ac24f83270bc6) (w 0x11fc4488563028a 0x2a42918743008a 0x2564031885901ee 0x145a018c74500de)))))) (q (q (q (q (q (w 0x2aec2f085b90a6e 0x180c054885d09da 0x1e416e80f5008a 0xb0402680310256) (w 0x15c3a8858b00aa 0xec00a895900de 0x73c5248786802b 0x25e200ac0150063)) (q (w 0x31406580651082 0xee0568a8301f2 0x3e402f80650e09 0x143401d8011026e) (w 0x98201dc3db0832 0x4b2022c1af03ce 0x1db433b844d0206 0x294056813b0d2e))) (q (q (w 0x7541de83c3008a 0x106428681d9072e 0xd6406480f880ab 0xf042a585910956) (w 0xec2868329171a 0x27c400b813f00aa 0xc2c256403b802a 0x9742a9823d0956)) (q (w 0x185c16a40118022 0x153c2c8825d0c4a 0xca45c683bf0782 0x29242868011038a) (w 0x10641ed80608023 0x440ea804480ab 0x29402a40118a1a 0x49409f8011008b)))) (q (q (q (w 0x5400b89f10076 0xee2e887948023 0xd3a008c0170022 0x7ec316405793e2) (w 0x1862bf801b0832 0x30c38c8233053e 0x125c07989b50cf2 0x106424740798946)) (q (w 0x29405686990103 0x15c3a880790107 0x16c1c6867280f3 0x3d40a282f302e2) (w 0x1f2452289a105ba 0x128c2c0823b019a 0x2142694093806a 0x113406b81c1080a))) (q (q (w 0xa7c00d80610832 0x1a6411980930e32 0x1e409381250cf2 0x4402b87510106) (w 0x128c01a80170b02 0x15409f4011802a 0x15642c80a5015a 0x4ac09f804501e9)) (q (w 0x1bc4ac8055024a 0xee00880170076 0x40a022c959069d 0x10c42bf87eb089a) (w 0x30c16786990236 0x30442c80f509e2 0x1143a8876f0106 0x2564037803b15a6))))) (q (q (q (q (w 0xc400a80170022 0x562e580168023 0x7c3ca40118022 0x84a018c0110056) (w 0x19e402d8191053e 0x3d400d877b0e32 0x614067801f0966 0x28cc03d403b9692)) (q (w 0x11619f8b8901aa 0x237c07a85510969 0x11448180cf0e7a 0xee00880310076) (w 0x68c31484e906b9 0x6202bc3a300ab 0xefc1af40198066 0xce0d28ab10676))) (q (q (w 0x1ac0db82330cf1 0x90c51e803300b6 0x27c14f876f09da 0x2b400c87190322) (w 0x1dec00d87871472 0x13cc0994019803e 0x15c02a858f0782 0x2bc51e806d00de)) (q (w 0x643c38a390152 0x4401d8031003e 0x1f2c21184da8067 0x148c0d282c7121e) (w 0x5342768b7f02a2 0x1bc03680331212 0x28e405480af0032 0x44018801f0f0e)))) (q (q (q (w 0x12d402b40198076 0x237c19184610aa2 0xcfc5c480cf046e 0x2ac200fc045147a) (w 0x24044f0824303ae 0xcfc5c4847b09da 0xc451c8019003e 0xec05780ad0152)) (q (w 0xa22008c0150022 0x17443c6401581da 0x22a00cc011002e 0x1fc43898675028a) (w 0x85200fc85506d2 0x1b5c20c83db089a 0x1a4c389829f0322 0x1e3c3ba8a49003e))) (w 0x5c00c80350012 0x198022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(3,2040039),(4,17114521721),(5,1107989424463314984),(6,14631420108),(7,9187446923794593243177),(8,16107053109),(9,470472832268447833186288853032),(10,30226355539122814172962820),(11,16107962421),(12,1080982114914443304),(13,17047003262),(14,2147663877),(16,2292174758727433505135374113062921),(17,136189122128118914473586212872),(18,486444287844851717),(20,126458199507046),(21,2072663),(22,64986515060305552884154408),(23,563012082002665501),(26,983093),(27,1823994136660017181),(31,56631627087879),(33,117658214170652),(35,17114824828),(36,16174268540),(38,4686022496002326732808),(39,1031445275376590981),(40,1491011),(41,1135024766190583860),(42,17614299407966004568997291295697338372),(44,10537312308),(46,11419342031401130207016060475681076798576241213444),(49,29139809861637),(51,119990573529161662187610153),(52,9076811514592278274198),(54,62128246087721),(56,334877730454154011429001636454081968005160),(57,1080944184649654312),(58,16948995719001435561251825104629858308),(59,123155771744264),(62,1062976521021718568),(63,33854018585800178959499308),(64,123709487816852),(68,67706634962336231182467112),(70,101166076895284),(71,17614360279953616309716170287922716694),(72,8302012218754660237488),(75,1031425481684394036),(77,120411020042388),(78,127008962437172),(81,66195440839379539813515396),(88,135804115271734),(89,19949194611137382822494212),(90,14832746653),(91,10000425012),(92,66497856856305024539598900),(94,37782842964545845244370985),(95,10000310324),(99,247607957162475754192420134933),(104,1135039063399112893),(108,26296424220596698611761156),(109,55617339782629799469310039),(110,4612100399626724196381),(111,8523538487),(112,47832447131655),(115,1459221259950268453),(116,8523364137141049639047),(117,309517048790773790199542710292),(119,63474066329025932306391076),(125,136354542354552),(128,2271892336428437271148201213296648),(133,12483674284),(135,103365100068916),(138,12685000756),(144,69827377872919),(156,41875550220003123967808211619362701352),(158,8560329705974398378119),(159,123709420437590),(160,311998672964313385240023810102),(161,12819292332),(165,16980508725),(167,55531914207237),(169,262473816140659328914825748500),(170,10773348923201055662084),(171,8560329651539981877303),(172,95118829191208),(174,968382234062151812),(175,90718635196456),(176,125905154768936),(177,127008962027560),(178,69827377618952),(179,125905155432500),(180,125906900672564),(181,1026915284114505769),(182,3691249671),(183,139102583701558),(187,572013780679335944),(190,56627600588807),(192,6789194542828612812839),(193,262460819745340580137078677510),(194,3763527634444456624148),(197,574460400068223070638363279400),(198,1134989028707237940),(199,100616522227752),(200,127005875298344),(201,127004801294376),(202,12819341489),(203,74357830281905344559308935),(205,1107986125191168052),(206,968374536742551604),(207,1117024664621465641),(208,2029367055030205849622),(210,68726255362056),(215,29140346839060),(216,1108011414696673332),(217,2150098843603716459575852614696964),(218,8892375579258008961064),(219,6789194543930004275240),(220,8560118009300832780328),(221,1117024664621449257),(222,8560118003803140194344),(224,8560118009300698333224),(225,110016861775403971802210345),(227,37480611392548597035008028),(228,6912868359),(229,16711860310),(231,7181353014),(233,17114792056),(237,1148543811342204968),(241,8855468597905034608692),(244,68727664771117),(245,1031448024693031127),(246,16980574328),(248,88859811125191751070040070),(251,72544109497576520995094580),(253,55617340003327623834951720),(255,572025879736803407),(256,33853834122854244257415176),(257,4868350298464477935338960794452081),(260,56629546967087),(262,16712073328),(263,4990007617581834238931821636124792),(264,465521071963660290350790377494),(272,1040457419010711592),(275,11879702568),(276,123157517164597),(277,136901412487222),(278,968374534258720808),(279,981903479848280197),(280,38388006967746292265566263),(281,11879456808),(282,16174686248),(283,6308945990),(290,563017027187785773),(291,12282388532),(292,9076816018191838306356),(293,12013690932),(296,1031425481684066356),(297,16980090932),(305,68727664648261),(306,123709487816756),(307,3691225096),(308,103914923008052),(309,846777896962129972),(310,846777896961998900),(311,828760198978109492),(312,846774597487591476),(313,846777896022474804),(316,1085494519158644788),(323,2039910),(325,70126147123818736689381428),(330,499956190064197679),(331,563009331076177940),(332,968374536339898420),(333,101717106917416),(334,136901614297140),(335,12416639016),(337,572025879065714767),(338,12415565864),(339,136901613223976),(340,12684861492),(341,1135007170179334231),(345,33539064520726),(346,3691323421),(348,15033401431),(349,7969660041314437996604),(357,14905446626656480772125),(363,12685107252),(364,846777896961876020),(365,12684992564),(366,3556950021),(371,139100570230836),(386,277330608654923736973654376464),(388,450577),(396,309519165886922851918186823735),(400,38388006873148707509223452),(401,67625804152854),(405,4686035960620042592264),(406,572025879736934487),(407,1459221259950268420),(408,1031443075682246804),(411,563017030543646797),(418,136904835899432),(419,21104030036377521592302941316875567167),(423,4686036006804967309378),(434,15053020595190753755202),(435,15053115179580162408514),(436,3557007377),(441,8322375767),(442,38387305946415151916163113),(443,69827377602630),(445,1031445275376517253),(447,69827377741871),(456,69825901289527),(457,1144046254264082485),(458,2089072),(462,69827377635407),(465,563017031214538760),(466,132506789388328),(468,1842030525603495980),(469,69826572378191),(470,140200014692404),(473,56628540153892),(475,1022420481855488052),(483,274854727395639739822861770758),(484,1769950940997263366),(487,68725651234869),(488,123616465476733269268643844),(489,4990007617579731035352104463777842),(492,1801492083522560018),(495,128108608659496),(498,103366375276596),(499,1044961019980455988),(503,68916889231285581740482612),(505,17614360195764928077464281604348329988),(509,131949717749847),(510,1002769818647417039808016850965),(511,12416639028),(514,1080982120351064196),(516,125358822285364),(518,55529901105197),(519,56630687965263),(522,16913473660),(532,999917878961823879),(535,33854018585804027250196524),(537,2271892349123781843721924920229904),(539,3557064723),(546,2617507847),(549,1031427681042202664),(551,8449437548705657290792),(554,855785096552194183),(556,12282208308),(569,490925348289355796),(570,463925193283657781),(571,68010194893611054184792209),(574,216060880781411),(581,9798992004),(585,572025875709927444),(586,314468808837270880602240155676),(594,4501505510174121058354),(600,1459221259547115524),(601,180241),(603,609138438975003873310533148724),(607,1112492474402897972),(608,55616048501530842670792756),(610,9076626847211917049908),(611,132506789404712),(612,1008887688713388084),(613,2555860942179922658157416654684178),(614,140200013889559),(616,4686035973815725793288),(618,8560320698773867495464),(620,139103523487844),(621,34156065568772145859969028),(623,7181492262),(624,1135024762163462184),(625,68726725271643),(631,279807395833728110513388732462),(640,21104030014092484674631916113218715694),(641,68725852823612),(643,103366442246196),(644,1135039063399170220),(653,13503521126143398363182),(654,13503584177088541343790),(657,2535563674272599457812123129888772),(662,16711598134),(668,851271047671849061),(673,140200014569524),(675,7932928714642998607924),(676,1139528916379344948),(684,123709823836356),(685,117656200806486),(689,68726724976693),(695,123709420339286),(732,38388006967750141965844546),(735,314474552710721136029979852844),(749,1751936540138848260),(750,8523276326),(751,70126220505419381507285014),(752,1787965337157812228),(753,4698177577),(755,1823994134176776196),(758,56631425687559),(760,3252517),(762,17047724158),(766,3350823),(768,490921499461754888),(769,1783483730447679532),(770,828752501322186803),(771,1819512527466643500),(775,2535578531065519451496867065626632),(777,1139511872741081140),(778,14905446623357811671084),(780,218257487486980),(783,3318085),(786,14942340130748496445506),(788,14610298737421724516418),(790,9076834030941080043654),(791,3285359),(792,68723436593172),(793,3318097),(796,8322211907),(797,1085494519158989007),(798,8523224524999086497832),(799,1031443076353261701),(801,38388006967747942472499229),(807,9371765730346929995804),(808,828752501322965044),(813,218257487446025),(816,16711942270),(821,136354542370936),(829,16913408124),(830,8523276338),(831,1764745442952505436583216841670674),(832,9076653868811560468520),(840,88255274414892394825711620),(845,534853572366017588019130744884),(846,8523726903),(847,1144037458238562391),(848,1787985682753929225),(849,51682885427238),(850,572025878931587117),(851,21104029996760417836154294109888528428),(852,572019281996038231),(853,8449599697538193670292),(855,8892393618947298459688),(865,1823994134915096582),(867,1116972980930379896),(897,391851654649405462),(898,2150098844208105591415719610859524),(910,2150098844208105591415721020260358),(917,9076626847213796294806),(918,6912925715),(921,18777495598732707710884516554229530665),(959,8523595835),(972,69827377741886),(973,69827377741879),(975,314470623664994976676175855620),(976,1135039063399170237),(978,56631157776406),(981,572025879736934462),(982,1946337297),(983,67624126308374),(984,8523595831),(987,47832917008437),(992,572017632124526614),(994,60480052543575),(996,30240126828564),(997,262470492037476332793191841836),(1003,47832446959624),(1011,32989040254996),(1013,1108009218291196054),(1020,2150190453584585897409895756611588),(1031,5369282601),(1032,30240126844950),(1052,47834259308599),(1058,69825297096763),(1061,1044961022799282309),(1068,2751725588),(1070,55528894308390),(1072,1040432681274720431),(1075,17047625854),(1081,16980033590),(1083,495452589698629654),(1084,7583875089),(1085,572024230469492830),(1093,9150553435095270719608),(1096,68723436593188),(1097,4685981960860659916841),(1099,9076694401758298259591),(1102,314470321470415540720478142508),(1105,572019281996062758),(1107,69827377684535),(1111,9076870067985173766183),(1116,571983915489803958286568579094),(1122,69827377684542),(1123,1080981565830127687),(1124,9076843046387410083975),(1131,69827377856604),(1135,56630687973398),(1136,60480052453414),(1141,572019282331623472),(1151,69827377872958),(1153,8523669591),(1154,11208220727),(1161,2662693),(1163,4161200147),(1165,463918594536169494),(1167,3691323424),(1170,3221561380),(1179,4161200178),(1181,138553766846531),(1182,572025879736918076),(1183,32038784983802034472189980),(1186,8389484636),(1187,69827377356839),(1189,68725651234845),(1192,69827176046639),(1193,33853833920188962826453008),(1194,2576143350271125651360332959236112),(1196,548905),(1197,7181475876),(1198,9298127387684947132540),(1203,59380540940324),(1204,56631426277455),(1209,2150158270771006118244576951386156),(1214,120960709066900),(1221,88859848212345678522023959),(1230,7181475908),(1231,69826370846779),(1232,3691397158),(1237,5369266217),(1242,3691249684),(1247,1026939476390346884),(1248,999917878961578119),(1249,74357129233564152391712914),(1251,52231030439944),(1257,69825901027369),(1264,68726255534157),(1269,7248584771),(1271,1842008535035191302),(1285,572025879736918108),(1289,2292162378722577750530310229311524),(1294,5839020087),(1297,8523726935),(1305,5839020054),(1308,5839020053),(1310,745559),(1316,8523276341),(1318,9076798002144061571207),(1321,9335137996365948010660),(1336,2576128491667288936085707345477676),(1339,118478530806414892184436742),(1341,563017031214538822),(1345,3557007382),(1346,170161456337575601869779096912309474443270),(1347,563017029805056045),(1349,563000534513369133),(1353,252559716987521837668862312452),(1356,14905212431228647825414),(1364,4685981958110806728745),(1368,32039965719552235623956508),(1370,572024230469533775),(1371,5838708756),(1372,8523538514),(1381,47832447131668),(1386,463901001410486280),(1388,69827377856572),(1393,463918594066391081),(1404,69825901322327),(1408,51132458631176),(1409,9076870067983295496291),(1411,572024230469533743),(1417,105011884302423),(1420,9150337241971252297848),(1433,60480052453383),(1444,5838807060),(1448,69825095983126),(1451,56630687752230),(1452,56630687752233),(1454,1946337288),(1455,1044961022799544429),(1456,8523251547150365376647),(1461,56630687858729),(1463,4058747614811174461495),(1466,5838708744),(1467,5838807069),(1468,819740899927310377),(1470,2751701012),(1476,7181492294),(1478,69827176570927),(1484,32947139713126520039424028),(1487,9076834035889151336582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3d408d811d0f31 0x243c78859003f 0x1e34018c06f006a 0x20434940338ba2) (w 0xcc01dc0a5015a 0x6600880170032 0x172c14f863d0f1d 0x1dd40c280338e26)) (q (w 0x101c08f8444808b 0x2044102867f1526 0x2bc39880d50f6e 0x1dd401980450152) (w 0x4400c874b002e 0xf3c32581c28067 0x2b2c07080bd13de 0x95c0ba8a84808b))) (q (q (w 0x117c49281ab04b2 0x2a4037837f12a2 0xff432440578b16 0x1862b181c3070e) (w 0x17403080670c05 0x2a4057804500de 0x1e7a022c0570b16 0x148c0d2889114e2)) (q (w 0x15c2688045029a 0x11605480af00de 0x11402bc5cb0f1d 0x1df4015878d1692) (w 0x643a580330e62 0xe4a00cc011002e 0x3e2019c0350012 0x1464090401f803e)))) (q (q (q (w 0x1161678a830e0a 0x2e7c316822f0809 0x1064226807108ee 0x8cc02286930afe) (w 0x19403586750262 0xcc389801f00be 0x128c3be87310926 0x243c785d10f1a)) (q (w 0x5c3a5803b006a 0x23fa019c0190022 0x124c44e87cb0412 0xcfc1518af906ee) (w 0x2a2c35340458c62 0x2ac402a8555079e 0x2bc05686a107a2 0xddc022862906ca))) (q (q (w 0x1cb419f82a315f2 0xac3c68057008b 0x1df439880170066 0x1d2a019c0190022) (w 0x1bc07a8031019e 0xee01d80318f1a 0x103c1be8015011d 0x2dac022880f0282)) (q (w 0xec3a588c715c6 0x1df43988031015e 0x64019814b0f1a 0x1de2008c0170022) (w 0x243b040178ba2 0x1c1c00487188033 0x4f42b480e88063 0xa7c0da81b9005a))))) (q (q (q (q (w 0xb60c884c7046a 0xce3bd80090e89 0xee3ca80090e9d 0x4202ac02b0cf5) (w 0x18c03a40578b9e 0x10dc42e806f12b2 0x15c3af4061829a 0x1e7a02bc0110bae)) (q (w 0x13ec56c406385ba 0xb43a04067859a 0xb600882290eaa 0x162c4a889470355) (w 0xdec0ae80a280d7 0x10ec09e86ab12fa 0x17431d847f0986 0x176052858b0ea6))) (q (q (w 0x18444881270c1d 0x2a4344805d029a 0x1d0400f80af015a 0x9d40e7806b0eaa) (w 0xb403784d10452 0xb602b80110a62 0xb601685d70021 0xc6c067846300c5)) (q (w 0x2e641e7405d9572 0x17401640618ac6 0x219a016c0110a62 0x14c402ec55b0012) (w 0x6600c874080c7 0xb400885c910cd 0x278417585be805b 0x10dc0aa831308f6)))) (q (q (q (w 0x1c142f385f10586 0x124c31886070c06 0x1ae00f806500be 0x1c628c82f911fd) (w 0x124c035812301d5 0xe741e2406b80e2 0xd0c0e484b306ee 0x180c31985e70c32)) (q (w 0x182038c0710c0e 0xb1c3bf850308ca 0x13c0ae897c80c3 0x8e43a9843b0522) (w 0x9140338a870286 0x1a24030807103ba 0x29405780ad0152 0x1c242bf829f00d6))) (q (q (w 0x29240e787410e3e 0x15c2c5802d0a62 0x442eb8011046a 0x13c0318034809f) (w 0xfc258404f8022 0x187c2f3865b0686 0xd0c258403f8c06 0x181a02bc61f0bce)) (q (w 0x243c3403f807e 0x11402a40618e8e 0x15619f8b89008b 0x12c2033c16f0e2d) (w 0x17cc2ed861f00be 0x1041e3405f8bde 0x15543e284af11be 0x2e240aa825f0aa6)))))) (q (q (q (q (q (w 0x7941f94041867e 0x3543e487e705ba 0x18c419f8b890e5a 0x1f141e384ae80d7) (w 0x98412f82cd0aa6 0x4032835d004e 0x6318833f1712 0x1041668473052d)) (q (w 0x1ac0a0800100be 0x124396833f0c62 0x132a000c0550a62 0x21dc10483d512d2) (w 0x1edc23a88390f4a 0x106396833f01aa 0xf541d382950995 0x1e9446f88770aa2))) (q (q (w 0x29da024c72d067e 0x12406980150792 0x15400080af0082 0x1472000c33f0a62) (w 0x17f40c186570926 0x12bc4c58631040e 0x18e45198a390f8a 0xd8c001831d143a)) (q (w 0x13c19f8b890002 0x601680110a62 0xe0bd84df06e9 0x560a381af1249) (w 0x1060e3811d1089 0x1c7407a885916fa 0x1bc0bb80150686 0x13e4ac8003039e)))) (q (q (q (w 0x1c7412e85530bd9 0x187c073892480ab 0xda416282cb12a6 0x1bc07a801500aa) (w 0x178c407837d12b2 0x1540a988590082 0x5400181cf02ee 0x13c4ac806f01ea)) (q (w 0x14c402e806f003e 0x40168011006a 0x1063fc8100802b 0x16c4027c3d90aad) (w 0x8940d584a9094e 0xd0c1e480050c1a 0x73c0208593047a 0x2bc05481770006))) (q (q (w 0x1292020c95900de 0xbc43bf899f07b2 0x164c11e8343000a 0x1dfc4f78366800b) (w 0x203c2f1837d0196 0x2bc07b803f000a 0x73c03781770152 0x15a002c9590006)) (q (w 0x25643fc860710ba 0xfe05480af00de 0x119440783050bc5 0x49c3bf804108ba) (w 0x73c01f8531000a 0x1bc0bb89590006 0x16c408f89c68007 0x153c25884a90b66))))) (q (q (q (q (w 0x7844f7825b0c42 0x24940be81a912ce 0x2bc00181470c02 0xd4031806f12b2) (w 0x40168011002a 0x2e244ac80448007 0x33c0244005867e 0xc2988959000a)) (q (w 0x6008802d0002 0x15fc071824f0e55 0x162e8876c8007 0x1d02008c47d009d) (w 0x242fa4015827e 0x1e3a016c03b002a 0x1a0201ac74b0012 0xac00a403f8286))) (q (q (w 0x1a6400486868083 0x1260008248808b 0x12c0c686510915 0x8d41f381b90382) (w 0x41528161074a 0x156286869c809f 0xee027878d0076 0x4e428388c90915)) (q (w 0x58c26a838f0f42 0x15ec23f83df00fa 0x15e00082a502c2 0x1762bf800b0895) (w 0x15c3bc803b0e2e 0xee000874f009e 0x994027c2670d2d 0xec3a7806f0ebe)))) (q (q (q (w 0x9444ae403b8002 0x15fc12381b107fe 0x43a7803b0e2e 0x14c1ff82aa8077) (w 0x1e5202fc00107f2 0xee01d805f008e 0x42d583ed04e1 0x1abc2b0856904a6)) (q (w 0x58427f83a514a6 0x1543aa40478002 0x23240de405f8eb6 0x122c02f83df0326) (w 0xedc25f8273017e 0x58412982a5021e 0xec02385d10002 0x11e01d802b005a))) (q (q (w 0x21cc02ec00100b9 0xea023c03b008e 0x78a023c0470082 0x173c01d405f817e) (w 0x245c29b802280cb 0x33417b869d01ea 0x15243ad83271356 0x4037810504ca)) (q (w 0x1ac2e8807680d7 0x194023806f0076 0x99422c8708808f 0x17c264406b8002) (w 0x11c2e880010e12 0xac01680650076 0xec01580150076 0x5420a8790802b))))))) (q (q (q (q (q (q (w 0x3e007820e8057 0xaa01dc0bf0c7d 0xac2e6801503da 0x1f4068849c802b) (w 0x58400a859f07be 0x89c08a402b8002 0x270421484bf036e 0xa12023c001149a)) (q (w 0x212a02fc703115e 0x1852032c00102ce 0x1c6142828102e6 0x1c417682f30751) (w 0x9d402883650c4a 0xf5421e80dc80eb 0x92c05b826e80ef 0x8d448281b880f3))) (q (q (w 0x5843ad83a5054a 0xa94046407b8002 0x1ee03d80188103 0x20e00080810d19) (w 0x21613a8051069d 0x167c04280570ea9 0x1ec3a08531002a 0x206000808080f7)) (q (w 0x181203dc07b0031 0x5c43eb8283014a 0x8d40e081b900b6 0xa9406a8161074a) (w 0x1ec3ad808b8002 0x5c45ab8754811b 0x1cc0e081b707be 0x1a243d6866f0466)))) (q (q (q (w 0x14c415280810112 0x5403d80d5011a 0x10ca039c00102c2 0x119422e84a906ee) (w 0x1e6c34e85dd0612 0xea03dc27500a2 0x1ec3ba403b8002 0x175c3c7877d00ae)) (q (w 0x167c241856f0012 0x9aa044c073002a 0x1dd2046c0010422 0x541c88ad90442) (w 0x1e3a047c00102c2 0xb0c0478093872a 0x1eb433a8131011a 0x22c15280810d26))) (q (q (w 0x1cc0b0808901aa 0x21400a40898002 0x1a3402b8686810b 0x2a4a045c0150b3e) (w 0x2e3400e891702da 0x33417b81250bba 0x22c046c27500a2 0x14c400a858b010a)) (q (w 0x21600081610102 0x8e411381811341 0x294139826f022a 0x49413389b500b6) (w 0x11402dc001054a 0x40b08081010a 0x7a2045c0df010b 0xf5428789731562))))) (q (q (q (q (w 0x2dbc1918a7b0412 0xcfc48d88df1712 0x62a047c27500a2 0x7dc0e681ef054a) (w 0x13541c7810f0a12 0x11fc1ef807d0056 0xae0b080150b3e 0x20a03ec0010a62)) (q (w 0x841334083811e 0x2e241918a7b07aa 0x14419f872d11be 0x1dea010c0d504ea) (w 0x1f404180210b96 0x22404280d50116 0x58400a848300e6 0x1ce3ae80218002))) (q (q (w 0x20e010878b0bae 0x172c3c982f70f55 0x20c29880570eee 0x542cf874d00e6) (w 0x403c40838042 0x70458c81b880f3 0x1e41d2823507ce 0x2160008161054a)) (q (w 0x1ddc19f82310cd5 0x224000802a8113 0x20c03980850f16 0x1a32010c0150042) (w 0x148425b402b84ca 0x426187610aea 0x1934317801080e7 0x59447f87990a36)))) (q (q (q (w 0x5cc01980118b16 0x31c13e827b02f6 0x14442c80f7012a 0x20e000806f04ea) (w 0x5dc26f81df12a9 0x1bc0bd83b315aa 0x1d543ab807a810b 0xcba03dc0150906)) (q (w 0x9c13186911226 0x2b5404280871356 0x162c037817b0766 0xac3a240878002) (w 0x54041807b010e 0x802015c0010906 0xac030803302f6 0x175c3aa402b80de))) (q (q (w 0xcc04280628067 0x120c041802b0252 0x65c245402b802a 0x44c02480ff0216) (w 0x16415480b50d56 0x11fc261806504f2 0xce000857b0c76 0xce01985d70d11)) (q (w 0xcc024c5d70e81 0xac48f81250246 0x1dd404380828057 0x9ec0084033806a) (w 0x254063817304fa 0x9d4028885901ee 0x1a4a008c00100de 0x43ad8265024a)))))) (q (q (q (q (q (w 0x1d2c01984a30022 0x54241802b006a 0x117426e87328023 0x7c48b80230482) (w 0x49449b879b0d3a 0x13413a805105ee 0x7aa011c0010b16 0xae20c87eb00d2)) (q (w 0xe8c0b28023123d 0x54011c06f0b16 0x112008c0210022 0x1bc00c826504ce) (w 0xce00080110042 0xcc3a885cb0031 0x98c58040118022 0x18619080339562))) (q (q (w 0x18e279843f11ad 0x1dd2032c0df0021 0x1ca034c77b0b92 0x2d6403480930bae) (w 0x1a603280110042 0x47c35188af080d 0x26c006852700be 0x107c2ba847f0662)) (q (w 0xfe43b087550d12 0x1bc07b8b5900ca 0x4456580a501aa 0x7a403a400d8042) (w 0x9d402883a30066 0x1ebc08f840280bf 0x172c3c340738a9a 0x1b451e807300be)))) (q (q (q (w 0x35400a806f01ee 0x440348065001a 0x6cc348400d8042 0x2514017894b0be6) (w 0x29c05581090d86 0x38456580f7001a 0x4406a806900de 0x9d402880150906)) (q (w 0x1d72006c0010042 0x34000869504ca 0x343a68021056a 0x343ae866b01be) (w 0x18944b98070801b 0x1162008c27500a2 0x58404040218002 0x34384402f8002))) (q (q (w 0x1962eb871280bf 0x122c43d8457008d 0xa9402b80790e1a 0x5842cf80650a62) (w 0x106401d83db0b16 0xc400a805f0e0e 0x122a01dc001001a 0x7040dc83e70096)) (q (w 0xe94152823500f2 0x2382025c00102c2 0x18941048b331532 0x2be419f87ab0a1a) (w 0xeac031807d0e1a 0x1c3c028804b0e26 0x1c62025c683002a 0xbc02580578b96))))) (q (q (q (q (w 0xbe02f800d0076 0xac061832b01e9 0x175c389834f0162 0x1c1c132868300de) (w 0x3402880150062 0xae000802f00be 0x1344628a3d00c1 0x41438780510b16)) (q (w 0x175c389806d00de 0x54015805f005e 0x3402b8001001a 0x11e45af403b80be) (w 0x1aa40cf83270b72 0x12e2518b6b0a1a 0xbc006803b16f1 0x65422a402b8056))) (q (q (w 0x63c14d81b9037a 0x1c6c1a7402f8002 0xec0ed87508077 0xe9404e87450e96) (w 0x1e4245844b005e 0x174123825102c2 0xee00080150536 0xa3a026cab70d25)) (q (w 0x197c2bc81fb032a 0xcfc06d88790d32 0x63c14d82470d1a 0xec0268ab70002) (w 0x2742278059014a 0x122c01783a5002a 0x91c14d825100f2 0xbe00081610896)))) (q (q (q (w 0xc12880e50915 0x91c1ff8097033a 0xee02480038002 0x1d042e5834f0ea1) (w 0xec00187450e96 0xbc04e801512b2 0xd1a001c0010056 0x18c2c588c500ee)) (q (w 0x1a242eb86928077 0x126010806f16ea 0x1a2402585cb0d31 0x256404e868d0d1e) (w 0x1245ba80010a62 0x54001806f0042 0x6da001c02b005e 0x5a408a8455044e))) (q (q (w 0x40c7844b02c2 0xa6c03c82510d8e 0x3438a824702c2 0x222a00ac0010006) (w 0xffc04b872b04a2 0x1c54123874d0afe 0xae000800d0006 0xac22c8b750d29)) (q (w 0x3438a801500de 0x174c001c0010006 0xc3416b818a801b 0xa9c2c384bf002b) (w 0x54145402b8002 0x1e41f3848b0056 0xc0b082a7068a 0x274c3aa40158002)))))))) (q (q (q (q (q (q (q (w 0xc2ea8003000e 0x19842ea80028057 0x14b400180150056 0x106c00740158006) (w 0xa7412385730b02 0x94401781cb0002 0xc00a829d048e 0x175434f400f8002)) (q (w 0x341068287001e 0x2d74344400d8006 0x13342e2845900de 0xc00a802f001a) (w 0x413540038002 0x3e000826e801b 0xffa00ac00104d9 0x416d402b8002))) (q (q (w 0x1260008270805f 0x162025c00104e5 0x405b404d8002 0x16600080be80af) (w 0x9a202ec001048d 0x408a405f8002 0x18e00083ac80c3 0xfba032c00107c9)) (q (w 0x420440698002 0x1c600080b280db 0x12fa039c00105b1 0x426040758002) (w 0x1f600084c480f7 0x992041c001127d 0x424a40858002 0x2260008506810f)))) (q (q (q (w 0x66a045c0010a85 0x42a3408f8002 0x14e00080528127 0xa6204ac0010319) (w 0x417340978002 0x26e00082a88133 0x184a04ec0010549 0x40af409f8002)) (q (w 0x28e00081588143 0x1a6a054c00109c1 0x411640ab8002 0x2e000800a815b) (w 0x52000c0010171 0x643ae40af8136 0x224039848a8033 0x15c02c848a80e7))) (q (q (w 0x164050800e80af 0x12e050804a8163 0x2c03940a18916 0x27402e857f015a) (w 0x122c02c804a815b 0x28604480a08097 0x3cc11c80a5013d 0x1a2406681250cfa)) (q (w 0x2b4384809d0132 0x27e02680ae8133 0x1784057c9e10c51 0x99c092803d003a) (w 0x8e42a9809f0d12 0x177448b846508ba 0x33417b879b0cfa 0x1d4c3ab871f013a))))) (q (q (q (q (w 0x224025403d8006 0x26401e875e8097 0x3d201ec0ad0e12 0x1bc0a7826700e2) (w 0x177448b855302f2 0x1c7c06682f70cfa 0x1c601e80030ea6 0x3dc05280c300f9)) (q (w 0x1a24092806f16fa 0x1c24035857f0056 0xf63a0803d00e2 0xf2035c0e900e5) (w 0x13643b6407181be 0x22e43aa407d8006 0x63c23180cf1206 0x17401e80b10916))) (q (q (w 0x18403940898056 0x1b45bb80888133 0x1c240108689083e 0xc01e83f900e2) (w 0x1d54481803c80e3 0x1da201ec071000e 0x1c6001803d0bae 0xf2044c3370f95)) (q (w 0x22421740b38bae 0x81c2a982410d4a 0x19f426e846508ba 0x14434e879b0bba) (w 0x2262c5807104ea 0xde13a8051006d 0xf42e880890f19 0x106405540898166)))) (q (q (q (w 0x1bc00f80a507b6 0x1c4c02e802b015a 0x17443c6858b0112 0x7e01e80b30e96) (w 0xf2044c0850079 0x17c02340ad8baa 0x157c05889bf0916 0xc03683db1386)) (q (w 0x14e0208052808f 0x1374511405f87f2 0x1dfc1bf807e816b 0x7c2318a23046e) (w 0x1fc2a886a480ff 0x3ec01e407f9572 0x2e62b58068816f 0x402481f302d5))) (q (q (w 0x45c034856b0003 0x126226804d0136 0x1a600f807f00e1 0xc0268001022d) (w 0xc09780488003 0x7c48180688093 0x113405c809e80d3 0xfea038c0030136)) (q (w 0x7e059801f00d2 0x12034c0850d05 0x15400f40058006 0x1fe2e8871680ab) (w 0x28204dc03d00aa 0x27420c8047012a 0x121c0138a930072 0x115c22e8a1309de)))))) (q (q (q (q (q (w 0x145428985530482 0x19f42ee87b1122e 0x7c02882f70d3a 0x4fc01e85d1000a) (w 0xf403f803d0136 0x24c0588404804f 0xa7c02e801f0a62 0x11e451801e8073)) (q (w 0xe40b88191002e 0xf409f8005004e 0x214037804e802f 0xf400b85d1027e) (w 0x1ca00bc03d00fe 0xac04780e5005e 0x1740238171012e 0x1409f80170afe))) (q (q (w 0x3a404c4005807a 0x1744015877910c2 0x4fc00b805d000a 0x1543854005807a) (w 0x9dc1e940178006 0x514387809100ea 0x259c2dc82c30436 0x11ec49e804711d6)) (q (w 0xbac04e801709da 0x162c01e850d0f56 0x5e0028051003e 0xf4042808d0d15) (w 0x142c58003003e 0x9e00180170e16 0x1dc432180850d19 0x193a017c01f007a)))) (q (q (q (w 0x106403689c308ae 0x16b4321808907b6 0x7c017857b007a 0x140288017004e) (w 0xc9c2ac40178006 0x10ec01e8017133a 0x1401384ed11ae 0x8c00f4017803e)) (q (w 0xc00b870b000a 0x52410f81ac8047 0xcc2718799010e 0x13b455a893d00de) (w 0x1443218a0b0b16 0x7c00280170046 0x14401e864300d2 0x5e011801f000a))) (q (q (w 0x5c26e869d0e1d 0x1d8c02c8202802f 0xf6c20c806d0156 0x1c8c02e858b069e) (w 0x5c00f85310056 0x8e0018005007a 0xac02e806b005d 0x73c4f585b90a1a)) (q (w 0x13b456c82c304ea 0x5c002801f0046 0x4bc04e8070802f 0x605c80008047) (w 0x190c343812f0046 0x235c56c843b0586 0x13b43a3871b007a 0x1400f80170e86))))) (q (q (q (q (w 0x2aa405440058006 0x141fc801f0082 0x19c015805e802f 0x141fc8017004f) (w 0x14c40dd8156802f 0x7c05480170052 0x141fc80410b02 0x154c0d0402f8006)) (q (w 0x441be8487091a 0x1f0429d821f08be 0x145a8801f0a7a 0x16bc0dd85de8023) (w 0x2a400b80290a62 0xfe400f804101aa 0xc0178581000a 0x4422f84ee802f))) (q (q (w 0xbe417780170f82 0x2a406a8b51005e 0x1f41b986390082 0x9c00f800507f2) (w 0x12008c00507f2 0xc385801781be 0x20c131840c804f 0x2c1c55a86430a02)) (q (w 0x7c00884ed0b16 0xbe05a80048053 0x3545a882b30051 0x4400f84ed15b2) (w 0x8c3414029800a 0x9c01786430052 0x144008801f007a 0x14453870a8047)))) (q (q (q (w 0xa2013c0030022 0x140138051016a 0x1a0c09780008053 0x10ec014870f0c86) (w 0x9c49e8a0b0586 0x7c01e80510046 0xea000c0030022 0x1d94010868b03fe)) (q (w 0x44002801f0e46 0xfa011c0030002 0x28c026868d0afa 0x1cc0068015031e) (w 0x16e4286829f00ba 0x2b64161802f0c86 0x7c01184ed13d6 0x1222006c0010022))) (q (q (w 0x5140cc88971606 0xac032857d00e6 0x142c02e80210d1a 0x24ec00086430b72) (w 0xb0c27688930b3e 0x440068023127a 0x192006c003003e 0xb0c006895b028a)) (q (w 0x7c0008023127a 0xcb411540018022 0x5c38a80070e1a 0x1e0008005003e) (w 0x12a006c001016d 0xcb4002400b8016 0x2d82008c01f001a 0x218403080731626))))))) (q (q (q (q (q (w 0x34003805d0056 0x40088777000a 0x16c34c4001815a 0x438c801b0102) (w 0x89c17f8012800b 0x1e42458061031e 0x27400d80b100ca 0x16000800500ba)) (q (w 0x15ac0a280ef00f5 0x27404f8081009a 0x361ca8004800f 0x29403d810d0575) (w 0x2a400387528023 0x1400485c30b96 0x154c05740078006 0x17ec26d81f108c2))) (q (q (w 0xdc00e80a70cb6 0x2adc03b826702da 0x4e18c80d5024a 0x5600485cb0e81) (w 0x5e00185cb0ea5 0x4a00ec5cb0d11 0x4e00e85cb0eae 0x5c00985cb0e11)) (q (w 0x2740038053002a 0x3402880050012 0x2a003c00503a6 0x1c14f85790116) (w 0x43b04007800a 0x2e00385c70013 0x1c00585c50009 0x1d6c2e48008800b)))) (q (q (q (w 0x1a4a004c5d7000f 0x1e2c01a804916ee 0x1c004878f0b8a 0x62003c0050002) (w 0x2e15c80098002 0x3600180210d15 0x15c0398539001d 0xac01086990116)) (q (w 0x34009c00100ba 0x47c06c400d800e 0x9415d84db020e 0x3843eb80f7014a) (w 0x1d5c38484ed01aa 0x1bc003800b0ea6 0x1400483f9083e 0x4407a40158006))) (q (q (w 0x18c01580130186 0xfe420f87610ea6 0x1bc003800b0012 0x140008003002a) (w 0x1245bb80428013 0x14004802d07f2 0xad4022400b8002 0x1400480310092)) (q (w 0x12434540118002 0x136a001c003000a 0x3dc01280d9023e 0x1a3c06a80e11596) (w 0xc27680490d06 0x2c003806f0012 0x1bc5ba80050022 0x14a001c0050022))))) (q (q (w 0x2945be40078056 0xac02e801b001e 0x14001802d001a 0x2e00485cb0002) (w 0xc1fc800d000d 0x1bc0058b750016 0x19ac0044003800a 0x1984001c0010006)) (w 0x185d50002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h15 h28 h36 h44 h48 h52 h58 h59 h64 h79 h96 h100 h106 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1131 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519⟩,⟨Z333,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2537,Z3944⟩,⟨(R (R Z668 u69 69) u79 79),(R u96 Z1586 96),Z2791,Z4049⟩,⟨Z956,(R u37 Z1908 37),Z3052,Z4156⟩⟩,⟨⟨(R u1 Z39 1),Z1201,Z2276,Z3641⟩,⟨(R u65 Z446 65),(R u96 Z1427 96),(R Z2593 u122 122),Z3984⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1698 65) 101),Z2837,(R Z4086 u48 48)⟩,⟨Z990,(R u37 Z1969 37),Z3178,Z990⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),(R (R Z2351 u42 42) u48 48),Z3767⟩,⟨(R Z506 u76 76),(R u85 Z1493 85),Z2646,Z4008⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1774 36),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4124 u48 48)⟩,⟨Z1041,(R u36 Z2023 36),Z3263,Z1041⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u15 Z2400 15),Z3899⟩,⟨Z532,(R u96 Z1540 96),(R u37 (R u21 Z2720 21) 37),Z4029⟩,⟨Z924,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2939 121),(R Z4140 u48 48)⟩,⟨(R u21 Z1078 21),(R u121 Z2102 121),Z3321,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),Z2205,Z3525⟩,⟨Z400,Z1381,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3952 u48 48)⟩,⟨Z684,(R u128 (R u96 Z1641 96) 128),Z2803,(R Z4056 u48 48)⟩,⟨Z967,(R u101 Z1932 101),Z3105,Z4161⟩⟩,⟨⟨(R u65 Z62 65),(R u96 Z1216 96),(R u37 Z2287 37),Z3665⟩,⟨(R u12 Z462 12),Z1435,Z2613,Z3991⟩,⟨(R u12 Z788 12),(R u36 Z1724 36),Z2850,Z4090⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1268 121),(R u106 Z2366 106),Z3816⟩,⟨(R u12 Z516 12),Z1510,Z2678,Z4013⟩,⟨Z896,Z1791,(R u128 Z2903 128),Z4128⟩,⟨(R u85 Z1060 85),Z2051,(R u128 (R u96 Z3299 96) 128),(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1331,Z2413,Z3904⟩,⟨(R (R Z560 u76 76) u79 79),Z1546,(R u101 (R u85 Z2746 85) 101),Z4034⟩,⟨Z930,(R u101 Z1890 101),(R u121 Z2943 121),Z4144⟩,⟨(R u21 Z1085 21),(R u106 Z2156 106),Z3327,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),Z2219,Z3560⟩,⟨Z405,Z1390,Z2577,Z3956⟩,⟨Z719,(R u128 (R u96 Z1651 96) 128),Z2813,Z4060⟩,⟨Z971,(R u101 Z1938 101),(R u57 Z3117 57),Z4165⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1222 96),(R u101 Z2311 101),Z3689⟩,⟨Z476,(R u21 Z1449 21),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3999 u48 48)⟩,⟨(R u96 Z823 96),(R u106 Z1755 106),Z2859,Z4095⟩,⟨Z1019,(R u101 Z1988 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1019⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R u106 Z2373 106),Z3822⟩,⟨(R u12 Z520 12),Z1520,Z2688,Z4017⟩,⟨Z901,Z1811,(R u57 Z2926 57),Z4132⟩,⟨(R u85 Z1065 85),(R Z2060 u100 100),(R u128 (R u96 Z3306 96) 128),(R u85 Z1065 85)⟩⟩,⟨⟨Z173,(R Z1339 u122 122),(R Z2432 u79 79),Z3911⟩,⟨(R u12 Z576 12),(R u15 Z1569 15),Z2766,(R Z4041 u48 48)⟩,⟨Z936,(R u101 Z1895 101),(R u121 Z3028 121),Z4148⟩,⟨(R u85 Z1107 85),(R (R u106 Z2166 106) u122 122),Z3491,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1180,(R u106 Z2250 106),Z3613⟩,⟨(R u65 Z434 65),(R u96 Z1421 96),(R Z2588 u122 122),Z3960⟩,⟨(R u15 Z728 15),(R u37 (R u1 Z1672 1) 37),Z2824,Z4064⟩,⟨Z982,Z1958,(R u121 Z3144 121),Z982⟩⟩,⟨⟨Z88,Z1235,Z2325,Z3746⟩,⟨Z502,(R u85 Z1475 85),Z2642,Z4003⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z2875,Z4099⟩,⟨Z1037,(R u101 Z1999 101),(R u128 Z3245 128),Z1037⟩⟩,⟨⟨(R u65 Z130 65),Z1305,Z2394,Z3854⟩,⟨Z528,(R u96 Z1529 96),Z2700,Z4024⟩,⟨Z920,(R u36 Z1825 36),(R u121 Z2935 121),(R Z4136 u48 48)⟩,⟨(R u85 Z1073 85),(R Z2086 u42 42),(R u128 Z3311 128),(R u85 Z1073 85)⟩⟩,⟨⟨Z286,Z1353,Z2488,Z3917⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u15 Z1573 15),Z2770,Z4045⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),(R u121 Z3038 121),Z4152⟩,⟨(R u85 Z1112 85),Z2170,Z3501,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1133 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,Z3945⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 Z1588 96),Z2792,Z4051⟩,⟨Z957,(R u37 Z1910 37),(R u128 Z3095 128),Z4158⟩⟩,⟨⟨(R u1 Z43 1),(R Z1203 u32 32),(R u37 Z2278 37),Z3644⟩,⟨Z455,Z1429,Z2594,Z3985⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),Z2838,Z4087⟩,⟨Z992,(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z992⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),(R u106 Z2356 106),Z3769⟩,⟨Z512,Z1500,Z2674,Z4009⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1775 36),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4125⟩,⟨(R u21 Z1046 21),(R u36 Z2030 36),(R u128 (R u96 Z3294 96) 128),(R u21 Z1046 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1322,(R u15 Z2401 15),Z3900⟩,⟨Z554,(R u96 Z1542 96),(R u101 (R u85 Z2736 85) 101),Z4030⟩,⟨Z925,(R u37 Z1878 37),(R u121 Z2940 121),Z4141⟩,⟨(R u21 Z1080 21),(R u121 Z2106 121),Z3322,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),Z2211,Z3545⟩,⟨Z401,Z1384,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3953⟩,⟨Z687,(R u128 (R u96 Z1642 96) 128),Z2806,Z4057⟩,⟨Z968,(R u101 Z1935 101),(R u57 Z3106 57),Z4162⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1219 96),(R Z2299 u173 173),Z3666⟩,⟨(R u12 Z470 12),(R u96 Z1438 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3992⟩,⟨(R u96 Z817 96),(R u36 Z1725 36),Z2851,Z4092⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1983 u167 167),(R Z3209 u122 122),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),(R u106 Z2367 106),Z3817⟩,⟨(R u15 (R u12 Z517 12) 15),Z1517,Z2680,Z4014⟩,⟨Z897,Z1808,(R u57 Z2923 57),Z4129⟩,⟨(R u85 Z1061 85),Z2052,(R u128 (R u96 Z3300 96) 128),(R u85 Z1061 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z1336 u122 122),Z2414,Z3905⟩,⟨(R u12 Z566 12),Z1553,Z2753,Z4036⟩,⟨Z932,(R u101 Z1891 101),(R u121 Z2944 121),Z4145⟩,⟨(R u85 Z1103 85),(R u106 Z2158 106),Z3328,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),Z2220,Z3598⟩,⟨Z406,Z1391,Z2580,Z3957⟩,⟨Z720,(R u96 Z1653 96),Z2814,Z4061⟩,⟨Z972,(R u101 Z1939 101),(R u57 Z3118 57),Z4166⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1225 96),(R u101 Z2316 101),Z3694⟩,⟨(R Z484 u42 42),(R u21 Z1452 21),Z2630,(R Z4000 u48 48)⟩,⟨Z830,(R u106 Z1756 106),Z2862,Z4096⟩,⟨Z1022,(R u101 Z1995 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1022⟩⟩,⟨⟨(R u65 Z127 65),Z1293,(R u106 Z2374 106),Z3823⟩,⟨(R u12 Z521 12),(R Z1521 u32 32),(R Z2694 u100 100),Z4018⟩,⟨Z903,(R Z1813 u100 100),(R u57 Z2927 57),(R Z4133 u48 48)⟩,⟨(R u85 Z1066 85),Z2064,(R u128 (R u96 Z3308 96) 128),(R u85 Z1066 85)⟩⟩,⟨⟨Z179,(R Z1340 u122 122),(R u128 Z2473 128),Z3913⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u15 Z1570 15),Z2767,Z4042⟩,⟨Z941,(R u101 Z1896 101),(R u121 Z3029 121),Z4149⟩,⟨(R u85 Z1108 85),(R (R u106 Z2167 106) u122 122),Z3495,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,Z1182,(R u106 Z2252 106),Z3632⟩,⟨(R u65 Z440 65),Z1422,(R Z2589 u122 122),Z3981⟩,⟨(R u15 Z730 15),(R u37 (R u1 Z1677 1) 37),Z2829,Z4083⟩,⟨Z983,(R u37 Z1959 37),(R u121 Z3150 121),Z983⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1239 57),Z2329,Z3747⟩,⟨(R u106 Z503 106),(R u85 Z1482 85),Z2643,Z4004⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4100⟩,⟨Z1038,(R u101 Z2000 101),(R u128 Z3246 128),Z1038⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u15 Z2395 15),Z3866⟩,⟨(R u15 Z529 15),(R u96 Z1537 96),(R u37 (R u21 Z2710 21) 37),(R Z4025 u48 48)⟩,⟨Z921,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2936 121),(R Z4137 u48 48)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2093 106) 121),Z3317,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z287,Z1355,(R u57 Z2490 57),Z3941⟩,⟨(R u15 Z622 15),(R u96 Z1580 96),Z2771,Z4046⟩,⟨Z945,Z1905,(R u121 Z3039 121),Z4153⟩,⟨Z1128,Z2181,Z3505,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1140 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3522⟩,⟨Z353,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2560,Z3948⟩,⟨Z671,Z1592,Z2797,Z4052⟩,⟨Z959,(R u37 Z1911 37),(R u128 Z3096 128),Z4159⟩⟩,⟨⟨(R u1 Z44 1),(R Z1206 u32 32),(R u37 Z2281 37),Z3661⟩,⟨Z459,(R u96 Z1431 96),Z2606,Z3986⟩,⟨(R u15 (R u12 Z778 12) 15),(R u101 (R u65 Z1704 65) 101),Z2839,Z4088⟩,⟨Z1001,(R u37 Z1971 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1001⟩⟩,⟨⟨(R u1 Z104 1),Z1256,(R u106 Z2361 106),Z3773⟩,⟨(R u15 (R u12 Z513 12) 15),Z1506,Z2675,Z4010⟩,⟨Z883,Z1782,Z2889,Z4126⟩,⟨(R u21 Z1050 21),(R Z2035 u48 48),(R u128 Z3296 128),(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1326,(R u15 Z2402 15),Z3901⟩,⟨Z558,Z1543,(R u101 (R u85 Z2742 85) 101),Z4032⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z4142⟩,⟨(R u21 Z1081 21),(R u121 Z2109 121),Z3323,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1158 85),Z2217,Z3546⟩,⟨Z403,Z1388,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3954⟩,⟨Z690,(R u128 (R u96 Z1647 96) 128),Z2811,Z4058⟩,⟨Z969,(R u101 Z1936 101),(R u57 Z3111 57),Z4163⟩⟩,⟨⟨(R u65 Z64 65),Z1220,(R u101 Z2304 101),Z3668⟩,⟨(R u12 Z471 12),(R Z1444 u76 76),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3997⟩,⟨Z818,(R u36 Z1728 36),Z2855,Z4093⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z3211,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1274 121),(R u106 Z2368 106),Z3820⟩,⟨(R u15 (R u12 Z518 12) 15),Z1518,Z2682,Z4015⟩,⟨Z898,Z1809,(R u57 Z2924 57),Z4130⟩,⟨(R u85 Z1062 85),Z2057,(R u128 (R u96 Z3303 96) 128),(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1337 u122 122),Z2420,Z3908⟩,⟨(R u12 Z567 12),(R u15 Z1565 15),Z2764,Z4037⟩,⟨Z933,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122),Z4146⟩,⟨(R u85 Z1104 85),(R u106 Z2161 106),Z3417,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),Z2221,Z3602⟩,⟨(R u1 Z408 1),Z1392,Z2583,Z3958⟩,⟨Z721,Z1659,Z2815,Z4062⟩,⟨Z980,(R u101 Z1941 101),(R u121 Z3132 121),Z4167⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1226 96),(R u101 Z2317 101),Z3703⟩,⟨(R u106 Z492 106),(R u21 Z1458 21),Z2639,Z4001⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1758 106),Z2863,Z4097⟩,⟨Z1029,(R u101 Z1996 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1029⟩⟩,⟨⟨(R u65 Z128 65),Z1294,Z2379,Z3824⟩,⟨(R u12 Z522 12),(R Z1524 u32 32),(R Z2698 u100 100),Z4020⟩,⟨Z906,(R Z1814 u100 100),(R u57 Z2928 57),(R Z4134 u48 48)⟩,⟨(R u85 Z1068 85),(R u57 Z2076 57),(R u128 (R u96 Z3309 96) 128),(R u85 Z1068 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1341,(R u128 Z2480 128),Z3914⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1571,Z2768,Z4043⟩,⟨Z942,(R u101 Z1898 101),(R u121 Z3036 121),Z4150⟩,⟨(R u85 Z1109 85),(R (R u106 Z2168 106) u122 122),Z3496,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1189,(R u106 Z2261 106),Z3635⟩,⟨(R u65 Z441 65),Z1424,(R Z2591 u122 122),Z3982⟩,⟨(R u15 Z731 15),(R u37 (R u1 Z1678 1) 37),Z2830,Z4084⟩,⟨Z985,(R u37 Z1960 37),Z3155,Z985⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2339,Z3749⟩,⟨(R u106 Z504 106),(R u85 Z1488 85),Z2644,Z4006⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1771 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4101⟩,⟨Z1039,Z2011,(R u128 Z3247 128),Z1039⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u15 Z2398 15),Z3868⟩,⟨(R u15 Z530 15),(R u96 Z1538 96),(R u37 (R u21 Z2716 21) 37),Z4027⟩,⟨Z922,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2937 121),(R Z4138 u48 48)⟩,⟨Z1076,(R u121 (R u106 Z2096 106) 121),Z3318,Z1076⟩⟩,⟨⟨Z288,Z1358,Z2511,Z3942⟩,⟨Z650,(R u96 Z1583 96),Z2776,Z4047⟩,⟨Z946,(R u37 Z1906 37),(R u121 Z3040 121),Z4154⟩,⟨Z1129,Z2183,Z3506,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524⟩,⟨Z373,Z1375,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3951⟩,⟨Z683,Z1597,Z2802,Z4055⟩,⟨Z962,(R u37 Z1913 37),(R Z3102 u122 122),Z4160⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1213 96),(R u37 Z2284 37),Z3663⟩,⟨(R u12 Z460 12),(R u96 Z1433 96),Z2610,Z3990⟩,⟨(R u15 (R u12 Z782 12) 15),Z1712,Z2849,Z4089⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1972 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1265 121),(R u106 Z2362 106),Z3774⟩,⟨(R u12 Z515 12),Z1507,Z2677,Z4012⟩,⟨Z894,Z1785,(R u128 Z2894 128),Z4127⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,(R u128 (R u96 Z3297 96) 128),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z157 36),Z1328,Z2409,Z3902⟩,⟨(R (R Z559 u76 76) u79 79),Z1545,(R u101 (R u85 Z2745 85) 101),Z4033⟩,⟨Z929,(R u101 Z1889 101),(R u121 Z2942 121),Z4143⟩,⟨(R u21 Z1083 21),(R u106 Z2152 106),Z3325,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2218,Z3557⟩,⟨Z404,Z1389,Z2571,Z3955⟩,⟨Z718,(R u128 (R u96 Z1650 96) 128),Z2812,Z4059⟩,⟨Z970,(R u101 Z1937 101),(R u57 Z3112 57),Z4164⟩⟩,⟨⟨(R u65 Z67 65),Z1221,(R u101 Z2310 101),Z3670⟩,⟨(R u12 Z473 12),Z1447,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3998⟩,⟨(R u96 Z819 96),(R Z1737 u42 42),Z2856,Z4094⟩,⟨Z1016,(R u101 Z1987 101),Z3231,Z1016⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1277 121),(R u106 Z2372 106),Z3821⟩,⟨(R u15 (R u12 Z519 12) 15),Z1519,Z2686,Z4016⟩,⟨Z899,Z1810,(R u57 Z2925 57),Z4131⟩,⟨(R u85 Z1064 85),(R Z2058 u100 100),(R u128 (R u96 Z3305 96) 128),(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1338 u122 122),Z2425,(R Z3909 u48 48)⟩,⟨(R u12 Z570 12),Z1566,Z2765,Z4040⟩,⟨Z934,(R u101 Z1894 101),(R u121 Z3027 121),Z4147⟩,⟨(R u85 Z1106 85),(R (R u106 Z2164 106) u122 122),Z3488,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1171 85),Z2222,Z3603⟩,⟨(R u1 Z414 1),Z1393,Z2586,Z3959⟩,⟨Z723,(R u37 (R u1 Z1666 1) 37),Z2823,Z4063⟩,⟨Z981,Z1957,(R u121 Z3143 121),Z981⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1228 96),(R u101 Z2322 101),Z3742⟩,⟨(R u106 Z495 106),(R Z1470 u157 157),Z2641,Z4002⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1761 u100 100),Z2869,Z4098⟩,⟨Z1036,(R u101 Z1997 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1036⟩⟩,⟨⟨(R u65 Z129 65),Z1296,Z2382,Z3825⟩,⟨(R u15 Z525 15),(R u96 Z1527 96),(R Z2699 u100 100),Z4021⟩,⟨Z908,(R u36 Z1822 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4135 u48 48)⟩,⟨(R u85 Z1069 85),(R u57 Z2080 57),(R u128 (R u96 Z3310 96) 128),(R u85 Z1069 85)⟩⟩,⟨⟨Z284,Z1352,Z2483,Z3916⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u15 Z1572 15),Z2769,Z4044⟩,⟨Z943,(R u101 Z1901 101),(R u121 Z3037 121),Z4151⟩,⟨(R u85 Z1111 85),(R (R u106 Z2169 106) u122 122),Z3500,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1195,(R (R Z2274 u76 76) u100 100),Z3639⟩,⟨(R u65 Z443 65),(R u96 Z1425 96),(R Z2592 u122 122),Z3983⟩,⟨(R u15 Z734 15),(R u101 (R u65 Z1692 65) 101),Z2832,(R Z4085 u48 48)⟩,⟨Z989,(R u37 Z1961 37),Z3158,Z989⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2349,Z3756⟩,⟨(R u106 Z505 106),(R u85 Z1490 85),Z2645,Z4007⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1773 36),(R (R Z2882 u52 52) u184 184),Z4102⟩,⟨Z1040,(R u36 Z2017 36),Z3252,Z1040⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2399,Z3896⟩,⟨(R u15 Z531 15),(R u96 Z1539 96),(R u37 (R u21 Z2719 21) 37),Z4028⟩,⟨Z923,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2938 121),(R Z4139 u48 48)⟩,⟨(R u21 Z1077 21),(R u121 (R u106 Z2100 106) 121),Z3319,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3943⟩,⟨Z651,(R u96 Z1584 96),Z2790,Z4048⟩,⟨Z954,(R u37 Z1907 37),(R u121 Z3041 121),Z4155⟩,⟨(R u21 Z1130 21),Z2188,Z3517,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
