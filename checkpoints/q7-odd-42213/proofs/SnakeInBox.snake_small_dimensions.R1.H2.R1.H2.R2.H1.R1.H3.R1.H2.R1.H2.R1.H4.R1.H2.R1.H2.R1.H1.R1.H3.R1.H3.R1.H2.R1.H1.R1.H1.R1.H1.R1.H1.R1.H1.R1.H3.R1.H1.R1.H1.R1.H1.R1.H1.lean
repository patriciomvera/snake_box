import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2603198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650862661696) (lf 57349) (lf 57349)) (lf 1532077) (lf 7315628109) (lf 67076786634802)) (node (lf 110511187370119) (lf 3691421747) (lf 14698586323) (lf 141304358969569)) (node (lf 117110136316053) (lf 11658630518499585720364) (lf 9150593986187708924056) (lf 3211583)) (node (lf 12953329809) (lf 46734412128261) (lf 53332690051153) (lf 98965710602256))) (node (node (node (lf 9463472261) (lf 138553498501216) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 6375989319) (lf 8523833403)) (node (lf 1207006484530044932) (lf 4026966066) (lf 990910679573217428) (lf 3227907)) (node (lf 10256777044238822162438) (lf 139100905971885) (lf 68725987057755) (lf 3342663)) (node (lf 11611218085) (lf 47833655336967) (lf 2900067) (lf 123155503644696))) (node (node (lf 4764917767) (lf 16040468655) (lf 1712209) (lf 141304224768237)) (node (lf 44533509529617) (lf 34088551858198) (lf 119311441649815) (lf 3326231)) (node (lf 2147688456) (lf 106115691405495) (lf 123709890928845) (lf 3293533)) (node (lf 1324087980348203014) (lf 44535120453641) (lf 66527500509225) (lf 100066832859176))) (node (node (lf 40133852209159) (lf 35737416572945) (lf 123709085556937) (lf 69826371108926)) (node (lf 12013723795) (lf 12685107355) (lf 136903762043033) (lf 3227943)) (node (lf 846764701211852940) (lf 35738289045536) (lf 69825498701903) (lf 3342701)) (node (lf 468400752277372964) (lf 972891882211819656) (lf 16040714415) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 15906513101) (lf 16778936498)) (node (lf 110510650499205) (lf 3691405331) (lf 14698569875) (lf 141304224751809)) (node (lf 117110136283269) (lf 12953559227) (lf 8255152219) (lf 3326271)) (node (lf 123705863905425) (lf 117111747322053) (lf 53332622934096) (lf 117657408552976))) (node (node (lf 10000375941) (lf 3288719399) (lf 6375989263) (lf 16980598971)) (node (lf 11611021453) (lf 99517816152213) (lf 1761367) (lf 3318163)) (node (lf 118207768879239) (lf 35738356244535) (lf 68725987057741) (lf 3260747)) (node (lf 99517413499013) (lf 13893181639) (lf 1605796) (lf 1376296))) (node (node (lf 11208302727) (lf 12819226767) (lf 53331750412305) (lf 1153060609606910172)) (node (lf 7674638247921714299016) (lf 104465887019174) (lf 972895731106496662) (lf 3211553)) (node (lf 720660063086346376) (lf 140200686117039) (lf 15101305037) (lf 3293535)) (node (lf 100616656707719) (lf 468414498119122952) (lf 7315497005) (lf 117659019165736))) (node (node (lf 40133852209157) (lf 91880723694654925561987088) (lf 1008921229322191048) (lf 141304358756543)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 136903762026697) (lf 3195179)) (node (lf 990895282450497676) (lf 141300197744817) (lf 12913288357932669026382) (lf 3260783)) (node (lf 97318121808009) (lf 745551) (lf 7449747505) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 15906611405) (lf 17181909208)) (node (lf 92919001391241) (lf 12148170899) (lf 50583239802948) (lf 1157564759124410560)) (node (lf 47830433718291) (lf 16980091067) (lf 14832853147) (lf 3227973)) (node (lf 1351717) (lf 13490495621) (lf 123710025212065) (lf 1245208))) (node (node (lf 13221666949) (lf 3154436111) (lf 14966989007) (lf 1144052860663316666)) (node (lf 13758734477) (lf 846776247694688404) (lf 52232641372183) (lf 3293449)) (node (lf 819738705199775878) (lf 69823350956079) (lf 12839492374438441861196) (lf 3293521)) (node (lf 810742502202318980) (lf 14430101703) (lf 1949894) (lf 1638472))) (node (node (lf 13355835527) (lf 35737416622121) (lf 6510223433) (lf 1153060608667254972)) (node (lf 1204243) (lf 855784546461073558) (lf 119311441764553) (lf 3326241)) (node (lf 972865490711134344) (lf 1144019871287689390) (lf 16980353237) (lf 3195235)) (node (lf 11745419399) (lf 110514274869385) (lf 15906480301) (lf 139649252048936))) (node (node (lf 40134926016521) (lf 106114751766697) (lf 1728595) (lf 1153061709118554334)) (node (lf 12147925139) (lf 1548349) (lf 123709622395033) (lf 3326251)) (node (lf 53328528744465) (lf 1153027620231151792) (lf 123710025162959) (lf 3252619)) (node (lf 92919873962120) (lf 1794255) (lf 60480388137008) (lf 138550679928886)))) (node (node (node (node (lf 2483134469) (lf 123159664394326) (lf 2483134469) (lf 2483134469)) (lf 12685025453) (lf 1695823) (lf 8523849851)) (node (lf 7379382255801213173892) (lf 837769598330101906) (lf 121510599237843) (lf 3162371)) (node (lf 47832446984211) (lf 12953559213) (lf 14698569883) (lf 3162439)) (node (lf 1315075283132653572) (lf 954875284611965060) (lf 9445746397716005191840) (lf 105563317338136))) (node (node (lf 1543577607) (lf 4058562945784431820814) (lf 16040714439) (lf 68727664902236)) (node (lf 113809185431687) (lf 34638307680279) (lf 51682885550102) (lf 3211543)) (node (lf 18143619768329) (lf 11732696719620923932726) (lf 15101305051) (lf 3178845)) (node (lf 30239321546759) (lf 963883583378350214) (lf 15973531814) (lf 2031736))) (node (node (lf 7305658333200028598407) (lf 3288719377) (lf 101553310987325458780586000) (lf 69826438225983)) (node (lf 10134659219) (lf 4228341811) (lf 136904298930391) (lf 3309861)) (node (lf 119859250946194) (lf 35738356162593) (lf 53332690034775) (lf 3178861)) (node (lf 26940786663461) (lf 972891882211819716) (lf 8523735087) (lf 116560312827956))) (node (node (lf 84122371432583) (lf 864788446912544936) (lf 6107619411) (lf 1148555359906676926)) (node (lf 12147957909) (lf 35738221977645) (lf 8265118743802991411352) (lf 3178813)) (node (lf 1297089473536073744) (lf 1153027620096835744) (lf 140202699579599) (lf 3309947)) (node (lf 483373) (lf 6241787981) (lf 59380607877168) (lf 117660629778496))))) (node (node (node (node (node (lf 155653) (lf 116561655005256) (lf 155653) (lf 155653)) (lf 1532079) (lf 3984911095072614285324) (lf 2056403)) (node (lf 110512261111943) (lf 3959857203) (lf 14295916691) (lf 141304358969537)) (node (lf 12147925125) (lf 11658900736126696767532) (lf 1794139) (lf 3244351)) (node (lf 15100813457) (lf 1459212463857270853) (lf 53332690051105) (lf 100065222246416))) (node (node (node (lf 10000343173) (lf 139653010145376) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 7449731143) (lf 13946306041455445753914)) (node (lf 9731940485) (lf 3557179428) (lf 972894631594852500) (lf 3252619)) (node (lf 100615582834835) (lf 16980091061) (lf 68725718605909) (lf 3162443)) (node (lf 99517145063557) (lf 1468216364308684806) (lf 15906414757) (lf 136349643374616))) (node (node (lf 4765048839) (lf 12819226791) (lf 53331750412361) (lf 141304224768189)) (node (lf 2951695233922430500872) (lf 30239925518358) (lf 118211661586583) (lf 3293467)) (node (lf 119307280507029) (lf 140200686117051) (lf 139103322218709) (lf 3342685)) (node (lf 100617059377319) (lf 44535120437257) (lf 1941613) (lf 105564391079976))) (node (node (lf 40134925950983) (lf 4362477609) (lf 114912724066449) (lf 141304358985967)) (node (lf 14161207443) (lf 16845873339) (lf 123709622493385) (lf 3309863)) (node (lf 990879889287708812) (lf 35738154827808) (lf 69825364451415) (lf 3162479)) (node (lf 468396903785332744) (lf 972891882211803272) (lf 139654017433774) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 14832738501) (lf 2039929)) (node (lf 92919001325701) (lf 11289668611578937106450) (lf 981902380739747986) (lf 141304224555201)) (node (lf 7822230218758660702340) (lf 139101174472891) (lf 6376087635) (lf 3350935)) (node (lf 123708011454617) (lf 13758963909) (lf 53332622934048) (lf 123154966773776))) (node (node (lf 11074117765) (lf 4228259887) (lf 7449731087) (lf 17114816731)) (node (lf 13758505101) (lf 103366241173668) (lf 52232641470535) (lf 3326211)) (node (lf 118209782161559) (lf 69823350956091) (lf 68725718556749) (lf 3293515)) (node (lf 12148121765) (lf 14430052551) (lf 15839297700) (lf 1474612))) (node (node (lf 13355786375) (lf 16040583343) (lf 53331750395977) (lf 1153060609606910140)) (node (lf 7674638256168252850316) (lf 104465887019158) (lf 999917878962077846) (lf 3244321)) (node (lf 7969714099905612644488) (lf 140200551866551) (lf 16980386013) (lf 3318163)) (node (lf 12282306727) (lf 468418346611163144) (lf 1639378441399271468) (lf 123156577386536))) (node (node (lf 40134925950981) (lf 106114751783081) (lf 941365585509941392) (lf 140204578824415)) (node (lf 10268876947) (lf 12550824091) (lf 119311307448473) (lf 3244331)) (node (lf 990895282853150860) (lf 141300197744801) (lf 12913288357382577635406) (lf 3285391)) (node (lf 792726454291169416) (lf 181425459019852) (lf 7315726417) (lf 117659958689846)))) (node (node (node (node (lf 872488965) (lf 136353669906516) (lf 872488965) (lf 872488965)) (lf 4094009357) (lf 14832738445) (lf 2040024)) (node (lf 110511187435657) (lf 12550856883) (lf 6174711890) (lf 1157564759124213952)) (node (lf 30238247673863) (lf 106115557138605) (lf 14967070931) (lf 3260741)) (node (lf 29140078370853) (lf 14295867589) (lf 123709890961569) (lf 92369177608216))) (node (node (lf 13221798021) (lf 7449468967) (lf 16040730831) (lf 2072701)) (node (lf 918828891648401540) (lf 103366241058964) (lf 51682885648454) (lf 3326217)) (node (lf 963853893275631750) (lf 69823216705591) (lf 12839492372788973043788) (lf 3162451)) (node (lf 1368103) (lf 118211393151111) (lf 1949862) (lf 1736788))) (node (node (lf 11208417415) (lf 26941189333009) (lf 53331750363153) (lf 2089087)) (node (lf 3422740499) (lf 4228358203) (lf 136903762043093) (lf 3178789)) (node (lf 972865490711117960) (lf 1581121) (lf 16980353229) (lf 3228003)) (node (lf 12282290311) (lf 119311039013063) (lf 138554371571884) (lf 100067638165556))) (node (node (lf 40134926082057) (lf 97318390276241) (lf 5839167571) (lf 1153061709118554302)) (node (lf 14295408787) (lf 35738222026805) (lf 136904298930329) (lf 3178801)) (node (lf 53330676293657) (lf 1153027620231151776) (lf 140202833862871) (lf 3187075)) (node (lf 96768366002312) (lf 14631420108) (lf 495455339618631728) (lf 139650191573046)))) (node (node (node (node (lf 4630618117) (lf 136353804124246) (lf 4630618117) (lf 4630618117)) (lf 15906250925) (lf 5436465223) (lf 8389615707)) (node (lf 7379454313395251101828) (lf 1482805) (lf 117112149942421) (lf 3187075)) (node (lf 47832446984199) (lf 139101174472877) (lf 9224371956933029675162) (lf 3211591)) (node (lf 1315079681447600132) (lf 1630279) (lf 9445746397716005126304) (lf 109961363914776))) (node (node (lf 2617319431) (lf 11879702695) (lf 13893165199) (lf 68727664902204)) (node (lf 113261375774854) (lf 30239992635415) (lf 119311441748167) (lf 3227927)) (node (lf 2147688470) (lf 11732696719620923932718) (lf 139103053766869) (lf 3195229)) (node (lf 30239724199943) (lf 1646665) (lf 8121032777) (lf 2064508))) (node (node (lf 1122313) (lf 35737416605737) (lf 123709085573321) (lf 69827176546398)) (node (lf 12013707411) (lf 4228341787) (lf 123709622509721) (lf 3326245)) (node (lf 10805797013) (lf 35738221944865) (lf 69825498701915) (lf 3195245)) (node (lf 22542605918217) (lf 7969930299079227113608) (lf 1648386740299874350) (lf 117659824472116))) (node (node (lf 92918464454791) (lf 797232803100295312) (lf 5839151123) (lf 141304359002361)) (node (lf 14295441557) (lf 68723839311925) (lf 9150593986187843240088) (lf 3277117)) (node (lf 10805780625) (lf 1613893) (lf 1008928926708973774) (lf 83572547584016)) (node (lf 483375) (lf 7315529805) (lf 1007699) (lf 123158187999296))))) (node (node (node (node (node (lf 155655) (lf 117661166649416) (lf 155655) (lf 155655)) (lf 12483674284) (lf 14027432133) (lf 2056371)) (node (lf 84122371432581) (lf 3557187603) (lf 14698602707) (lf 141304358772929)) (node (lf 14295408773) (lf 11658900734477227950124) (lf 6376104027) (lf 3277119)) (node (lf 15101075617) (lf 1459208065542299652) (lf 53332689952801) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 138555109113976) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 5302181903) (lf 17114833147)) (node (lf 95117487743109) (lf 4026966052) (lf 990909030104334484) (lf 3260675)) (node (lf 118207768879251) (lf 16980091053) (lf 53332555767885) (lf 3195211)) (node (lf 12148088997) (lf 1468220762757849094) (lf 1933508) (lf 138548666662936))) (node (node (lf 9597689991) (lf 11745419407) (lf 5436465225) (lf 141304224653533)) (node (lf 6493974569610265067656) (lf 34088551759894) (lf 999917878962176198) (lf 3326235)) (node (lf 119307280507017) (lf 106115691372719) (lf 15101305045) (lf 3211615)) (node (lf 96218610196615) (lf 468418346611163204) (lf 8389501005) (lf 109962437656616))) (node (node (lf 40133315338245) (lf 3288670225) (lf 123709085556881) (lf 141304358887647)) (node (lf 12013756563) (lf 12819325107) (lf 136904298930389) (lf 3326247)) (node (lf 990895282853200020) (lf 106115691421873) (lf 69825364418639) (lf 3211631)) (node (lf 468400752277372936) (lf 647245) (lf 7449976913) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 139651399532616) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 15906480325) (lf 17181909208)) (node (lf 110511187370117) (lf 12282405043) (lf 1744981) (lf 141303956119745)) (node (lf 1237015) (lf 12685107381) (lf 14967087323) (lf 3178821)) (node (lf 123708011454609) (lf 14295834821) (lf 53332622835744) (lf 138548129792016))) (node (node (lf 13221601413) (lf 7449485359) (lf 4058707078566841466894) (lf 17114816699)) (node (lf 112711552868493) (lf 103366241173652) (lf 52232641470487) (lf 3350935)) (node (lf 118209782145171) (lf 35738356211759) (lf 12839366271999406669900) (lf 3342667)) (node (lf 11611185285) (lf 118210990497927) (lf 15839297700) (lf 1490998))) (node (node (lf 10134610055) (lf 16040452239) (lf 5436448841) (lf 1153060609606779068)) (node (lf 7674638256168252850312) (lf 100617260679318) (lf 999917328870719638) (lf 3277089)) (node (lf 972865490711134356) (lf 140200551833775) (lf 139103053717709) (lf 3342687)) (node (lf 11342766215) (lf 468418346611146760) (lf 16980484301) (lf 136350717116456))) (node (node (lf 22541666230281) (lf 97318524493969) (lf 1008921229322158224) (lf 140204578824383)) (node (lf 99516071190675) (lf 16845856923) (lf 136903762026649) (lf 3260715)) (node (lf 1318945) (lf 141300197728433) (lf 123710025195735) (lf 3309935)) (node (lf 96768366002340) (lf 1695949) (lf 7315529777) (lf 123157516910646)))) (node (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 15906480269) (lf 17181909208)) (node (lf 110512261177481) (lf 12282388627) (lf 5704925252) (lf 1157564758855778496)) (node (lf 47830433718279) (lf 12953559221) (lf 16846151899) (lf 3293509)) (node (lf 24741763391493) (lf 13758931077) (lf 123709622460577) (lf 98966247473176))) (node (node (lf 7231862348606289805445) (lf 4228243471) (lf 14027448463) (lf 68727731888189)) (node (lf 1216014783430647814) (lf 1499191) (lf 51682885648406) (lf 3178765)) (node (lf 963870385950048390) (lf 69823216672815) (lf 123709890978005) (lf 3227987)) (node (lf 30239724216359) (lf 13893165191) (lf 15973531814) (lf 1753174))) (node (node (lf 13355901063) (lf 3288719401) (lf 5436416017) (lf 69827243663455)) (node (lf 5570224147) (lf 4094124083) (lf 119311441764505) (lf 3195173)) (node (lf 155037179789339) (lf 35738356260913) (lf 9298167940976811344076) (lf 3309923)) (node (lf 819750800968704134) (lf 119310502125705) (lf 1957999) (lf 105565196386356))) (node (node (lf 79791760533807327459983364) (lf 106114751766673) (lf 6107603027) (lf 1153061709118423230)) (node (lf 117110136283283) (lf 68723839311931) (lf 136903761928345) (lf 3244337)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 140202833862863) (lf 3219847)) (node (lf 96768365985928) (lf 1679437) (lf 60480387940400) (lf 109964048269376)))) (node (node (node (node (lf 4630814725) (lf 138552827412566) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 6376005711) (lf 8389615675)) (node (lf 7379454317793297612932) (lf 33538661834789) (lf 119311307415701) (lf 3195139)) (node (lf 10256632912558071889926) (lf 16980123837) (lf 1810525) (lf 3227975)) (node (lf 99517413531813) (lf 47834058006599) (lf 9445746397715736690848) (lf 116558433779736))) (node (node (lf 4764803079) (lf 12819243183) (lf 16040845519) (lf 68727664771132)) (node (lf 1187857) (lf 34638307581975) (lf 119311441748119) (lf 3277079)) (node (lf 1677901832) (lf 11732696719620923899950) (lf 14832853205) (lf 3244381)) (node (lf 1324083581899038726) (lf 44535120453701) (lf 8121032745) (lf 2080894))) (node (node (lf 40133315338247) (lf 3288703017) (lf 114912858284177) (lf 69827176546366)) (node (lf 14161191059) (lf 8254906427) (lf 136903762043081) (lf 3162407)) (node (lf 12684894363) (lf 35738289143856) (lf 53332690001999) (lf 3260781)) (node (lf 26940786647049) (lf 936859236700815496) (lf 17114718415) (lf 123157382692916))) (node (node (lf 110510650499207) (lf 864788446912544912) (lf 12470404365078758055954) (lf 141304359002337)) (node (lf 99516071190661) (lf 68723839311917) (lf 9150562459341049888920) (lf 3326269)) (node (lf 12953329817) (lf 46734412161093) (lf 1144037465621479630) (lf 1179664)) (node (lf 163831125229612) (lf 6241755205) (lf 1007667) (lf 136352327729216))))) (node (node (node (node (node (lf 141838207991812) (lf 123158724870216) (lf 141838207991812) (lf 141838207991812)) (lf 1417261) (lf 14832771277) (lf 1728691)) (node (lf 92918464454789) (lf 3959873587) (lf 14430134419) (lf 141304224751841)) (node (lf 14295670933) (lf 106115557187765) (lf 6241869907) (lf 3309887)) (node (lf 106113677861009) (lf 1459212463857246212) (lf 53332555735073) (lf 109960827043856))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 7449862223) (lf 16980599003)) (node (lf 112709673787525) (lf 103915996995749) (lf 990910679573102740) (lf 3293443)) (node (lf 100615582834823) (lf 1564735) (lf 68725987057749) (lf 3244363)) (node (lf 11342749829) (lf 118211393167559) (lf 1933476) (lf 139648178307096))) (node (node (lf 10134560903) (lf 16040452263) (lf 6510223439) (lf 141304224653501)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 999917878962176150) (lf 3178785)) (node (lf 119307280490633) (lf 140200686117047) (lf 139103322218701) (lf 3277151)) (node (lf 11745435815) (lf 3837283095438648967176) (lf 8389500973) (lf 116559507521576))) (node (node (lf 22541666164741) (lf 4362477585) (lf 123709085524113) (lf 141304358887615)) (node (lf 14161240211) (lf 12819325083) (lf 123709622493337) (lf 3162411)) (node (lf 990895282853200012) (lf 106115691323553) (lf 12913153249393756520526) (lf 3244399)) (node (lf 468400752277356552) (lf 745549) (lf 7449976881) (lf 109963377180726)))) (node (node (node (node (lf 9798992004) (lf 117661971955796) (lf 9798992004) (lf 9798992004)) (lf 4094009381) (lf 13758931085) (lf 2097401)) (node (lf 110512261111941) (lf 12550840499) (lf 51132995625029) (lf 1157564759124410592)) (node (lf 30238247673875) (lf 139100906021045) (lf 16846135515) (lf 3195205)) (node (lf 1008911880453030032) (lf 117111478853765) (lf 53332488618016) (lf 139647641436176))) (node (node (lf 11074183301) (lf 4228243495) (lf 14027448519) (lf 16846119099)) (node (lf 13758472325) (lf 99517749035156) (lf 47834326425623) (lf 3211529)) (node (lf 118209782145159) (lf 69823350956087) (lf 12839492374438441861204) (lf 3178833)) (node (lf 12148056197) (lf 13490512007) (lf 16040648871) (lf 1572928))) (node (node (lf 11208351879) (lf 1450033) (lf 6510223437) (lf 1139548160517701820)) (node (lf 7674638256168252833928) (lf 104465886920854) (lf 123709622509781) (lf 3293473)) (node (lf 972861642219094152) (lf 864796144299327662) (lf 14832804045) (lf 3162467)) (node (lf 12282355879) (lf 114912455614661) (lf 16980484269) (lf 138549740404776))) (node (node (lf 40133852274697) (lf 106114751783057) (lf 1008921229187940496) (lf 140203773386943)) (node (lf 117108257235091) (lf 9224227824150620029082) (lf 136904298930377) (lf 3309867)) (node (lf 35736342700049) (lf 869299194305052832) (lf 140202833862875) (lf 3342703)) (node (lf 792726454291169416) (lf 1794253) (lf 60480388137040) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 8707854109071898083468) (lf 2056315)) (node (lf 110512261243017) (lf 12550824083) (lf 6174711876) (lf 1157563659344150720)) (node (lf 47832447000599) (lf 139101174472885) (lf 14967070875) (lf 3342661)) (node (lf 29139809902597) (lf 14295801989) (lf 8302034753247350751392) (lf 100065759117336))) (node (node (lf 1105927) (lf 7449600047) (lf 14966972615) (lf 68726792364093)) (node (lf 96216999387271) (lf 34638307680295) (lf 47834259308566) (lf 3293455)) (node (lf 1253401) (lf 11732417495893935570990) (lf 139103322218715) (lf 3277139)) (node (lf 25841275035655) (lf 14430036103) (lf 1622182) (lf 1835104))) (node (node (lf 13356032135) (lf 4362477615) (lf 6510223377) (lf 69827243532351)) (node (lf 369322658980085779) (lf 8254890043) (lf 123709622509769) (lf 3227941)) (node (lf 14698111123) (lf 35738356260897) (lf 1826911) (lf 3342691)) (node (lf 1384489) (lf 119310502109321) (lf 8523735119) (lf 109963242962996))) (node (node (lf 79791760605864921497911300) (lf 106114751733905) (lf 5704933395) (lf 1153061708313116862)) (node (lf 10268876933) (lf 68723570860085) (lf 9150593986187843240136) (lf 3309875)) (node (lf 1297071879269580816) (lf 1153027620231053472) (lf 140202699612375) (lf 3277179)) (node (lf 385069) (lf 5436448837) (lf 60480119504944) (lf 116561118134336)))) (node (node (node (node (lf 306264566675865605) (lf 139652339056726) (lf 306264566675865605) (lf 306264566675865605)) (lf 11611185293) (lf 7449747535) (lf 8523833435)) (node (lf 1155085) (lf 32988906012708) (lf 990910679573217476) (lf 3219847)) (node (lf 10256777027746147745798) (lf 12685058221) (lf 53332555817045) (lf 3293511)) (node (lf 95119098552453) (lf 43435608825863) (lf 9445746396616225063072) (lf 117657945423896))) (node (node (lf 2617434119) (lf 11879702671) (lf 16040714383) (lf 68726725247036)) (node (lf 26940249612297) (lf 34088551858214) (lf 122610110881991) (lf 3293463)) (node (lf 17593863946248) (lf 11732696719070832541742) (lf 16980353243) (lf 3277149)) (node (lf 1324087979945549830) (lf 40136939708425) (lf 7047028777) (lf 98967321215016))) (node (node (lf 22541666164743) (lf 4362477613) (lf 123709085573265) (lf 69827176415294)) (node (lf 10403111059) (lf 12819341499) (lf 119311441666201) (lf 3211559)) (node (lf 10805747853) (lf 35738289143840) (lf 69825498701911) (lf 3309933)) (node (lf 216195324652584968) (lf 972888033719779464) (lf 17114718383) (lf 136351522422836))) (node (node (lf 92919001325703) (lf 1466419) (lf 14430150867) (lf 141304359002305)) (node (lf 117108257235077) (lf 68723570810925) (lf 9150593986187843141784) (lf 3162431)) (node (lf 15100813465) (lf 46734143692805) (lf 1843297) (lf 92368640737296)) (node (lf 1433773) (lf 7315497029) (lf 679987) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb2a414c085001d 0x68c159482b851a 0x186432f482d8206 0x20c623984b4905f) (w 0x20ce10e821f02c1 0x20d631c85fb0921 0xd0e1a183490409 0x3a41bc5fb0cbd)) (q (w 0xa8241cc081011a 0xc54156483b8502 0x20fe2bc84c4907b 0x2106207840b02d1) (w 0x7f419a81b5057d 0x1a8c36986eb0332 0x1c34c86a10d36 0x211608b813a9087))) (q (q (w 0x181c24d81a50561 0x21263018670908f 0x58c0b582e102b1 0x212e2fe82c085c3) (w 0x3a426c5ff0969 0x1284018884f81e6 0xa041604851893e 0x2156312864890a7)) (q (w 0x3a42bc4730925 0x132a42cc0ed01fa 0x215242dc571074e 0x19fc326485d8cf6) (w 0x404250485f8c4a 0x1a0c33d87fe90c3 0x209c344880090c7 0x1dd4392486390c6)))) (q (q (q (w 0x1d763b5875c90cb 0x1932433c18b0f6d 0xc5c42f48698c4a 0x21b6342859890d7) (w 0x19f431283210c99 0x201c275881090df 0x13c4273880290e3 0x19ec306487190e2)) (q (w 0x21d60e585b690e7 0x1f0c3fa87e50756 0xeac26448778ff2 0x21ee2fd865a90f3) (w 0x13c43db487d8966 0x1894325487f8f62 0x220e1d684ca9103 0x21a2442c32f0cbd))) (q (q (w 0x5f43d748878cfa 0x222e35c811c9113 0x1eaa446c19d0409 0x1ae408f488f81f2) (w 0x224e13882049123 0x225611a8231057d 0xa8a44bc389094d 0x170c32748998502)) (q (w 0x1afa44ec51d1137 0x1d2c39546bf8d52 0x227e0fe83eb0dde 0xab2450c0db001d) (w 0x3d400748a38522 0x1094215887c914b 0x10ae1d6800e884b 0x1bc243ec3170c99))))) (q (q (q (q (w 0x1282378c1fd0d5a 0x72416748a788fe 0x22ae191864c9153 0xd82456c6290409) (w 0x1dc435d48af864e 0x3e407d87d88d77 0x22ce2a884a09163 0x22d629e854f07e5)) (q (w 0x22de1ef840507c1 0x812360c6ad0d81 0x13d440d48b9842e 0x1384402481b89be) (w 0x129a40dc81b1012 0x22ee1c4854f01e6 0xab245ec295001d 0xd2c10248bf8646))) (q (q (w 0x230633d860e8697 0x230e0bf817d0ff5 0x1942462c17f0f6d 0x11cc24a48c78b86) (w 0x220e2b688829193 0x197a465c17f0295 0x181c16648cd8c3e 0x2346313851a919f)) (q (w 0x1252469c53f07e5 0x1bbc0fe48d58bfe 0x1aa610386a90ddf 0xb3246bc54b1155) (w 0x23660e583af117a 0x55e24481570a35 0x236e0948125001d 0x23760be80f902a5)))) (q (q (q (w 0x3a45fc28d117d 0xde246fc1270246 0x2142470c17d063a 0x4244524851916a) (w 0x238e1c983f2914b 0x153c1c48105094d 0x120424183f3001e 0x153c44b48e590a2)) (q (w 0x239e1c684a2912f 0x23a607f80ef001d 0x23ae197826306c1 0x169a476c67b103e) (w 0x186431e48ef8b86 0x23ce20485a491e3 0x23de23488f5880a 0x127a47cc32f06c1))) (q (q (w 0x23f61f988fb8726 0x3a47fc32f057d 0x240e07b890181d6 0x54a482c2fb11e1) (w 0x10342e9490781ee 0x242e1c685a89213 0x1822486c48107e5 0x13a4309462f8c5e)) (q (w 0x24462ff82a0921f 0x18c247dc54d11f5 0x11fc42849138406 0x245602b83b910a3) (w 0x23fc48bc5fd1109 0x19c248dc55f1233 0x1c43bd46718c4a 0x247e3b886a0923b)))))) (q (q (q (q (q (w 0x1692490c0070dd6 0x1c341c3492386f6 0x24961f587230d36 0x16942d482210ba5) (w 0x86c11081f4924f 0xc8410249298ba6 0x24b6156892b861e 0xfac003891f0e4d)) (q (w 0x1a7434f888a923f 0xba4318469f800e 0x222e14a86090596 0xa7a497c397124d) (w 0xa3415749318502 0x24d62af84b29267 0x81249bc5c30b49 0x17342d34939851e))) (q (q (w 0xa5c31486089277 0x6840078205127b 0x17342d285a7072a 0x250614082be927f) (w 0x8124a1c1ab0555 0x234a4a2c311064a 0x91405d48d38aa6 0x1aae35686aa928f)) (q (w 0x7d42d4821b1211 0x18e2356c1a50b4e 0x3c4007490991de 0xa4c30449498206) (w 0x248e49184909297 0x253634d870d0709 0x228a4a7c3eb0e46 0x228e00780f181e2)))) (q (q (q (w 0x254619386170cbd 0x12ca4a9c2930409 0x186431c495588e6 0x2566197894092af) (w 0x18e24adc6270c11 0xdec2d4495d926e 0x25862e683f292bf 0x1fe24b1c1730b15)) (q (w 0x11442c7496592aa 0x25a6269860c92cf 0x8124b5c2fb06bd 0xbec1b1496d8c5a) (w 0x7924b8c17312df 0x1cc4b9c5bf04c6 0x16fc22883ca92eb 0x1eb24bcc07312ef))) (q (q (w 0x45c25c497b822e 0x25fe14082c292fb 0x18ea4bec55f12f9 0x11442c649818b8e) (w 0x26162df81e49307 0x16324c3c5e70c75 0xbec41d498988ae 0x1a8c35080069317)) (q (w 0x17f40c889088d43 0xbec351c2a1054a 0x124a4c6c5271213 0x6442d6498f8bfe) (w 0x263c15149918b86 0x264e1bd8496931f 0xdec41a49958b52 0x265e2d385a90b86))))) (q (q (q (q (w 0x1f9c4ccc17311d5 0x25924cdc7c50fea 0x4fa4b2c7f90abe 0x45c25b499d80da) (w 0x1ed24d0c473133f 0x10141cc49a38abe 0x18be242862e934b 0x1dba4d3c0330361)) (q (w 0x43409d49a98de2 0x26b61ff86389357 0x26be0e789530595 0x3c1cc83ef1115) (w 0x222e2d285a70066 0x18224d8c28d0555 0x8144d7829305d2 0xa4400749b3839e))) (q (q (w 0x26de156882d136b 0x222a4dcc1c70409 0x222e30984c10976 0x2576293861912b9) (w 0x25741bd8527092d 0x248649081fc92bb 0xacc15681af1369 0x26ee0d589b0936b)) (q (w 0x9c4dec40d0731 0x69435685a70b52 0x80c44581d4937f 0xa441f786090c62) (w 0xcc0078399090e 0x222e02b85a50b4e 0x1e1422881710b1d 0x1b40ef49c18fea)))) (q (q (q (w 0x77e4ba878704c6 0x5cc0ef89670f89 0x91411d80c91382 0x222c3168683040a) (w 0xa44202840f0c12 0x3c1cc809d090e 0xcc0c881a50356 0x15c0d985a50b4e)) (q (w 0x182430b8638813b 0x6bc00784870522 0x174a0efc5c300ae 0xc449981d503fe) (w 0x77c2d4840d0732 0x18cc02b809d137e 0x20344bc87d0813b 0x1cc4b987d483bf))) (q (q (w 0x222e0c8895e848b 0x9144afc98f092e 0x17f415042458a4e 0x1f0c48487be9383) (w 0x1f5c48487f49387 0x77c34189c3048a 0xa5c30441df8a4e 0x81424382458c5a)) (q (w 0x26540d381a1001e 0x18cc02b857f0d26 0x5cc4b349958a4e 0x6cc4ca81de9387) (w 0x257c3f149958736 0x77c0e389950d06 0x6cc1cd895d013a 0x149c1d5848d0f22))))))) (q (q (q (q (q (q (w 0x1bac0fe409d8c1e 0x124c2fd863883bf 0x1f140e587e68dd7 0x1c9e39383ea92bb) (w 0xc3618f830d0409 0x17ec31e495f936e 0x169a4e2c491132b 0x9c49449c78ba2)) (q (w 0x16a420683991393 0x91410249cb8b4e 0x272c0d381a1001e 0x1f3c0e386130976) (w 0x209c307886312ea 0xeac02b81b31016 0x272e243893c848b 0x69c0d0800f040a))) (q (q (w 0x18241758168939b 0xe642428031005a 0x173c2e6820507e6 0x16a432386450c82) (w 0x1f440e389cd0b4e 0x218c33d880d12ea 0xec41d580570366 0xe62122c48d048a)) (q (w 0x91430749cf8066 0x274610e81b0848b 0x274e3fa89790f85 0x5024eac8d50545) (w 0x6b400749d780e6 0x27664cd89b3052a 0x266c0e783510595 0x194c4ec86090c52)))) (q (q (q (w 0xbc156499b8d12 0x276e4ba87a893b3 0x1a240d9839b13a6 0x184c26084bb1336) (w 0xeac04e82450c1e 0xab2122c0570f22 0x5cc4eb499b843a 0x71c02b89cc93bb)) (q (w 0x1b4c0cc4245848a 0x1c34c869b139b 0x2786344860e93bf 0xa624f1c1730f5d) (w 0xbac10240e581ca 0x19042e7851b0c12 0x24fc2d383f30c8a 0x12fc25d81c700ae))) (q (q (w 0x1e1a49fc3b10c26 0x24fa4f2c45108ae 0x5aa122c60f048a 0x173c327493f8146) (w 0x1cc037877e93cf 0xe6c4bc87a893d3 0x916122879113d7 0x12524f6c5cf0b4d)) (q (w 0x9143d849ef86f6 0x17f432f42458756 0x27ce4df81d493e3 0x1a6e34d8699000d) (w 0x9143dd49f58226 0x253434c409d813a 0x157c4aa4245800e 0x253608684b88d33))))) (q (q (q (q (w 0x1eba4fbc52710ad 0x27dc3da49f98d06 0x7524fdc09d0f76 0x17ec491495f92be) (w 0x248e31f863d0b86 0x1eba4fec113027d 0x1c0419b49ff8d12 0x280e33d87bc9403)) (q (w 0x1ed41cd8473126a 0x281e48d87ac940b 0x27604e8a0513f5 0x19ca4fdc473096d) (w 0x45c3da4a058c4a 0x27604e860e9413 0x1ec2505c97d0f69 0x134c3da4a0d8752))) (q (q (w 0x284604e87b2941f 0x102c509c53b07e5 0x284a50ac4a30942 0xc424f854d8a9a) (w 0x131c50a80d9001e 0x15c1d884d308fe 0x20124d1c5571346 0x25d63fc87c912ea)) (q (w 0x72c0d989db1419 0x252a4edc0570772 0x274a506c2050c82 0x13a44ed84e90d12) (w 0x183c508839b09a6 0x274e30981cb0f22 0x6cc4d189190f59 0x274c50886890f5e)))) (q (q (q (w 0x268e3078a030c1e 0x26de0e3892b136d 0x24b60ea828d1259 0x3a4e9c55f0b19) (w 0x71c4af49db8906 0x257e02b88a50396 0x120c509c1af001d 0x17fc1614a158c12)) (q (w 0xe5c2d44a17896e 0xa4450dc00f1433 0x285250ec8a5055e 0xa9e02b8a1d054e) (w 0x25d450ec117142d 0x183c15386310d06 0x257c3c881b30736 0xee41f882031346))) (q (q (w 0x73c3d68057121e 0x287e2698612854f 0xcc00742a7854e 0xa9c45289b49443) (w 0xb8c50a42a780ae 0x24cc156821d040a 0x257c15381d5051a 0x2743d98057114a)) (q (w 0x282c50f8a10813b 0x2392153c39b0f22 0x229602b83b909d2 0x2452153c2a70f59) (w 0x229645283ab09a6 0x71c39586a912d9 0x148450e897507d6 0x19e430b863d0a52)))))) (q (q (q (q (q (w 0x2504193832d0652 0x1e442d781b30736 0xea41d8841905f6 0x287440f46a9886e) (w 0x22941d886a911cb 0xa9c50881b30736 0x268c3dd87910f5a 0x6cc1cd8a1c8d53)) (q (w 0x134c42849158f22 0x1aa448a87f90762 0x1aa63d68a1100ae 0xe6c45283b111c9) (w 0x1a0c50887910366 0xa9e15387ad0d52 0x1ec2354c55f0b11 0x9fc165485193d6))) (q (q (w 0x184c2748850914b 0xa9c0e58a110f22 0x21461cb84a6854f 0x1f42472c38d093d) (w 0x182248ac7c90abe 0x1eaa4afc483052a 0x276307809d054e 0x274153c4ed0c25)) (q (w 0x334055846892eb 0x27ae0bd89a3818a 0x19ec23989350fc5 0xe6c3ec87e10fb6) (w 0x27430984e112ea 0x246c34c87e89417 0x5b4476491b8f7a 0x16c0388789019a)))) (q (q (q (w 0x206c3e487eb12e6 0x19ec270860b1236 0x1fdc4b288629037 0x24b411d81cf1036) (w 0xe6c0d98689136e 0x13841dc843b085e 0x15c42c861309ea 0x1a64431481b813a)) (q (w 0x5ec0664863902a 0x16c038878d11db 0x7543e7823b12e6 0xe6c43189bf0366) (w 0x218e405809d00ae 0x20ac30481230915 0x87410282df05c6 0xa340e78933055a))) (q (q (w 0x216440d881d10c6 0xfc4217843b1416 0x184c27084f50772 0x183c4ba809d00ae) (w 0x206e27086128877 0x122c5064863813a 0xcc00585a713da 0x122c304491b8732)) (q (w 0x8140d882930016 0x16942d486410b9e 0x73c14d87bb1236 0x15c1dc83f107da) (w 0x183c21d81cb10c6 0x246e27a86128877 0x274153843b013a 0x25964d385a48877))))) (q (q (q (q (w 0x10ec3da81b3140d 0x27fc307443b90c6 0x183a21dc43b12eb 0x10ee21d89b79406) (w 0x1eea501c2230ba5 0x13843da443b8876 0xe6c34c8a078c26 0xa9c3d94a0b813a)) (q (w 0x282c508c09d141b 0x285623f84c69417 0xbb617682eb0c11 0x28762e382ff0c75) (w 0x1d12505ca0b0f79 0x15ac432c3eb10ca 0x1fe417d89228ad7 0x25c0a949238a4e))) (q (q (w 0x28960ba877c9447 0x10ec513c5270925 0x282c341892308e6 0x9841b149238876) (w 0x27e64fc8a0a9453 0x1622491c9231421 0x206c4914a0b88a2 0x1ef2491c7ab013a)) (q (w 0x6bc1574a118abe 0x28b62e1863e9457 0x18cc30286790d25 0x284c1574a2f86a6) (w 0xe644934a3190b2 0x28bc518800b1467 0x10dc4fc82a70486 0x184c27a83b907da)))) (q (q (q (w 0x18cc491809d10c6 0x10ec02b85af0afe 0x28be071848a93f3 0xb8c16f8609135e) (w 0xa34499821d040a 0xfc44da89f913e6 0x216430984f50772 0x15c43182a71246)) (q (w 0x183c21d8633013a 0x10ee2ec865a813b 0xa9242cc9cf0b4d 0x10342d348638322) (w 0x249c4d385a69247 0x13cc30949338ba6 0x26d61bd84a6934f 0x1eda4e7c5c30be1))) (q (q (w 0x183c3de8681013a 0x27e623f84a293e7 0x13e24c2c0731309 0x792518c3b10752) (w 0x13643084a3580e6 0x181410b82aa946f 0xf2a51cc21b0c96 0x13943084a3b88aa)) (q (w 0x7fc1008350947b 0xd041a28204947f 0x290e2ef82049483 0x131251bc68d146d) (w 0xc241024a458ae2 0x291e1bb83730432 0x276614689d91361 0x2926242856d0989)))))))) (q (q (q (q (q (q (q (w 0x292e09684870991 0xaca526c12d001d 0x1e1a527c379042e 0x812528c07300da) (w 0x16aa529c3090632 0x1dd43874a5586f6 0x15402b82cc8e1f 0x296621c85e294af)) (q (w 0xddc1bc834514a5 0x2976230859e94b7 0x186432d4a5f8a8e 0x15b429c859894c3) (w 0x29961cd85b894c7 0x4341664a678baa 0x544011814c94d3 0x29b607c82b294d7))) (q (q (w 0x1c4537c4550799 0x29ce11d837694e3 0xb2253ac39b0b6d 0x152c3264a77839e) (w 0x29ee1a0820494f3 0x285253ec3470591 0x941594a7f899e 0x17542d84a818046)) (q (w 0x2a162e185aa9507 0x16da45cc23d1171 0xa3c45c4a878096 0x2a261bc82ad0566) (w 0xf32545c1010945 0x11fc5454a8d86f6 0xddc12086729517 0x10242cf4a8f8686)))) (q (q (q (w 0x1aae35580069523 0xf32549c5730995 0x29cc1644a9580e2 0x9943c74a97868a) (w 0xd4616f83509533 0xb221a5c34d0695 0x90c1664a9b848e 0x20ac1a8828d1056)) (q (w 0x2a761d783e086a3 0x131a4cdc99b055d 0xc9c1644a9f8ae6 0x2a8e11d82ce9543) (w 0x5aa552c34b1055 0x185c3274aa78056 0x85c13c4aa98b86 0xa341a882ac9557))) (q (q (w 0x12402780c486a3 0x2abe1328786955b 0x812558c5430941 0x2812559c31b0616) (w 0xdda55acab30482 0x1972551c3451546 0x13bc30a4ab78c32 0x2aee2e2894e9573)) (q (w 0x2a2618b8a8906e5 0x2af614682910269 0x216a027c04f128d 0xbac072485b89ae) (w 0xbae26a8a8a81cb 0x28e241ec0f91079 0x159421243218642 0xdb61b68ab4884b))))) (q (q (q (q (w 0x1a353c6a7000d 0x1a94003469d8d3a 0x1a9637381fc800f 0x7f2373c6e903f9) (w 0x1bdc14541fd8dda 0x1ba639183ea8517 0xfaa376c72507d5 0x1cac1f546f78e52)) (q (w 0xfae39683ea8e47 0x11f2392c73508f9 0x1ccc23e47298e6e 0x1cae3a985a088fb) (w 0x1682396c7570b41 0x1d542d047338ea2 0x16863a785a08e6b 0x188a39bc7770c45))) (q (q (w 0x1dcc37f46238ef2 0x1b763b986dc8dff 0x1d8a38cc7730e31 0x1dcc352474f8ee6) (w 0x1ba63b986e88d4b 0x168223ec77308f9 0x1dd436a45a18ee6 0x1cee3ba873a8dab)) (q (w 0x1a723a8c7750eb5 0x1dd4373469d8eea 0x1bb63ba86ec8dcf 0x1b5a399c7750e65) (w 0x1dc437046d78ee2 0x1c463b887108dc3 0x1c9238ec7710e39 0x1dc439547258ee2)))) (q (q (q (w 0x1d4e3b587688e57 0x1a389c76b0e25 0x1dac0fe40078ed6 0x1bde3b586f683fb) (w 0x1ada358c74b0d61 0x1d2c36146b78e96 0x1b3e3a586ce8d87 0x1c7a38ac74b0e29)) (q (w 0x1d2c398471f8e96 0x1d063a587408e63 0x1a9a3a4c74b0e91 0x1d2c39146a78e96) (w 0x1c2638587088e47 0x1b1236dc70b0db5 0x1c2c37246c58e16 0x1ace38586b28dcb))) (q (q (w 0x1b4237ec70b0df9 0x26bc16746d18e16 0x1d2e2df8a708e17 0x3a1b2c36506d9) (w 0x12842538483071e 0xa0c490436d8a86 0xa840cb8755850a 0x15d41f94757854a)) (q (w 0x8f413e475b8ade 0x69414882ae84fb 0x1da61a582ca8ec7 0x19c433a824b069d) (w 0xe84350476b8c4a 0x1dc625a84b908f6 0xaba3b9c26706c1 0x17e23bac28d0346)))))) (q (q (q (q (q (w 0x16ca3bbc5bb08aa 0xd241bb47798396 0x29ea1a4cab306ca 0xde41b9826f04ea) (w 0x24861a2837686cb 0x251e1b28ab304de 0xdca4d7c37b0949 0x92406243498692)) (q (w 0xbc1554249847a 0x11dc23a891e9473 0x29ee22883cc94e3 0x22b2545c8d50541) (w 0x22b6328864d0436 0x78255ac6250ce9 0x9bc1024abf8366 0x43c3504ac184ea))) (q (q (w 0x2b16193836e9587 0xfaa563c55b1199 0x17e2564c447089e 0x79244ec58f113a) (w 0xd8a565c13f057a 0x1c35e4acd84c6 0x1d7c2e540078242 0xa2416046bd8e46)) (q (w 0x26aa567c10f0ebf 0x147c2484ad182da 0xce40fd833c95a7 0x1eb41a387bc83f7) (w 0xcf62bb83f28673 0x2aaa56ac5ff0581 0x16c0f34ad78482 0x2b6e0fe86fa95b3)))) (q (q (q (w 0x41c2504305860a 0x10443264add8aa2 0x2b861d3883e95bf 0x17bc554caa90cb5) (w 0x2b962fe82be95c7 0x33a573c1b90585 0x2ad2574c0a30112 0x170c2f74aeb8cfe)) (q (w 0x2bbe227858e95db 0x4fa561c1131585 0x6043be4af180e6 0x1a9437c830095e7) (w 0xcec0fe87048603 0x128257ac2d30677 0x187431e4af789a2 0x29360978a4c95f3))) (q (q (w 0x2bee115822d0cb9 0x2bf6115822d0cc1 0x2bea57fc67f1101 0x2b96115822915ca) (w 0x1cba580c6a50de5 0xeac262472f8dd2 0x2c1614682ac9607 0xb12583c2471255)) (q (w 0xafa584c22b0452 0x19c0a04b0b8456 0x2c3e18b8b04961b 0x2bda588c3ab0b6d) (w 0x18143264af788fe 0x188432f4b138562 0x16c258bc32b162b 0x11fc2524b198756))))) (q (q (q (q (w 0x2c76178835e9637 0x196a58fc0730795 0x2c862b0858d083e 0xf2a591c32b06bd) (w 0x17c4fe4b258886 0x11fc2688878964f 0x2cae0ed82c29653 0x2cb623f81070949)) (q (w 0x1972597c3270cbd 0x15443d94b318c42 0x2cd630d863c9667 0x1bba591c2f51645) (w 0x16ca59bc25104b6 0x1c1419f4b39839e 0x2cee52684c68e0b 0x193a59ec4750921))) (q (q (w 0x245c1604b3f8c52 0xc540838b04922f 0x134423f8b029683 0x2d0e2ea865a9607) (w 0x7925a2c3ab07c1 0x156c3914b47836e 0x156c3934b498ac2 0x11d45694b4b8ac2)) (q (w 0x2d362ea866095a7 0x162a5a7c67b1101 0x1c6c1d24b518a4e 0x4341cd84cc96a7) (w 0x2d5e29387f096ab 0x132a5acc3a707e5 0xcbc48b4b5b8756 0x16c412381d4922f)))) (q (q (q (w 0x9c1ec4b5d8b6e 0x3d42514b5f87c2 0x28e651c82ac96c3 0xf6a56fcadf169d) (w 0x4bc2654b63808e 0x121c0074b65875a 0x2da6055816a96cf 0x178a5b5c41907e5)) (q (w 0x16c0f74b6d8866 0x1ec043800e96df 0x2dc62bb84c4810f 0x194c2d889f30b65) (w 0x2dce17d863a93e7 0x2dd62a0853507e5 0x18425bbc0df02b1 0x13a430a4b7989c2))) (q (q (w 0x5c4229858c96f7 0x2dfe22d859c96fb 0x3a308c6870c21 0xeac5254b818102) (w 0xd0c1898a4e9707 0x1a2c5444a4f8d0a 0x2e1e2798610970b 0x9ea5c4c543094d)) (q (w 0xd1c1a44b8b8436 0xde45c586508693 0xd1c5518a469717 0x1245434a478d0a) (w 0x2e3609584c6950f 0xd225c7c5cf0c95 0x19fc50243498cfe 0x4ac46784c89723))))))) (q (q (q (q (q (q (w 0x2e5622b85f89727 0x2a3e18c8a8f14a5 0x54a5cbc37b1509 0xe8a5ccc14d008e) (w 0x188444f4b9b8846 0x198432f84230bb2 0xc641b74b9d8966 0x2e862d184a4973f)) (q (w 0xab430286070c9e 0x16c404e85b29747 0x3dc0428148974b 0x24de1bd8936974f) (w 0x132254dc24b1535 0xe342534ba988fe 0x16da5d6c4e91757 0x154442f4baf83a6))) (q (q (w 0x14c0074bb1863a 0x2ece16582c901b2 0x196a5dac1170969 0x4543554bb78bae) (w 0xfac3b88bb98222 0x10942164bbb8e4e 0x1c9a212c5d7073a 0x11fc24f442d8dae)) (q (w 0x2efe26e8612977b 0x19dc33a8a9b12d9 0x40c5154bc18696 0x250e18989429787) (w 0x2eaa472c4e311c9 0x133c4534bab89c6 0x2f1e0378a6e978b 0x28ea5e4c5430ca1)))) (q (q (q (w 0x6344a34a3b80de 0xc7e18f89ba928f 0x162a4ddc12f1751 0x124a5e5c5210ab2) (w 0x22e25e6c5050a16 0x2f3e1bc837305ce 0x2f4624f80310941 0x28825e9c08b120d)) (q (w 0x2f5615982ad0522 0x19725ebc1730275 0x17545d24987930e 0x2186273886097b3) (w 0x2f6e082838f094d 0xea62ee83a90b61 0xb825eec1a50565 0x116c2cb40af815e))) (q (q (w 0x8840d84bdf8ae2 0x2f8e18e865097c3 0x19325f2c097029d 0x2fa633f8be7863a) (w 0xf7a5e7cbcf0565 0x15443274beb8756 0x189418d864a97db 0x1b5c0cc4bef8b9e)) (q (w 0x235e31288d697e3 0x52a5f9c5cd0c9d 0x8607b816b0042 0x13225fac45f0b39) (w 0x19425fbc4c7086e 0x19ec55a4bf98b9a 0x128420584a297f7 0x2ffe1d8883e97fb))))) (q (q (q (q (w 0x2212130c26106c1 0x1a3430a4c018c32 0xa04300461589e6 0x30162a084a69807) (w 0x301e2628055098d 0x30021d9c3b30995 0x3ec4594c018abe 0xb82604c47f09aa)) (q (w 0x7342db4c0b8156 0x2a443284c0d875e 0x1a2c0c585989523 0x30462308596981f) (w 0x304e230838b07b5 0x220e42d888307e5 0xeca60ac4830941 0x220a1d9c5710252))) (q (q (w 0x20409483ad1826 0x89611285d29107 0x2342609c48311cd 0x1a2c43e4c178ada) (w 0x306e197835c9833 0xf6a60ec6030c91 0xbf44c04c1f811a 0x308619782c09303)) (q (w 0x11542fb4c238502 0x12146034c2584ce 0x30a613185f6984f 0xaca615c48710f1) (w 0x24ec1cc86470062 0x69450f85a90b4e 0x20421883da985b 0x592617c1290996)))) (q (q (q (w 0x229a618c17d01f2 0x2ef2453c10109aa 0xc9c1684bbd871a 0x30d624284c69867) (w 0x2f862d48be10b49 0x304a61bc1cb03e1 0x2040a84c1381de 0x17e261dc1271873)) (q (w 0x30fe3278c3d8b86 0xf8a620c347059d 0x150c24f4c43812e 0x311e0e582cc988b) (w 0x3126024804b1725 0x312e0d280ed055d 0x6c2626c09702a1 0x12742d44c4f843e))) (q (q (w 0x314642682c2893b 0x132c26383b716cd 0x314e12085e296cf 0x31560d2828f0555) (w 0xfaa449c26b1125 0x227a62bc4010a0a 0x1e4262cc333066a 0x251459f4c5b82e6)) (q (w 0x149c4e24b3f840a 0x317e17d85ca98bb 0x305e29b8485182d 0x116e22d846107e5) (w 0xb02630c34b1409 0x812631c117109a 0x1934324822305be 0x1d563aa82a098cb)))))) (q (q (q (q (q (w 0x1a7a5b8c48516e1 0xa941408285003a 0x136c2654c678542 0x2b9c0cc4c698256) (w 0x77c35386d70236 0x84431f4c6b8dde 0x2a5a636c2ff053e 0xdcc5298a8f0c0a)) (q (w 0x12da547c3470d0a 0x2a5e08d82c30086 0x322637c41b0745 0x23c20afc0cd02be) (w 0x266c5524c718a3a 0x1dd607e877498e7 0x4ce0e480df0265 0x50243dc87b0969))) (q (q (w 0x31240a84c7580da 0x31de0d589ec9893 0x31e623f84d111cd 0x193a03ac6b300e9) (w 0xd8c28e85c305e2 0x115c0ba858f0bf2 0xffc1e246b384ce 0x1a06340860e98f7)) (q (w 0x31f630c855f0cb5 0x133263fc6830c1d 0xc1c62a4c81821a 0x320e1de8588860f) (w 0xee2642c4eb11cd 0x32262d98c878872 0x49c645c07f0291 0x323e1c684a4991b)))) (q (q (q (w 0xdca648c2930591 0x13c45114c93863a 0x52404b84f69447 0x14945774c95829a) (w 0xe1438986fa95df 0x154432646fb8606 0x3266218859e992f 0x24d264dc3f90a65)) (q (w 0x3276590841b0bf6 0x327e25c8a6710f5 0x30aa650c08b02a5 0x137c43c4c2b824a) (w 0x2a462a38a909947 0x329623f84cf1561 0x892653c5450941 0x19fc5f74225882a))) (q (q (w 0x2ef62688bbc97df 0x30aa609c4eb1825 0x135c5ef4c2b89be 0x30c618a8c3097bf) (w 0x2b7a1b6c4e306d9 0x137c4414adf8c4a 0x251e34589469107 0x317a654c17d151d)) (q (w 0x6145234c5f841e 0x10962b28424948f 0x11b623783ed08d9 0x2b7a237c2911895) (w 0x11142124adf8cf6 0x312e041800e884b 0x32ae28f852507d5 0x194458986031741))))) (q (q (q (q (w 0xc8c2a88b138c9a 0x24743cd4ba1820e 0xb4c0ef491d94a2 0x32b6396860094a3) (w 0xe8408c82b90d56 0xae625984b5105e 0x1cb2657c47306fe 0x32bc2484cb18de2)) (q (w 0x19f43384caf88e6 0x32d608b88309967 0x32de313853f1155 0x4f265cc40d0ca1) (w 0x32f608b8cbb80e6 0x12da65fc4670b3d 0xafa660c47b0222 0x26ba661c2d305aa))) (q (q (w 0x26be25983c508e2 0x1cd2662c1170279 0x44425a4cc78e46 0x1fc0e481f09993) (w 0x1bb43a285689997 0x333624284cc8e8b 0x333e08c82890585 0x334629589ad0921)) (q (w 0xf2a669c2330bb5 0x33561ce8955083a 0x53266bc2090335 0x54a66cc12501da) (w 0x1ed266dc4e70316 0x198c3044cdd9422 0x337e237800e8cc7 0x133264ccc990b31)))) (q (q (q (w 0x142c2c44ce18ae6 0x8cc2fb4ce38a0e 0x17ec5db4ce58452 0x339e2678c44976f) (w 0x17bc2fb820d0d79 0x1ca6285872899d3 0xb0415f803f023d 0x11c02584ca823f)) (q (w 0x29261d58a4899d7 0x33b630f85630cb5 0xe8a677c84b0cb9 0x159444f4cf18e42) (w 0xa0c1504cf38ac6 0x119422f83f299eb 0x16341fc858a99ef 0x1fc0e481f299f3))) (q (q (w 0x33f608684b499f7 0x33fe35386e30379 0x326c680c6f70e7d 0x3416286857c9a07) (w 0x341e0bd809102a1 0x1842684c5650cc1 0x11442fb461189b2 0x156428f858a9a17)) (q (w 0x1cdc2af86609a1b 0xca459b47378c02 0xf12687c35f06c6 0xd0a688c443073a) (w 0x4b42634d1397de 0x193c3d24d15890e 0x32e268bc51d0a4e 0x23c0074cb98816))))))))) (q (q (q (q (q (q (q (q (w 0x7cc01281ec9a33 0x347630286489a37 0x347e0c584db0b3d 0x34860948ceb0295) (w 0x348e303812b0595 0x14b2692c12b1429 0x312693c6e90e72 0x34a60428ac1014a)) (q (w 0x2502695c1ad0b59 0x316444f8ab70466 0xbfc17b852b0a46 0x196c20e85ee9a5b) (w 0xe742594d2f8bae 0x7f43824d318aca 0x34ce1db85b68e0b 0x15643934d35839a))) (q (q (w 0x70c4a94d378aba 0x254e16782cb0387 0x70e16781c30ed1 0x247a3b4c34b0cf1) (w 0x13ac2534d3986fa 0x34f61c780ff1a77 0xb0269fc1b314c9 0x16e26a0c281022e)) (q (w 0x12c1dc4d438366 0x1c9c38e83a29a8b 0x352609582cc9a8f 0x32be30c855f195d) (w 0x352e0a880d902a5 0x116252ac19114a9 0x171c44f472f8e5e 0x336e07f8cda9a9b)))) (q (q (q (w 0x33c2546c0731519 0xe6c4a64cf18d56 0xe624a6c5b905a2 0x17fc4cf4d4f8062) (w 0x25942d34d518586 0x354e23d860092cb 0x5226aac72b0c01 0x46425a4d5781ee)) (q (w 0x356e09581509ab3 0x245e2af8117122d 0x267a6aec9f1057d 0x339a4cfc11715aa) (w 0x11fc5e84ad588fe 0x83c3734ce78a86 0xbe43784d5f8dbe 0x5cc1b04d6185e6))) (q (q (w 0x224634e88909ac7 0x18e26b2c19703cd 0x79a6b3c61b0a46 0x186431d4d6980e6) (w 0x35b635386e29ad7 0x5326b7c4510d51 0x11342fc4d7181f6 0x35d623884929ae7)) (q (w 0x77a6bbc0691585 0xbc0d84d799586 0x35f6141829e9af7 0x247a6bfc71d0749) (w 0x148c59e4d818ac6 0x360e1428006967b 0x112c1e683fd0b1d 0x361e561813a9b0b))))) (q (q (q (q (w 0x17da6c4c2f719e9 0x1cc1e64d8b8bae 0x363e23385969b1b 0x1a826c8c22f03c9) (w 0xd726c9c1df0372 0x141431c4d9584c6 0x14845644d978c36 0x18ea6ccc58b0b1a)) (q (w 0x19da6cdc61d05ee 0x17640ef4d9d864e 0xbf412f835c9b3f 0x368e564858c9b43) (w 0x17dc6d2c20d0bdd 0x36a61bd88c89b4f 0x163a4b5c17312d5 0x95c44f4dab8a4a))) (q (q (w 0xec6a84dad85e6 0x5526a8c117007a 0x1b9c36f42db85b6 0x36c61fc85f89b5f) (w 0x171431c83f90bdd 0x107421083c49b67 0x36be6d781bc9b6b 0x36de198832b0ddd)) (q (w 0x3392668c47319a1 0x9c2534db988aa 0x36f621183ea9b77 0x2f8e345854b17c5) (w 0x16b2428c10510a1 0x6cc16243d187a2 0x370607c8c949b7f 0x1a826e1c2370bed)))) (q (q (q (w 0x2fc40ef4dc58236 0x371e07f814e97e3 0xd744a081d9053d 0x2f9626f8be49b93) (w 0x35c26e5c2150bf1 0x181c2664d7182fa 0x9860ba82609b9b 0x373e02f81150279)) (q (w 0x3746213841d0bed 0x34226e9c01d03cd 0x253c38a8dd59b6e 0x14243004dd7870a) (w 0x376e2118a609bb3 0x14c26eec5650966 0x14c26efc6f70e7e 0x12cc5dc8bcd0e86))) (q (q (w 0x124c24a83fd096e 0xfa42984de188e6 0x379663784b29bc7 0x193a6f3c5231669) (w 0x37a6400862515da 0xce442f882b0fe5 0x36426f4c3231bd2 0x188419b813915fa)) (q (w 0x37a432d86610b1a 0x18cc28e810d0a62 0x79c11481c09bd3 0x15241f94deb83c6) (w 0x1b40f34ded8a72 0x1ce421086e89bdf 0xff45e685311bc2 0x37862398493092a)))))) (q (q (q (q (q (w 0x157409d8bb91955 0x37c623984930b06 0x2ee4355805f0279 0x37d602181e29be7) (w 0x18040cd81f90515 0x1b7c36c85091bd6 0x1cb4039839d1776 0x2ee4122869d0d4e)) (q (w 0x12cc08a8111022e 0x185c32d428b87fa 0x221c3db4df78c9e 0x37ee6f183a29bf3) (w 0x746fec26303cd 0x1ebc1458dff802e 0x11cc14d8493092a 0x7dc0e04e019062))) (q (q (w 0x37ac66b819b03ca 0x1a9c36f86d91c07 0x1a2c3db4e058d3a 0xfa42118de89c0f) (w 0x1c7c38183a318de 0x1b7c37186e10e76 0xdfc00b801d1bd6 0x45408b829b0516)) (q (w 0xff41a984b31062 0x1c0e2398493092a 0x1cee19c831506dd 0x37aa6f4c7bb14c2) (w 0x108c704c3eb0dca 0x93c3dd85231bd2 0x7458681e702da 0xff4381828b002e)))) (q (q (q (w 0x45c14d8493092a 0x11cc2598831022a 0x37a634287ec8e07 0xfaa381c7031c01) (w 0x2ee41228b1f083a 0x1eba58fc4b10222 0x5c00e81e704c6 0x373c24983fd163e)) (q (w 0x11cc24a8703179a 0x1cec2b28e089c03 0x38040f3824f02da 0x2c7c00b801d161a) (w 0x373c3818bcd022e 0x11cc249849507fa 0x1cc033894e8e77 0x1cec25b813d0842))) (q (q (w 0x124c24a8bcd07fa 0x1eda381c70308e6 0x1084678473b830a 0x3826197865c9c03) (w 0x1fca311c6230c01 0x792705c7f110d6 0x91266bc1e319ae 0x253a706c017077e)) (q (w 0x4f42108017077e 0x5c0a04e0f896e 0x124c6f885831c23 0x1ea26f8c473092a) (w 0x2f3470747038e06 0x124c24a83fd1062 0x18dc1524e1388e6 0x28d4117835c8c6f))))) (q (q (q (q (w 0xa7437787af166e 0x14c428486010506 0x1a9c39a8df30e86 0x1b7c1228deb0326) (w 0x4540888e0d0d3a 0xa2c08b83fd0966 0x11cc41884950926 0xa742918bba853b)) (q (w 0x4540888245073a 0x12541fe84b31062 0xc0a14ec4730926 0x37ce1058adb95b6) (w 0x1ebc1ad82a50f55 0x5c00e8b0d03ce 0x1c0c2398495053a 0x79411880c2853b))) (q (q (w 0x180414186ef04a6 0x14c405081790a12 0xef439a8deb0326 0xa2c70682450282) (w 0x1d0c3538353022e 0x1a7436f86c91772 0x12cc088869b0d6a 0x12541fe8831022a)) (q (w 0x2eea050c4730926 0x2842918245073a 0x444249849507fa 0x11cc2598831022a) (w 0x8c611b83368143 0xa8c15282831be5 0x227a129c3530f56 0xdba145ca610846)))) (q (q (q (w 0xbc417f828b0672 0x1eac15182a50506 0x93c11482530a46 0xff400e81e303ce) (w 0x2c34249849502da 0x45c14e80a100ce 0x1c0c23988310966 0x373c58f8e0e8143)) (q (w 0x124c24a83fd179a 0xfaa050c0a108e6 0x158c2b2861919a2 0xa7638187aa84a7) (w 0x1ad637386df1bd5 0x2c7e0f181e70452 0xa945ddc2830416 0x79c14e8df38546))) (q (q (w 0x19c24a8cc5003a 0x28623980a10002 0x2ee4122839d07d5 0x2b6a14ec1150222) (w 0x79c141820b0452 0x7415182a503c6 0x38340a08173053a 0x125428f85250a4e)) (q (w 0x44408a87ab0926 0x37c423988310966 0x36f2050c7030142 0x36dc32f86610a12) (w 0x2a44235429d8d4e 0x20bc11b828a8e07 0x2843d4428b94c2 0x235e33e88d69b7b))))))) (q (q (q (q (q (q (w 0x1e543d087a70f4a 0x235e46b87bc9c2b 0x28e40e980ed001d 0x28e61468b05059a) (w 0x1c4438c873d1bf5 0x1041fe83850e1a 0x1b6c3964dfb8966 0x1b4c3708e029c2f)) (q (w 0x380a70cc6e90e4e 0x1b6c37286ab0232 0x386e1ce83bf07d6 0x380a2b7c56f07e5) (w 0x18644a783bf0572 0xae61f586e50db6 0x108c15c837f1a8d 0x387629182b994c2))) (q (q (w 0x335a45fc0f9117d 0x380a70fc6010576 0x168439686d30dca 0x34c1df86011c43) (w 0x104442869f1bf6 0x386c6fd4e238966 0x1041fe8e230a12 0x11cc41887af0966)) (q (w 0x6cc14682cc9bf7 0xaf45a685b49c37 0x4343ea8e1b0fca 0x6cc23984b30736) (w 0x1b9c36f81c0969b 0xcbc5cd86609c37 0x96c59b871f1c36 0x78c1148b4d162e)))) (q (q (q (w 0xdfc00b801d03ce 0x11cc25980411bf6 0x1041fe8e1d1062 0x2d3641884730966) (w 0x14743de8323110d 0x1eec46b87aa9737 0x142470c48d78f6e 0x38140698e210c02)) (q (w 0x1b642848e1e9bf7 0x1afc08e4e058e5a 0x180438f87348d7f 0x38661f485090746) (w 0x31ca46bcb4d11ad 0x20043f280f9051a 0x66c0f04c738faa 0xd7419f81f7045e))) (q (q (w 0x180430e8635166e 0x1c5437f85a10db6 0xe14069870d0e2e 0x66e02083fd048a) (w 0x66c1ce83bf1bf5 0x4342398c731bfe 0x247a0cdc04107fa 0x1eba639c37f073a)) (q (w 0x351c20d84231852 0x148c0cd811918e6 0x12541fe8b4d11ae 0x11cc25980410926) (w 0x66e6de87911062 0x1c5c36e86db1c05 0x17ba46bc3850e1a 0x31bc211825d0b96))))) (q (q (q (q (w 0x1b8c3a8871f0746 0x740f38deb0dbe 0xe746fd4b4d91ae 0xff42398b4d06fe) (w 0x28e43f64b4d8082 0x1eac3dd8c19062e 0x1c342d086010c2e 0xefc706838501a6)) (q (w 0x14740868b4d002e 0x11cc259804107fa 0x108c6844a399062 0xaf415d8e191a8e) (w 0x3834122801d03c6 0x2d361fe80410232 0x31cc35586a71c09 0x464706847306fe))) (q (q (w 0x2d34702c3fd0082 0x20c423984b31472 0x21ac5cd88229473 0x2d3628e87bb0f56) (w 0x2e6e18b868b06f1 0xae251cca391699 0x20c423984b30082 0x2c146f487f28573)) (q (w 0x3e46188315179e 0x1f4a5a6c3531186 0x2d343ee87e3148e 0x11cc53a84b2948f) (w 0x91400e81e30366 0xae452381191c0a 0x1041fe851d021a 0x148c41884730966)))) (q (q (q (w 0x298452342b99472 0x38344a781190846 0x148c15c8017077e 0x36f43c8819b1472) (w 0x12541fe851d021a 0x11cc25980410926 0x1aac14e419b9062 0x147434a88aa853b)) (q (w 0xae629387a50afe 0x28e63ff88bf0fc9 0x108c2c683591a11 0x2c5c128889f0836) (w 0xb5c3004a4784b6 0x1b04001811c969b 0x108c08eccab129e 0xae430b865b110a))) (q (q (w 0x1e6428f804107fa 0x38146fd42b98ca6 0x11cc1bf839d077e 0xae26f4c04107fa) (w 0x106c6a342b98c16 0x345c2e182630bf2 0xc8c15c87a70c4a 0xff43ca87a50f32)) (q (w 0x37a4293851f0082 0xae641884730966 0x108c0f182bd1a11 0x38341228d47003a) (w 0x47268bc0410232 0x1c5a08ec51f07fa 0x1d61c288d700ea 0x1d446bc0171ba5)))))) (q (q (q (q (q (w 0x47420d858d02ea 0x37a468b8041148e 0x11cc25983fd0a3e 0x28e43ea4a479062) (w 0x147c1fe8d17148e 0x11cc2598de90a4e 0x2bb215cc2b91062 0x351c327841b0846)) (q (w 0x1ffc19188010c4a 0x30a251cc0410faa 0x374e20d8a478846 0x351a6fdc1b30b6d) (w 0x37a415c8a391ba6 0x1041fe851d1b7a 0x147c41884730966 0x108c6a342b98a4e))) (q (q (w 0x374e1a382ca9473 0xcdc10d822704f5 0xc9c16e8df706de 0x342432d80bd02da) (w 0x1bfc03a87bb0b1a 0x253c386841b0846 0x345c1a98041070a 0x5f41b740758966)) (q (w 0xc9c51c866085bb 0x740f3824f05ba 0x1e4418a8075002e 0x1d63d584b30082) (w 0x382c16ec28d1079 0x172c3ae86cc9a13 0x99412e85ef02ee 0x106c21181e70b1a)))) (q (q (q (w 0x38341228d47003a 0x14746de8d090232 0x11cc259804107fa 0xd4c293851f1062) (w 0x1d763128be88d9b 0x1e4436687e10fc6 0x36f415c8de900ea 0x147423984b31062)) (q (w 0x66c293851f07fa 0x1d62398493092a 0x2cda0cdca410595 0x6243be42b98d7e) (w 0x1b36020869e8d7f 0x2fa641884730966 0x2e6a684cdbd0f21 0xbe41524d178316))) (q (q (w 0x82c1524de98326 0x187c1f54df78326 0x3816330865f0846 0x382e12883550de2) (w 0x198430f84231bbd 0x7040f24e1d8cbe 0x1c543708385077e 0x38741988db703be)) (q (w 0x64c3d78b171c16 0x2fa414282a30542 0x18cc41884b30082 0x11cc249849507fa) (w 0x31cc19988cc9c17 0x22640c982451086 0x12cc02082810232 0x124c24a83fd1062))))) (q (q (q (q (w 0x382e70588cd88e6 0xa8c1528bbb03cd 0x65c00b88991777 0x12cc02084951c16) (w 0x36f403a883108e6 0x22640cb88cc9c17 0x197c3958a50919b 0x193430b86010876)) (q (w 0xa8c150819305e2 0x14743458be9050a 0x2eea21dc4730926 0x10ec528c197002e) (w 0x125441884b30082 0x198221dc8cd08e6 0xefc6f54e1f8bb2 0x388e1998b149c43))) (q (q (w 0x389614081931085 0x10ea713c6170c99 0x10ee03a8e0b1b7a 0x1eda705c5cf0b55) (w 0xbdc145443b8876 0xa1415087bb0a46 0x124c24a83fd0966 0x37dc35a428b88e6)) (q (w 0x10452842298452 0x11cc24a88310966 0xa8c0c9828a8d6b 0x233435a8be9050a) (w 0xa2e6de843b00ea 0x10ee31082d30cbd 0x7946db82330cc1 0x1bf41df8afd0606)))) (q (q (q (w 0x32ac6a38723113e 0x10ec29385250a3e 0xe746eb86fa94a3 0xa8421d8a510846) (w 0x65c0c98be9050a 0x125441884b30082 0x124c29385250a3e 0x1ad45f446fb88e6)) (q (w 0x233437d82a3050a 0xa2e1458dbd00ea 0x9540f282330be5 0x1ad671082448be7) (w 0x1bee02081970d3d 0x1b3400b82b903cd 0x10437d82a30506 0xa0c2f981de8573))) (q (q (w 0x142429186010b96 0x1d8463983bd0e6a 0x1a843538e0d048a 0x11cc0cb81930d56) (w 0x1b7c35a46cd87fa 0x124c24a83fd0d3a 0x20c423984b30082 0x78c11481e68d6b)) (q (w 0xa8c14186b5002e 0x10424984950d9a 0x8a641884730966 0x170c70c83bd0bf1) (w 0x644239837b0b56 0xe741c246b584a2 0x1ce439f86e90e26 0x1802366c3fd0a62)))))))) (q (q (q (q (q (q (q (w 0x142435a86fb9962 0x11cc17982fb0d9a 0xe7466346b58326 0xe142d0870c919b) (w 0x18d430088cd14a3 0x1ef25f4c3fd0d9a 0x148c3dd87af10be 0xbc428e847317d2)) (q (w 0x233439186229963 0x1cd43004623873a 0xa8435a8cb09baf 0x8a400182850546) (w 0x12cc0208493092a 0xa2c03a883108e6 0x1ad618e87e48453 0x32c612e825503bd))) (q (q (w 0x1c9a6fbc4010b95 0x201a70cc52b0a46 0xbdc6be4e218a96 0x378e1f28de29afb) (w 0xe741f586e50381 0x31cc39a8dd89c53 0xa04249849507fa 0xff41224e2b88e6)) (q (w 0x1eea716c493092a 0x65c44c4e2f8a96 0x11cc7158e2c9c63 0x46408d8e310d4e) (w 0x2d611a80b49c57 0x20c42598e2b00e9 0x1242114c4730452 0x2d341504c839906)))) (q (q (q (w 0x233463982850c46 0x149424a862388e6 0x320c5a6c4730a3e 0x11cc41884b30082) (w 0x38cc2938c829c67 0x1cda641c4730966 0x1c4c17983570b42 0xe14150858d0e1a)) (q (w 0xc142841b0846 0x12cc02082b9023a 0x149428f883108e6 0x11cc25988311c56) (w 0x38346b242b99906 0xb5c6eb4713848a 0x1c540c986fd0606 0xe1415082a30e2e))) (q (q (w 0x37ca16bc003050a 0x383438981971c62 0x10415c82d7048a 0x320c41884730966) (w 0x124c23984950a4a 0x36f4145822908e6 0x1d41148473144e 0x8a61d0862280eb)) (q (w 0xa2e1be83a118e5 0x78a15cc03d1be9 0xae425b803f0072 0xb5e1fe8dde8573) (w 0x377a311c493092a 0xff435e85f90b02 0x124c24a8bcd1bd2 0x17e2389c2631ba2))))) (q (q (q (q (w 0x10046d8473787fe 0xac6274c839bbe 0x37442828c82989f 0x2b2439b83ea9907) (w 0x1d423987128e6f 0x36c61a38aea8e27 0x1ebc33f868b1045 0x1e9c0c58c929be7)) (q (w 0x1ebc3db833915d6 0x1fc465488209927 0x37d641387ff0f4a 0x155c6fa8df31925) (w 0x337433f87ae9927 0x1ebc19c8aea9be7 0x324c3dd855719ba 0x1c4c03a8dbd0952))) (q (q (w 0xa2c03183ca95d7 0x1cac30082850d56 0x11041bf8ce90caa 0x1edc607859b10fe) (w 0x1c9c1f5855708e6 0x157c43385650ac6 0x1eba607c7af0f22 0x14741fe8c0f1c0e)) (q (w 0x36f42398493092a 0x2bac03a855f0e26 0x1a7c25b47138f76 0x12dc08c869a95d7) (w 0xff429886cd0e72 0x324e08c80d6981f 0x1a841148119096d 0x15742af8d37129e)))) (q (q (q (w 0x12545e683fd181e 0xa0454b8e310926 0x195c656422988e6 0x1d26fac2c1181f) (w 0xfaa114c7130452 0x1d5c35582511ba2 0xa1415281971bd2 0x2cdc5a347138542)) (q (w 0x253c391889f00c6 0x10742138c28968f 0xa0c3898b471c0f 0x37a415282a1032e) (w 0x31cc575471385f6 0x2bae2398285048a 0x2d1e0ee81db0471 0x2d1c528c3cb14a1))) (q (q (w 0x1cb438486f103f6 0x107421484270aca 0x18d45f48601198e 0xa8c150819305ee) (w 0x14ac389852715d6 0x11cc24a8bcd0926 0x6dc12a81e483f7 0x6de4a7889f00c6)) (q (w 0x7941c287111961 0x12dc01c803f0796 0xa0c0db8421083a 0x2942389c2b90326) (w 0x180425b841d0072 0xbdc31a8be9036e 0xae40c987130542 0x124c295852703f6)))))) (q (q (q (q (q (w 0x6de2398495179a 0xa9414182ff163d 0x40cb80170546 0x6de2398495036e) (w 0x7ee1d080630791 0x8a403a8dbd036d 0x464355872c836f 0x18d45f48601096e)) (q (w 0x12545e682a10a4e 0xa0454b8e310926 0x6dc114807508e6 0x12dc1df8e02836f) (w 0x8a61c286ab01a6 0x1b6215cc6551bad 0x335c1c287138e2a 0x12dc01c803f0796))) (q (q (w 0x29460008421083a 0x18c66b803f096d 0x1c8c4a786d90742 0x1e42528c00114a2) (w 0x1eec3d587ad117e 0x180245fc1b71b7a 0x177c6594aeb8cae 0x1d125a3c92b163f)) (q (w 0x4643af4be99c0e 0xfac6ff86aa8ebf 0xcbc3af856514a2 0x2d1c4434cb397d2) (w 0x21ac3fd4b478f7a 0x2d1e2ab8b471046 0x2bae1448aeb0ebd 0x78c1d182bb096d)))) (q (q (q (w 0x1aac00e837f002e 0x11cc39a8aeb0c02 0x5c0f14dd78aca 0x380e66786ab003a) (w 0x7400b825d03cd 0x2bac31086ab19e6 0x380c0da87351bae 0x1c8c37683eb0e36)) (q (w 0x2d1c2b2847314a2 0x14745e687ab1966 0x11cc249849507fa 0x293c1b94aeb8f76) (w 0x173c0d84a4f8316 0x32ce0db87aa968f 0xfca703c2630bf1 0x22fa715c5470a6e))) (q (q (w 0x38ce0db8aeb95d6 0x21ac3d54e3580ea 0x1d43198e329c6f 0x8b42ed4e3383ae) (w 0x334c3198ce8845b 0x2944655876d1c06 0x12542c085250e46 0x22fc0db84730926)) (q (w 0x15642af855d0c66 0x38ce0eb80751c66 0x17e271ccbc311bd 0x38ee2f785db04aa) (w 0x375a16ec2dd0f59 0x93c1b74dd78e3a 0x16c1e5887e9c7b 0x3e40be8149029a))))) (q (q (q (q (w 0x108420e84b7021a 0x14ac03a8bcd0e8a 0x75c239849313ee 0x1184493487f8f5e) (w 0x6142cd859909fa 0x21fc3d087a70d0a 0x28430584a9091a 0x38cc0eb80750aae)) (q (w 0x124c28e89f70f5e 0x21fe239849506f6 0x1eec43f81d71965 0xb743c8487f9c66) (w 0x29446eb42dd8f56 0x11cc1298e190e46 0x1d42b28563036e 0x32ce295861903ae))) (q (q (w 0x11cc42b849505ba 0x21fc3d781b70142 0x21fc2af8aeb03ae 0x2860eb81b700ea) (w 0x2fa216ec2bd03c1 0x14ac4fb8075179a 0x75c05084730926 0x2846ff849490ff)) (q (w 0x331c3004aeb88e6 0x1b943888229198f 0x186412987270db6 0x2944575887f0aca) (w 0x1d45e68495036e 0x75c23984930a56 0x94e19686ee8453 0x2f3424a8cb317d1)))) (q (q (q (w 0x11cc249852b13ee 0x75c03a80a10452 0x1db46698ce88143 0x294470142298e46) (w 0x14946558229092a 0x157c2ac88570b02 0x28445f8e350aba 0x75c0db807508e6)) (q (w 0x28601c81e480eb 0x6de119822f156d 0xa3433e886f1781 0xdcc1358a528453) (w 0x21be1a3868506ee 0xd0a43fc281152d 0x22fe1b9837904e2 0xf2a528c0750f51))) (q (q (w 0x9640bb405d80ba 0xdda12cc6cb03be 0xc2c1bbc3431126 0x2bae33f88bf0636) (w 0xc1c4494bc182fa 0xd044494b9b9736 0x24825f4c37906e6 0x2fa41858ab31126)) (q (w 0xbbc09982c89243 0x4ce0e182050526 0x16a25f4c0a30069 0x375e1bd8cb3834a) (w 0x1bba6ffc5fd053d 0x21d2701c2f305f2 0xc8c5ee4e338736 0x38fe0bd877c9c6b))))))) (q (q (q (q (q (q (w 0x38bc720c94510d1 0x19f455a834d0c66 0x5ec359877c9c87 0x2f743d44e458c4a) (w 0x39266f887a49c8f 0x17ba725cdf10f31 0x193c12b85c30bb6 0x21ac7258323113a)) (q (w 0x149c28e8e490c4a 0x1c8c3b685830b02 0x215c29285050aba 0xc8c07c8e469c93) (w 0x149c03a8e490f76 0x6944d84e4790ae 0x1eb2724c3231363 0x1d1421087911342))) (q (q (w 0x1eec42b852b0a0a 0x320c3a9822c9c97 0x15a41fc87470bde 0x26842e184211bbe) (w 0x14741918e150c9e 0x18cc72388570a0a 0x391c72587ad0c4a 0x1d141fe8494845b)) (q (w 0x215c28284730ea7 0x32543e54e159c8e 0x16c66a87b09c97 0x392c5288a230292) (w 0x182c254848d01f2 0x27ec08688c500ea 0x8b47238e150842 0x288e17a835e845b)))) (q (q (q (w 0x2a9266ace470f6d 0xa34684831f1c72 0x27ec0868c46954b 0x14ac28287450842) (w 0x2a961468aa510ae 0x2a9270ac10d13f5 0x1eea552c22d1c8e 0x8b466a8aa50452)) (q (w 0x8a642b851d0aae 0x1414293852b0e89 0x8b64d0842110ae 0xdda114c2290f55) (w 0x1a1445f83090632 0x22fe33e8e4086ef 0x268642b85270f6d 0x324a454c1271151))) (q (q (w 0x74350875f05b6 0x21fc14082a3092a 0x1e4216dc6c508e6 0x45c70946c59be2) (w 0x1b1636287b6954b 0x22243dd83490f5d 0x17bc4a2889a9927 0x189433c85d50bbe)) (q (w 0xd7c1038dac9137 0x226c193834b06c2 0x160c2c08c930f76 0x149439382db0f5a) (w 0x1b14282855d1956 0x215c28e82291342 0x1d4a362c7b70aae 0xb6c39e47538a0a))))) (q (q (q (q (w 0x14143a98de30e86 0x6143d742db88e6 0x21be43787ae8e7b 0x1eb468486c50e7a) (w 0x1a6c10889cc9137 0xa942fe801d0c76 0x4540888a8b0542 0xbec4fd879100ea)) (q (w 0x14143a284211136 0x14ac362857f0452 0x82c181489b90ae 0x1b440bc82830186) (w 0x50415182a50dfa 0x5c00e801b0e86 0x125420e84291bc6 0x215c2398de10ea6))) (q (q (w 0x6e362857f0452 0x1b7435281bf0471 0xa0c1ad835705f2 0xa9421484270e72) (w 0x377c29881410546 0xff400b801d0002 0x1e4424a801b1bc2 0x141403a84731136)) (q (w 0x1b142bf822910ae 0x6fe6d887ae8037 0x10a63e083770fc9 0x10a44378ca90f85) (w 0x6c03a857f118a 0x2a1431d401b8d8a 0xa941bd85fd0322 0xbec23984950542)))) (q (q (q (w 0x6e00d82290853 0x22fa3a9cdb50ea5 0x6c3f8886f963e 0x215c362851d0aae) (w 0x268613f8c469137 0x226c00d8e430f75 0x1fc200dc6c50aae 0x1f0a44dc7e515d6)) (q (w 0x2a163e787c11b62 0x226424a801d0489 0xbfc4e64b1f8776 0xdfc63388990d36) (w 0x46458f87b10ea6 0x1d43a28421096e 0x11cc43f857f0a0a 0x8a400d822d0a56))) (q (q (w 0x215c16d86c510ae 0x8a400d86c50afe 0x434418401b8f7a 0x21ac72487e48453) (w 0x149c28e8d090f76 0x1f543ae87e0845b 0x215c293851d045a 0xb6e7248796845b)) (q (w 0x11cc5dc8e110929 0x1e5416d87a48d8b 0x106c65542db9a12 0x5cc362c6c50b1a) (w 0x8b441884b305b6 0x6c23988570a4e 0xb6e1388b9e845b 0x9c409947538386)))))) (q (q (q (q (q (w 0x4ce1a3837104d6 0x21ae312867f063a 0x27363cb87990f4a 0x2ee43908c6f0b19) (w 0x31cc0b68141002e 0x44423984b3022a 0x1ebc19c8752963f 0x43424a8b1f1136)) (q (w 0x11cc25489cd1062 0x1494293851f1a12 0x1e6a3a9c01b10ae 0x23241bd83bd07b2) (w 0x12a427d858d0882 0xe6c2bf848d0c16 0xf7a44dc4730966 0x2d343cd837b012a))) (q (q (w 0x226c0ba877b1192 0x12a427d8d0910ae 0xe6c2bf848d0c16 0x20c423984b30082) (w 0x6c116875313ee 0x5cc3628492845b 0x1d4c41884b3045a 0x1e42116c01b08e6)) (q (w 0x6c11684fb996a 0x281421e857a845b 0xd2c0e146c5956a 0x1f3c0be83488387) (w 0xb6a1a4c7c10f86 0x1fc41a381c302fa 0xd24418810d1782 0x115c3c242db80ea)))) (q (q (q (w 0x1d4e0b6817b0b1a 0x226e110821b03d5 0x3ac00781c90c9e 0x2736192814901ee) (w 0x3c27b80eb0299 0x2734045807f012e 0x20c408681c30ea6 0x15fc30584a9091a)) (q (w 0xb6c3ff87e50c4a 0x215c28e85270692 0x7471642db80ea 0x273644c84950693) (w 0x2d344054b1f8776 0x12cc6e087e1163e 0x46408d8bc102fa 0x12a42468831021a))) (q (q (w 0x149c2bf860b08e6 0x8b416d8a5110ae 0x149c5a642db8036 0xb6e16d87ae8fc3) (w 0x15fc3058e451b81 0x1eec3d484a90f56 0x43442b8527091a 0x8b416d801b1062)) (q (w 0x149c3dd4b1f80ea 0x26225cfc857169b 0x11041ee4c7382ea 0xdec259839b0b1a) (w 0x472649c473092a 0x319c1ad85f70846 0x47624a80410b0e 0x1e1a649c0971925))))) (q (q (q (q (w 0x47464984f71a0e 0x15fc30584a9091a 0x20c402087e1021a 0x215c58f84730966) (w 0x31cc528822d026e 0x273208ec01b05b6 0x1043f0811d0232 0x2c7c23984b31062)) (q (w 0x194208ec01b10ae 0x10241ee422d843a 0x1eb418f81c285b7 0x6c418810d1a12) (w 0x1f8600d84fb0f56 0x52403f808b19bd 0x231452880f9021a 0x6c08e87ab1062))) (q (q (w 0x4743db47e18fc2 0x741458e2c823b 0xa841528495050a 0x10417d8de708e6) (w 0x12541a482a2939b 0xe6c43a8d08963f 0x6c3d684730966 0x311a649c01b09f6)) (q (w 0xddc3d74ca9852a 0x47403a87a902fe 0x71c4a24c939926 0x33562a588870b6e) (w 0x1eea66fc46507e5 0x27343d4839b19aa 0x47423984b300ea 0x1f8400d8c931062)))) (q (q (q (w 0x4761a482a48037 0x311a00dc01b0f79 0x95c1b04349851a 0x8bc0de47e1865a) (w 0x33561bf83c89927 0x233629188cd0c01 0x1eb206fc0df001d 0xcd40de4d07908a)) (q (w 0x7d26d6c2c10586 0x36d60d283071126 0x30ea6e0c2330379 0xdfc24a4c3b89e2) (w 0x34e61bf8d389bc3 0x375e2398dd70929 0x176432e4a5194a2 0x11cc30c88cc9bcf))) (q (q (w 0x294652887aa919b 0x37c643a8a590ef1 0xd7271cce33096d 0x36dc720c65d0bce) (w 0x186417d863b143a 0x1cd44d086009c87 0x18642398e39021a 0x158c1fe87230036)) (q (w 0xd724d0c01b0aca 0x26846ef4e3995f6 0x15942b1855f07fa 0x268642b88c90036) (w 0x233614582851199 0x17c24d0c9a10f59 0x26843d44e458bb2 0xa1437d49a180ea)))))))))) (q (q (q (q (w 0x187c633869f05f2 0x11cc70e86cd0662 0xdfc58b804107fa 0xa9410885f88d9b) (w 0x50414e835706b2 0xefc70e86cd0222 0xff400d837f077a 0x20c423984b30082)) (q (w 0xe8a14eca511342 0x38cc25943bd9bc6 0x28021dfc9a108e6 0x236443a46cd8dce) (w 0xa140cc82a28df7 0x1a7c36d82f911b3 0x1d414e8cab18ce 0xdfc418804114a2))) (q (q (w 0x11cc259801b1a62 0x1fc007429d9342 0x19841ab8c668d3f 0x351c20d84230b1a) (w 0xefe1df87ac9403 0x10428f83fd1401 0x273414e84949403 0x11cc2598dbd14a2)) (q (w 0xa764d083bf1062 0x334424a85231199 0x2e2a466c4730c32 0x251c3458aa31566) (w 0x1f0c0c588cd0f9e 0x3424528801b053a 0x11cc259810d0f82 0x268403a83bf1062)))) (q (q (q (w 0x1d041de429d8a3a 0x319c17c8db70e3e 0x273424a83fd1c3a 0x1046de8a510036) (w 0x268441884730966 0xef61df829d0afe 0x30ec0a68a6b1201 0x13c41de87c30316)) (q (w 0x1f04684829d0f8a 0x1d41df8831021a 0xa7623984931342 0xa841dec20f0331) (w 0xa1436d88cd8546 0x34c41bf828b1956 0x38f2145c51f08e6 0x108c33085f7064e))) (q (w 0x5f418e8d470836 0x1f3c1458a010f86 0x149c292851f1192 0x1046848dbd0036) (w 0x1f2c4d088310966 0xefc5288473053a 0xa2e239849300ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3173083187703512612868),(13,567520080482197589),(16,66498889919009148279898245),(39,13825794191),(46,3837283095438648549383),(58,544992735355641897),(67,92918531629193),(78,136902553690209),(80,3837138962656239214599),(87,66498963782546636447826053),(90,1216014784571498502),(111,85222285688964),(114,100067639189659),(120,12617949331),(142,210474592314458674608302342150),(143,84023517582450822507331602),(153,5192928283520622974146660447625368),(171,1126021967399051411),(175,7674638250120938897544),(205,869295345343234198),(219,69827377356839),(223,1148557008100057152),(225,1148518521837527190),(239,217707194990636),(253,3837314620635906121735),(254,220455974060076),(274,16913375373),(276,83019436843093),(278,9445872506202152607909),(280,11732629165626513375286),(290,2804229396311381688324),(292,7047444454062500708488),(297,14905261980171605827628),(300,119686017586325442493947928),(304,436884902143926289),(318,864796143695265936),(325,544992735355641910),(339,16711852185),(348,14905541229739265114162),(363,4575224926977527496773),(365,8744680039376146169992),(366,31434395847458016482066455),(368,8117549265121833009292),(373,968391031027835033),(374,14094393499),(384,2361457992901419450412),(386,4575067281746565644332),(387,106115422920873),(390,12685058222),(399,12282405037),(400,1153060604975915181),(412,106115690905654),(413,4648867771589467684908),(414,1148540514956067020),(417,140200686117036),(420,100617462030486),(421,140200551833772),(424,9371810781190369230996),(434,9445602263833748177041),(438,9335065928324669931654),(443,1148541612990996640),(468,17114456265),(473,8302007728900203028615),(478,1315084628981489668),(488,1062960026334036105),(501,224306412503116),(530,69824827482185),(532,562997787881906229),(533,968384434159108228),(534,161084493905996),(541,69825297096763),(557,123709689569481),(566,123159329702032),(567,99517144965267),(574,14351972260597132320786),(590,119311307145365),(637,684598826245988407),(678,139103053717710),(693,4649007398023202455628),(695,1148541615004565708),(720,3186787),(761,3984965138266129244168),(776,139104932864215),(778,136904298733721),(785,4575224925327924543566),(791,120410953179314),(795,563009883046584356),(817,1157565308007497906),(824,1153061709319880926),(832,17114800353),(844,572010484829167686),(845,213856219611140),(846,216055242866692),(847,761192459464155268),(848,218254266122244),(849,68725651243061),(850,213858904293420),(851,222652312633348),(852,572010485164728400),(853,224851335888900),(854,138550613188744),(856,3318025),(857,9335178458384990478353),(858,1139514621787897910),(859,3318031),(861,3252503),(862,4575283472122610548780),(863,123705863905296),(864,3350807),(865,3318043),(866,77380661434347724711051454),(870,2361467000100808409132),(871,3318049),(872,3350817),(874,3219749),(875,3252517),(877,3350821),(878,3186983),(880,3252519),(882,3350823),(883,216057927548972),(884,213861052039244),(885,68726725247061),(886,216060075294796),(887,222105241501740),(888,224854020571180),(891,220458121805900),(893,905324141758038148),(894,3350845),(895,3187007),(897,42540427871885339189886272561197875344),(898,4648863265240792809516),(900,3350847),(901,104465886970006),(903,3219781),(904,3252549),(905,2662693),(906,3318085),(908,3187015),(910,3252551),(911,3318087),(913,222657145061452),(914,14647120165776485146642),(915,217709342736460),(916,14757823148216879308818),(917,3252323),(918,3342435),(919,29017540449518823783596048),(920,3318097),(921,3219555),(922,3309667),(923,123314270960358154520010800),(925,12953329760),(926,15100813376),(928,3318109),(930,4649011904371877331020),(932,3318111),(933,40136738152465),(935,3187055),(936,3219821),(937,7084274887963624325184),(938,2213848004917117108228),(939,2213848004917117394950),(941,140202833862860),(942,140204712886465),(943,47832917008403),(945,99517144924307),(948,9408965508355497320620),(949,77380661434346623454363830),(952,14647138180724011745284),(953,35738288914449),(954,824258248953766021),(955,544994933439070225),(956,15973408937),(1008,35737819275296),(1037,16711868569),(1044,689131017068421254),(1045,104465887043734),(1046,103366241099909),(1047,69827377741886),(1048,51682885672982),(1049,779213455983067284),(1050,563009333223923780),(1051,69825297276990),(1052,110511187443849),(1053,4026982453),(1054,106115020243097),(1055,9408812373322977894598),(1056,923346238124015764),(1057,2576009637332894140240437096529924),(1058,47832447057945),(1059,7859263343236157448361),(1060,1153061708313116883),(1061,67624126308374),(1062,51682885394454),(1063,117107988676740),(1064,120960776315013),(1065,34088551882774),(1066,1153061709319864540),(1067,6174728277),(1068,1062966073983828165),(1069,1013428127551529110),(1070,1148557009912430812),(1071,1148557007965921468),(1072,8302025742199402438809),(1073,11073454133),(1074,192970331111500),(1075,106113677860960),(1076,1153061709319733436),(1077,77078356016810342332309656),(1078,77077323035185857238147232),(1079,1148557008301703388),(1080,977365238222061640),(1081,140204713124056),(1082,13289054377),(1083,7083937073459135692840),(1084,972895731106521238),(1085,572017632124526614),(1086,9445872513898734166197),(1087,391858251249393671),(1088,1153061709319864508),(1089,1013428127148482695),(1090,572024229194113079),(1091,1148557008301686972),(1092,10805780544),(1093,565285),(1094,837769048171552933),(1095,10268876852),(1096,3172948079714691497988),(1097,106115355779241),(1098,30239925592079),(1099,972894631259349140),(1100,3691421732),(1101,1067448230785368200),(1102,626473224678572532830096982048),(1103,3320765255823988736044),(1104,98416291004548),(1105,103366240813188),(1106,104465886789683),(1107,990910129817165977),(1108,855784545856987271),(1109,1153060609606779061),(1110,9445872497403912134830),(1111,105007722922016),(1112,84122639433780),(1113,1139529467276443796),(1114,14832804046),(1115,972890232944377992),(1116,105015844151461),(1117,972894631259349139),(1118,100617327526020),(1119,1148557008301686958),(1120,17114833145),(1121,88520954478656),(1122,10805780576),(1123,1153060607593250925),(1124,5839167556),(1125,8302007694811517321352),(1126,1315080231606091780),(1127,116010759012502),(1128,9335052421375286984858),(1129,16980353230),(1130,5704810547),(1131,468412297619251205),(1132,10773137254018569101316),(1133,118207768879236),(1134,972883634532065416),(1135,100615582834820),(1136,1153060605781213337),(1137,119861063303365),(1138,1013430876733325513),(1139,972894631594893460),(1140,117108257235078),(1141,571992890495279136),(1142,7674638252319962153096),(1143,1343597),(1144,69827377725500),(1145,14027432132),(1146,1712333),(1147,123159329751240),(1148,571992890495336480),(1149,1139529467276443853),(1150,8117549295912521187534),(1151,571992890495352870),(1152,84122639843460),(1153,10268876934),(1154,572025878327337013),(1155,972865490711019653),(1156,68725651284021),(1157,14295834788),(1158,117112150016204),(1159,16711852233),(1160,5570527285),(1161,1144052860663316655),(1162,9371909852130196578344),(1163,4685909891719199383577),(1164,572008834085085222),(1165,16711753881),(1166,900803498021822473),(1167,3320765255821304053764),(1168,9445872482560169549984),(1169,13758931108),(1170,3320792278522472734724),(1171,16913105092),(1172,1135037411916849288),(1173,139100905971886),(1174,76471236595698683505442950),(1175,138552760959109),(1176,32989040255012),(1177,1135019268364402856),(1178,572010484829143110),(1179,892997),(1180,99517816225964),(1181,16980222116),(1182,139102315307155),(1183,8117414157133011886213),(1184,34088551882790),(1185,106115020243117),(1186,16980091054),(1188,12147925126),(1189,137453047865527),(1190,71938096854075045009145943),(1191,3320765255824928448516),(1192,138001528119390),(1193,855784546058444950),(1194,51682885673030),(1195,69827377856604),(1196,571992890495377446),(1197,139102919475378),(1198,900811739527299112),(1199,137453249159315),(1200,139104127500494),(1201,436900847075991577),(1202,129754453082280),(1203,53332488560672),(1204,140754200223957),(1205,4612122903329531928601),(1206,140204578291884),(1207,562985691106377760),(1208,4612122903328927907865),(1209,328798509677723656),(1210,16980582464),(1211,436889300727308296),(1212,436889300727308313),(1213,100061396803607),(1214,4685909891719534927897),(1215,30240126844950),(1216,68727664549933),(1217,53332622778400),(1218,328789163828887577),(1219,4686036011750017957937),(1220,53332622442513),(1221,68723839262773),(1222,563003285440045109),(1223,50583239565348),(1224,13154230309),(1225,13221199957),(1226,68725651431484),(1227,90168342839381),(1228,4685909879623900274713),(1229,99517749108884),(1230,184665178586136593),(1231,391851654649405465),(1233,554659404659050867546205044872),(1234,954878033391034500),(1235,16711950489),(1236,201764276387884),(1237,10133700633),(1238,563017029805252677),(1239,4462657519994195737160312458649670),(1240,103366375415977),(1241,945856538605838486),(1242,990910679572709445),(1243,16980582526),(1244,102266125492391),(1245,7969961830873688367239),(1246,1067469673342738564),(1247,1135023667753164969),(1248,8254881845),(1249,436899746289295385),(1250,563000536661000252),(1251,13758734500),(1252,9298226478424708685957),(1253,139102650851475),(1255,130299510718512),(1256,851279296895164548),(1257,572010484829126688),(1258,46733808017444),(1259,40134926139417),(1260,103366375415941),(1261,117112149426308),(1262,436889300391763993),(1263,1623493642813708484612),(1264,16980582593),(1265,105559626096665),(1266,109960827248721),(1267,1139548159443697837),(1268,756683907134595081),(1269,554659404659050863697914347656),(1270,16979959972),(1271,13221142610),(1272,69825297104947),(1273,17114800366),(1274,14351814601070975533060),(1275,68725987008597),(1276,972895731307806868),(1277,47834460635158),(1278,247715573369208839),(1279,141304224751680),(1281,138554371571901),(1282,1153061709319880894),(1283,16711360598),(1284,117651435364375),(1285,53332622934089),(1286,16711360596),(1287,136903762026582),(1288,139644487065687),(1289,99516876472454),(1290,999917878962200726),(1291,391851654179504150),(1292,14295531653),(1293,117108995408006),(1294,68727664451629),(1295,16711868629),(1296,108312969494662),(1297,562985691710447648),(1298,79171347292193),(1299,68725986992210),(1300,292766963879641105),(1301,99517748904069),(1302,130300517253180),(1303,981902380739747991),(1304,8265118742703144231064),(1305,1135023668021756036),(1306,3837251556495415623705),(1307,136904298913985),(1308,4095582550116258078726),(1309,468414498118770705),(1310,140754200305877),(1311,139650863194285),(1312,106115691372716),(1313,140203773083820),(1314,8302007728900404797638),(1315,3837283098737250934825),(1316,1013430327178879177),(1317,972895730301067411),(1318,118209782145156),(1319,633902377437019264621860823188),(1320,544992735355641908),(1321,12953559214),(1322,15838257189),(1323,109413689344135),(1324,139654017376430),(1325,1153027619761291424),(1326,77379554481080115515695264),(1327,77380587521266241387438240),(1328,69827377872990),(1329,9445746396066469306528),(1330,15973269575),(1331,11140980807),(1332,100617260679191),(1333,972865490711134341),(1334,103366241058969),(1335,468414497984487432),(1336,3136320334185749331972),(1337,9445602264932722991264),(1338,1359943),(1339,104465887019183),(1340,1153060609606820028),(1341,468427692459982856),(1342,1148524020133937318),(1343,1013431976379195542),(1344,103366240837765),(1345,1622127),(1346,77077212111474248343011368),(1347,1122439),(1348,9445872482560035258516),(1349,46733808074805),(1350,7268485583388174262297),(1351,1148541612991111328),(1352,77380587521266241387331744),(1353,9408852906269715513494),(1354,3837283095438514528273),(1355,391858251249369095),(1356,1143993478645424169),(1357,131403921899695),(1358,972891882211311751),(1359,9408852906269715611798),(1360,100617260679231),(1362,47834460512281),(1363,8117414159882596286597),(1364,76472675504764283819761758),(1365,864788446912512165),(1366,6494006103054195196039),(1367,900799095143538729),(1368,9335065929974743187604),(1369,139101174472878),(1370,1153061709319749822),(1371,69827377872958),(1372,140754200305865),(1373,37782953658532082641051652),(1374,963869838073323654),(1375,752158315597078564),(1376,106115355779217),(1377,1787959290313760772),(1378,869298093987987519),(1379,69825498669118),(1380,224306882363473),(1381,257510570782376071020819980296),(1382,35738154770464),(1383,34088551653395),(1384,10805764121),(1385,53332421550148),(1386,1139534415213011140),(1387,1076465875937460389),(1388,617050326775963684),(1389,4575080794195117850668),(1390,1139529467276443829),(1391,1148557009912176828),(1392,9408812373322977894601),(1393,626464157735029013051152777296),(1394,69822679752751),(1395,247725470047715335),(1396,7674750854956036792453),(1397,1148557006153785504),(1398,130299510718544),(1399,53332018831392),(1400,328785314934104086),(1401,12953329680),(1402,4648867771589669011500),(1403,990910129817329812),(1404,68725651243067),(1405,69827176046639),(1406,69825296998447),(1407,1148557009039663292),(1408,167679415926828),(1409,122060220833993),(1410,103366375415956),(1411,1139542110049312935),(1412,30239858483222),(1413,247725470584791078),(1414,22542136057861),(1415,1139516820879220884),(1416,14430052518),(1417,77380587498746592842129556),(1418,69825297104955),(1419,69825297129531),(1420,15973671113),(1421,990910129817288852),(1422,103908211408928),(1423,25692699257127271913373702),(1424,572024229395554336),(1425,572025876515348512),(1426,3837359659931050491912),(1427,247720521641435143),(1428,118211795820694),(1429,2029367050631890780169),(1430,990910129817288885),(1431,105011884277854),(1432,69826370846779),(1433,16980353108),(1434,68725651497020),(1435,1819489987478298665),(1436,15973408943),(1437,8191327264458147291268),(1438,68725584339012),(1439,1139540462862188716),(1440,117110941868213),(1441,131400163344478),(1442,972895730972303496),(1443,9335119953376042066052),(1444,1824027674583752780),(1445,1783495277937418316),(1446,138544975421525),(1447,1148557009912430780),(1448,563003286044188704),(1449,1765458338164301830),(1450,999917328869679127),(1451,9297978721614351212598),(1452,981902929958609095),(1453,999917878962102422),(1454,108863866339462),(1455,972891882211819653),(1456,7969952822025031950483),(1457,65289669010057028514799751),(1458,8191327264457543311495),(1459,999917878961684612),(1460,8117490733720645304465),(1461,14631403599),(1462,139654017458350),(1463,792726454291169289),(1464,1148538315999994054),(1465,563017030878896181),(1466,123709890928846),(1467,119859250946199),(1468,140754200223897),(1469,140754200207561),(1470,436900845800595473),(1471,77379554490087314904653984),(1472,905307647540011140),(1473,972895730502394003),(1474,9335065917328211574932),(1475,139104932864153),(1476,9335065929974743072916),(1478,8191327264458147291289),(1479,1153060609606516909),(1480,1148557009173881022),(1481,7969961822626344386713),(1482,486445940870610961),(1483,11006746693),(1484,972865490711117959),(1485,9335065917328211648672),(1486,314465183056053325130361192492),(1487,138544975372373),(1488,140754468642997),(1489,76472675617387814373859476),(1490,16712056929),(1491,720660063086321797),(1492,972895731307823254),(1493,1013430876733251732),(1494,1121517267790143636),(1495,13289054343),(1496,140204712829121),(1497,855784546460934276),(1498,423386199232012313),(1499,69825297277007),(1500,1842020078028251140),(1501,31434063797053641828925446),(1502,120960709206217),(1503,16711868617),(1504,1148557006153785497),(1505,12148162693),(1506,1013430876867567764),(1507,468414497984552977),(1508,9445872506202488479932),(1509,563003285842878496),(1510,6376087637),(1511,77378373745324965554774164),(1512,990910679573217413),(1513,972870438983245957),(1514,887312492832915590),(1515,53330676228118),(1516,16711016545),(1517,990910679573143685),(1518,103366241099924),(1519,8302025743298712903840),(1520,107764220493956),(1521,139104060448961),(1522,7933005268139210096788),(1523,1153060609606779073),(1524,7231862348606625349765),(1525,972895730502500488),(1526,1139548160517644476),(1527,140204712665261),(1528,2140029502325107499012),(1529,1139548159443837116),(1530,77379554490087314904318097),(1531,972895731106570390),(1532,1153060607593390268),(1533,1148557009912316094),(1534,972894631594926228),(1535,1148536666665402575),(1536,4686035998007800373303),(1537,549493036112338997),(1538,8302007727800557535380),(1539,999917878962176135),(1540,139102651064473),(1541,66498963782546636447826065),(1542,13490266247),(1543,15053115173531975934002),(1544,68010268698602297154412704),(1545,117111478493331),(1546,990910679572709523),(1547,1139534415481462938),(1548,9335178524913699397813),(1549,571992890830938160),(1550,1153060608667254995),(1551,65289669010057028514816133),(1552,571992890495352854),(1553,571992890495377430),(1554,495453138514878481),(1555,999919528296767623),(1556,495453138984640553),(1557,118210990121107),(1558,77682819084255739646484649),(1559,534855084371945943980223701127),(1560,990898033041555609),(1561,824256599484973119),(1562,999919528296767638),(1563,100616656683144),(1564,7969898751338826875015),(1566,130299107868720),(1567,76473782453557429170470960),(1568,1148524020133838998),(1569,7969930299079092674713),(1570,9335065929974743187652),(1571,100617260703894),(1572,65289927183388373549236359),(1573,905316443633033348),(1574,7969898756287098986646),(1575,98967322140813),(1576,423386197419933718),(1577,139654017433777),(1578,103366643851433),(1579,1837528577726980174),(1580,38386715538020300621275180),(1581,83569393803297),(1582,563003285440069692),(1583,110016271317448633482649637),(1584,9445881522748464226476),(1585,423386197889835033),(1586,9445872513898734149806),(1587,2545920927288229289990),(1588,8302034750497363517593),(1589,1764713253186827332293595865694212),(1590,563000534513369133),(1591,1468218013576126470),(1592,121504558719036),(1593,53332622712849),(1594,22542136057873),(1595,16980025517),(1596,118211795820692),(1597,4021858626415561875526),(1598,572025879535558743),(1599,17114800321),(1600,999917328870719511),(1601,4575260957424149569584),(1602,959382182840967316),(1603,1076477972109123718),(1604,963880284776087686),(1605,6235720156976914792583),(1606,6752269527285920596103),(1607,990909030104375444),(1608,104466155495590),(1609,1324092927747874822),(1610,5030592243528567645568295047970964),(1611,1153060609606721724),(1612,9445746396616225054880),(1613,12839492372788973043793),(1614,4685909891720273322016),(1615,747667363440812054),(1616,7969754636150751002757),(1617,968389382095708310),(1618,1139534415213011092),(1619,1013428677710069908),(1620,100616656568467),(1621,1837521980522930254),(1622,224308560019506),(1623,314474552489432276285918879799),(1624,217707195015209),(1625,13154820265),(1626,423386199433338905),(1627,140754468692149),(1628,1153060606586691772),(1629,40134926082070),(1630,391853303446970393),(1631,77379554481080115246923921),(1632,47833453633555),(1633,33539064520742),(1634,47832447000584),(1635,4501410923036805791794),(1636,423386199231766547),(1637,824251651548455047),(1638,999919528229519510),(1639,47832447107091),(1640,563017029469773901),(1641,1648386740299874343),(1642,3837305613436785328133),(1643,88255421988844984502124548),(1644,7969961813278951940243),(1645,8301994206003068993669),(1646,139652338819167),(1647,1013429776953229457),(1648,9408852905719624155286),(1649,53332421533776),(1650,57179973738535),(1651,9335065929974877429893),(1652,37480759160173565156376652),(1653,999917878961578119),(1654,69826371084375),(1655,572017629976780822),(1656,2878016373705731522564),(1657,38386900045993434027507756),(1658,4027015221),(1659,123709689569425),(1660,53332622811168),(1661,824255500174696583),(1662,83019436843090),(1663,1697280620208058318852),(1664,191870819483724),(1665,37480131907821365780660300),(1666,1144037465621504206),(1667,100061396860953),(1669,495453140125556784),(1670,436899197473169440),(1671,14905261978522136944672),(1672,3837359664329499680836),(1673,140204712665279),(1674,999917878961954963),(1675,9335065917328211706009),(1676,905316443633033350),(1677,96768366002309),(1678,1153060608667254963),(1679,77379554481079565961142425),(1680,67103352950413652806238343),(1681,968389931113570457),(1682,8191327264458348617881),(1683,3542193746401240399948),(1684,477901076598062975933941399685),(1685,129755526832261),(1686,314474552341826793549437788213),(1687,572024230133956687),(1689,14429765767),(1690,14429790343),(1691,1783478785128718412),(1692,27203967239142594794635270),(1693,8117526769666905809044),(1694,990909029500002437),(1695,15972491303),(1696,391847256133115929),(1697,15973531687),(1698,963883583378350217),(1699,3320765255824928464902),(1700,968374537145335961),(1701,972865490711109768),(1702,37782953658532082909397038),(1703,954875284611965077),(1704,391843405828792327),(1705,549493036447842323),(1706,218261246066738),(1707,720660063086248069),(1708,423386199232012307),(1709,7969961814378463568008),(1710,572008833883758630),(1711,1328595429071634469),(1712,1842007985816510510),(1713,436884902143983641),(1714,3837161484502867968005),(1715,68726725238869),(1716,3837251556495415607321),(1717,69827377856572),(1718,162179173105668),(1719,572010485164728393),(1720,972894630453649558),(1721,486445939528638512),(1722,14160724053),(1723,14647043587536429703177),(1724,17531453733450004876681220),(1725,810742502202318997),(1726,68723436593188),(1727,1787976336301154310),(1728,314465485176787228646323568644),(1729,25993897608793307228454916),(1730,3837359658831538552840),(1731,1787959290783539204),(1732,8389091381),(1733,572014332650053680),(1734,3837283095438514528281),(1735,68010268698602296885641361),(1736,3837206520499544596488),(1737,143617668984422448746939432964),(1738,35738289143849),(1739,68726725271643),(1740,1837537373954228256),(1741,68726724976693),(1742,1153061708313116735),(1743,1783495278876639276),(1744,68723839320109),(1745,1837521980590080032),(1746,495453138984509485),(1747,60480119504941),(1748,13221158997),(1749,436895898468458528),(1750,88860733462395436547620870),(1751,2140029502325107515398),(1752,1148557008100139191),(1753,563017031013433421),(1754,106115020169352),(1755,1819524072808636460),(1756,468414496575381521),(1757,8117540287059636330629),(1759,91813382119446),(1760,1324119316026941446),(1761,468418345939894319),(1762,14647106637931078631428),(1763,7969952790685863182469),(1764,19647332235249081842548777),(1765,468418345805676589),(1766,999917328065257622),(1767,47831507476487),(1768,57180980633648),(1769,1148524020133937302),(1770,122106193749516061940129836),(1771,99517144424533),(1772,441403896880578610),(1773,572025878461669447),(1774,572025877991931983),(1775,4575224926977527496780),(1776,46734747705349),(1777,1567320846489067599),(1778,98530922678336388128636934),(1779,69827176153135),(1780,35737685041193),(1781,88859884907659498210000902),(1782,15101305038),(1783,3837138962656105013265),(1784,139650259075241),(1785,9482765982246688776256),(1786,123315119501573946314473494),(1787,1639378441399410732),(1788,1148557007965880416),(1789,1622055),(1790,468410098126192648),(1791,67623992074276),(1792,3505205672211856277508),(1793,1819489987679658030),(1794,15053115172981817532478),(1795,486445939729899561),(1796,572024230267854903),(1797,139101375668388),(1798,2804224892711754342406),(1799,235235811505266387168243425302),(1800,37935298846725),(1801,47834460266518),(1802,83018967064646),(1803,2400355),(1804,1783494178157273166),(1805,2140065532221906542598),(1807,69825297104943),(1808,1139532215182164040),(1809,69825297080375),(1810,2576009637333004807194080471728132),(1811,1153060607593250939),(1812,1825632288867770111421064421892102),(1813,139103322218702),(1814,3136315827283694764036),(1815,15101304956),(1816,30240126869509),(1817,12282306631),(1818,139100369002644),(1819,1148557007965921332),(1820,4686022469615054454831),(1821,110621361560691084022628393),(1822,869299194304921649),(1823,10805780496),(1824,4686022493804511608892),(1825,1819524076835184693),(1826,572016533283668015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2603198,get4 s2603198 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2603198 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36b416086e5181d 0xa7614084730962 0xfac1dfc3f90789 0x378408c86ab1a72) (w 0x21fc03a829d096e 0x158c528828b08e6 0xe8a14ec01b0aca 0x36b437189478e3e)) (q (w 0x247a371c5650962 0x125415183fd003a 0xa7437184b70232 0xa0403a85630aca) (w 0x294400d847310fe 0x370433040758516 0xcd4702429d9282 0x83c35586a103be))) (q (q (w 0xa8c371c43b003a 0x46424a83fd18ce 0x4dc03a89551062 0x6c239887f0502) (w 0x13ea00dc28b14a2 0x6e145801b00ea 0xa8c15083fd0dc5 0x1d608c8281092a)) (q (w 0x6e239801b0925 0x16ca145cc890b6d 0x89401a44fb94b2 0x1b8e1258a58806b) (w 0x21d443fc5b3059e 0xd424d0c1cb12ab 0xd46146899b0336 0x8dc4e6c2150601)))) (q (q (q (w 0x294600d87b89403 0x21d253cc68714f1 0x13d462646e38dc6 0x2e2e103889e9547) (w 0x20c2607c1a113d9 0xc8c5364c3b8abe 0x31362e7820494db 0x24ac62a89ed0409)) (q (w 0x31560f881f50476 0xdba633c1a5012e 0x149c6574c898302 0x3426045869e995f) (w 0xaca698c9bd0b4d 0x7c411d80f9061a 0x6942378d0903ea 0xc3c18b876a8477))) (q (q (w 0x17542d9476b8566 0xacc32385a69b5b 0x31560d28c549b7b 0x26f2684c46f1a12) (w 0x26f62d485a70062 0x13e4343848d137d 0x12a424686130c1e 0x81211dc23b14a2)) (q (w 0xa3c44649bf844e 0x223618682ad0566 0x1ab26e0c55f105d 0x184c6598de187ae) (w 0x35362e28d4c9c3b 0x312a723c11717ad 0xc546da882d01e2 0x312e08b8c3a905b))))) (q (q (q (q (w 0x38765288e1d0475 0x1d8a55cc6871571 0x228a724c00f1292 0x23c72448a38646) (w 0x3874724cc550106 0x2bb211dc7ab0476 0xc743ea4aed8baa 0x3876119865c8fab)) (q (w 0x17c2725cce519fd 0x38e2726c5f9083e 0x27045b94e398662 0x394611d8e4f85f6) (w 0x4f2722c2571c89 0x17741dc4e5380c2 0x69c1c885ac9cab 0x69c1c880351caf))) (q (q (w 0xa2e0e5828a806b 0x169a72ccc230f59 0x170c1528e5b8322 0x394611d82fb1ca2) (w 0x397643a80550515 0x2a2a72fc9ef0b51 0x39443dd4e61803a 0x241629389049ca3)) (q (w 0x72c16786670b65 0x399652b800e9cc7 0x246c733c1270515 0x1edc34687ae9cd3) (w 0xd2728ce5114a2 0x148c44f4035811e 0xbc45624e6b8a56 0xb0c1178af4958b)))) (q (q (q (w 0x3942737cd411cdb 0x163a4fbc7bb13ee 0x3242728c17108ae 0x1622648c89306d2) (w 0x27dc3074de59bca 0x6141bb49f794a2 0x21d41ea81f286ef 0x5b41b94e718396)) (q (w 0x115c2fb4e73864e 0x22a41b48cfa9ceb 0x33ee0ba877286d3 0x1a7436f832f0539) (w 0xa8c17c8198853b 0x34346d14e778542 0x368e17c83570de2 0x375273cc6a71b6d))) (q (q (w 0xb5c29885d70e82 0x39ee21983f29bab 0x5aa129c32904a5 0x9ac4564e7d85e2) (w 0x2a2a73fc8e1063a 0xe2c2d2411d823a 0x83c56d4e818b9a 0x4ce31281329d07)) (q (w 0x27dc742c6870f6d 0x19ec5084e8794a2 0x3a264fb8a511d0e 0x1e444d084a91cd1) (w 0x27dc528867b0f5a 0x3a2e74488309cd3 0x75c464837f0539 0x3a2c08c811b1d12)))))) (q (q (q (q (q (w 0x2a8c3d8823b1cd2 0x4345288cfb1c7e 0x39a41978e871d16 0x294434487af0f22) (w 0x27dc33d87bd13ee 0x3844716423b94a2 0x4544c18473092a 0x8ec0b9813b0222)) (q (w 0x294211dce871d12 0x8ee4fb823b13fe 0x17e214ec44d1bbd 0x46458f49f786b6) (w 0x18543db49ff8236 0xbc47398d408c2b 0x357c0de4aa3908a 0x377e0cb8e249abf))) (q (q (w 0xde41b9823d1159 0x389668986749c23 0x1894339843d1569 0x39a618b87aa8ce7) (w 0x2672643cc8716b9 0x5c463a499d82e2 0x79c3708cb098eb 0x32d43d64e739bd6)) (q (w 0x3a2612382ce9d0f 0xd0c29f867307e5 0x2a844f84bef97de 0x2a8c1504aa184fe) (w 0x25d45284aa38502 0xac322816a94a3 0x1ee2745c5a90b4a 0x3dc7454e8d92ea)))) (q (q (q (w 0x7442db4e8b8722 0xa3c0078205075e 0x16945a385a89d1f 0x39fe2a58e7e968f) (w 0x3a461c881af0b51 0x351c2118e270cb5 0x215c28e85250a3e 0x157c49a88310082)) (q (w 0x16f43e24e2788e6 0x3a562de87a89d27 0x1eda74bca511d1a 0x1e4474b8e271cfe) (w 0x3a6e44981f29d33 0x26e474d80970f61 0x3a5c74c831b0616 0x16f43e84e978f22))) (q (q (w 0x22042088bee9d33 0x3a7674c8bef90be 0x344c55985df1721 0x3a7674e8e991d3f) (w 0x217c55a850d0d89 0x15fc3de86c59a26 0x39fc411485f8952 0x2bac0c586c4956b)) (q (w 0x1b16254885f156a 0x203442fc5df0b65 0x224c4dc81f3012e 0x1b1418d830b1566) (w 0x29443c88e971d3a 0x16f43c9430b9d1a 0x2ad62de87be8d8b 0x303c44989b903d9))))) (q (q (q (q (w 0x1c2a73fc307034a 0xc2a74bca410246 0xc2e7468a510b76 0x5f474589ef168d) (w 0x27be749829b08e6 0x31dc41e80f11d1d 0x27bc55a8e931d22 0xc5c323896493df)) (q (w 0x294436289ef0636 0x16a2362c30b1d1a 0x215a4f7c391034e 0x2a5c49a883100ea) (w 0x1d62af84730502 0x2a5e1b48e97001d 0x2ad634580750f6d 0x123407582291929))) (q (q (w 0xda400742298952 0x157c11487ad06d3 0x32560be89ef0d16 0x2ad464a8a970fd9) (w 0x2a5e607868b13de 0x1d411483690fcd 0x201c2af817d17a6 0x12a42468a9709ee)) (q (w 0x1d63d5868b12ea 0x1d4114c67f0f79 0x1b1418587911cfe 0x1d65288e8d0b76) (w 0x16da185c2411671 0x1734440436989f6 0x1b161428e2c89f7 0xe0428f8a390cb5)))) (q (q (q (w 0x38b424985fd126a 0xe0623988c9163e 0x912440c5bd0035 0xff408a81110022) (w 0xdec2498831168e 0x2482122c4731192 0x389c7438a398e76 0x29045d94a51848a)) (q (w 0x2c3c1468e9118ee 0x2a5e73f87c50f82 0x29464408cb514a2 0x2ad644c83bd1075) (w 0x2682587cbef0fe5 0x2c3c099892115a2 0x4dc2548e9d196a 0x1eb2528ca510036))) (q (q (w 0x220455287a91472 0x2a5a51cca510abe 0x2a8c5424a97954a 0x220431987d10f7e) (w 0x3a3451c8a510aae 0x2a9403a4a8580ea 0xdc41358df09547 0x37c258fcb0f0266)) (q (w 0x2c3c58f8133068a 0x28e409b84a91546 0x4ce54280751d1a 0x39fc3e886251c49) (w 0x294451c81330aae 0xc7403a8e8d1102 0x1f2c2af82448267 0xa5416442459102))))))) (q (q (q (q (q (q (w 0x72c1a283af001e 0x28e64f78df110ea 0xe6c1c088750fd9 0x20c425981150222) (w 0x4344d0438188e6 0x157c2b187ed1c1e 0x232424983fd0702 0x28e43e9438188e6)) (q (w 0x2a9412283810fae 0x19fc3458e8d00ea 0x220454b42458266 0x9167468075048a) (w 0x1fcc4d0810d1c25 0x6c03a8e99154a 0x914099867f1d1a 0x3a342dd801a80eb))) (q (q (w 0x222c44c407580ea 0x1d43d741339192 0x8144dc885e80eb 0x259410b85a6848b) (w 0x189c29f864e8703 0x222e0d98a668a7f 0x28e663085df1289 0x33c063823f04f1)) (q (w 0x1126224858c94a3 0x2a16036816f0281 0x313254bc6a71c05 0x154c3244aa38c52) (w 0x246c3c84b0f8b9a 0x32642b78598963f 0xd845868e788adf 0x4544184bb384c6)))) (q (q (q (w 0x3136198875697df 0xa7a5eccbd90cc1 0xbe45d94c619bbe 0x2fbc09d83630222) (w 0x2ece131855f02e6 0xbcc2af83311b45 0x2ecc58f4bef80ea 0xbe41504bb380ea)) (q (w 0x4725cecb9d13e2 0x4540888b9d17de 0x258c686813b0a4a 0x157c03a847302e6) (w 0x1ec45d987a8823b 0x26dc30786870f6e 0x17c09f49638f56 0x2e942ea8c28973b))) (q (q (w 0x1d45d9c4510b7e 0x1934551865097df 0xe645a34aa3928a 0x173c11689ec992b) (w 0x32d610e85aa845b 0x98c686c5bf1a15 0x1a1c5f787b69b47 0x95c7014bef8c1e)) (q (w 0x258c5f787a89c1f 0x2fbe2a58aa292c7 0xd8a709c5df1671 0x64c14f4e2782ea) (w 0x24fe07b893e9c5b 0x122a73fc51702b1 0x79228cc0e70a32 0x1e40074e8780c6))))) (q (q (q (q (w 0x292626b8a489d17 0x3492666c5771999 0x133c6734d2589aa 0x293e3428a4e99cf) (w 0x230a714c3a11c51 0xc8c07847538ea6 0xacc2a88ba29187 0x28f25d1c323020e)) (q (w 0xf47064a3d8d0e 0x34a60c38d289c1b 0x22aa3a9c17d0ea5 0x19ec31288570a3a) (w 0x3a455c9630f7a 0x2764314894b01ba 0x16dc4968b07040a 0x31dc54d8a59175e))) (q (q (w 0x27661468653174a 0x22ac4ec8e850c1d 0x2ae43db49d992c6 0x1ec43d681171876) (w 0x1ec445589d9163e 0x1d44ee87b693b3 0x3a36343860e9d0b 0x10bc2d84e859d0a)) (q (w 0x24b40a182ca9d1f 0x19845d785b7064e 0x2e942ea8a9b14b2 0x184c14686530abe) (w 0x123430984f90f6e 0x50e3d683bb0952 0x24b67428b870f21 0x1ac48f41438286)))) (q (q (q (w 0x157c5ec491f889a 0x1d40a1832f0f6e 0x22ac4ec87a9125a 0x4743db414392c6) (w 0x1ec208ece8d0f56 0x4764db811d163e 0x69432383d70b59 0x183c30989b118aa)) (q (w 0x392427c86129157 0x3a34254848d026e 0x319c4558796925b 0xd440a38c549157) (w 0x1e6c3ba861311be 0x230449688ab0fce 0x391c1a8c143023a 0x23044068ab91046))) (q (q (w 0x319c3d3477580ea 0x474460880d0eea 0x3a3440347758286 0x22ae08b8c3b1c92) (w 0x22ac7248d090f35 0x50c08e83510eea 0xd4673389a0823b 0x13e23bac06f0281)) (q (w 0x194c1a848ab8d0e 0x184c27c84a90776 0x1eb424683bb0952 0x1b4c73b43519d1a) (w 0x46424a837f0d36 0x11cc14088310236 0x24b63d5855f03ae 0x397c4b1c1910545)))))) (q (q (q (q (q (w 0x11cc49687dd0502 0x4744db807506a2 0x22aa1a8ce8d0286 0x183c6de8613028e) (w 0xeec1a88c55034a 0x12a42468143023a 0x50e30282d0823b 0x33c208ec11d0f71)) (q (w 0x8542f843518bae 0xf1448f83c89157 0x26a42ed491f8b7e 0x26a60cb82a2925b) (w 0x162a4d8c8df02a1 0x52a4dbc6a11a6e 0x17744f949d9810a 0x2ae6587875a93e7))) (q (q (w 0x2702587c5bb1d25 0x2e1e32d866106ae 0x24d420d84230b1a 0x351a20dc4730abe) (w 0x10442b85250a3e 0x24d420d8473096a 0x198220dc4730abe 0x157c49a8d5d1116)) (q (w 0xf3e1e789a497b3 0x4744d2ce950035 0xe6c70a870a9877 0x73c59c85b70496) (w 0x34261d7800e98cf 0x24d26aec39b13f5 0x383449a4a7594ea 0x162c08885250282)))) (q (q (q (w 0x11cc0b988c90276 0xa4c1224dbd8abe 0x38560e5834b0592 0x30ec6078c671be2) (w 0xfcc244800e98cf 0x18941d48c0d0c12 0x16ec3f3841b0fe6 0x1d444c82a304fe)) (q (w 0x30ec2d481a70322 0x23241bd85a50b9a 0x319c3d5811d0036 0x303617982a08837) (w 0x36da20dc41b0f6d 0x12cc4f88041128e 0x37541f485631062 0xbc417c88870fe6))) (q (q (w 0x16ec0c882a50546 0xdec28e83fd0b52 0x18cc46481330926 0x106c2bf801b08e6) (w 0x1eac08e807518ce 0xa8a03acc3b1bae 0x44409d411d850a 0x31bc28384b28267)) (q (w 0xd4220dc71f0e46 0x28f43e5494788f6 0x7023e5c7cd0f8e 0xbc5d64c3b8076) (w 0x2dec2d28b470c8a 0x1eca5bdc38d1216 0x319e5bd8bad80ea 0x319e63389dd0f61))))) (q (q (q (q (w 0x1ecc637ca3d0f6d 0x252a633c07518ce 0x2e226eac205121a 0x242c2718b47005e) (w 0x319c3dc4dd7871a 0x12a448a858c98cf 0x17346ea4e4982e6 0x19ec2a68649045a)) (q (w 0x39243128e1313e6 0x1f2c5bd87c508a2 0x319c3e687c70f82 0x22ca116c79100ea) (w 0x24523e5c0f30906 0x25d2459c5571b62 0x2a9a116c7b9045a 0xe344858b47005e))) (q (q (w 0xbc25349758aa2 0xdd413788ac954f 0xd8c0ee82a496f7 0xb2c3028b8e98cf) (w 0x4ec193810d0e16 0x98c1b182f11ac6 0x154443487f2971f 0x2cdc70183610662)) (q (w 0x44435382f105e6 0x50409d806718ce 0x2e3c3e987e91b9e 0x26da434c7a900ea) (w 0x163c0338111089e 0x26de6e781410276 0x24d423c86ab1591 0x157c2c6844719e2)))) (q (q (q (w 0x2e3e3ae87bc926b 0x4ec0338111126a 0x1ebc4eb8dcf0282 0x1ea443489b70a3a) (w 0x26de03a8b3290d3 0xc745bd89510c99 0x26dc5c7877d0abe 0x21a40b8816d13c6)) (q (w 0x193c74a89ce90d3 0xc9c11b82cb0c0a 0x380c128855106c2 0x1eac3538c6705e2) (w 0x4340888bad0f5e 0x373c0a0813b00ce 0xc9c4524951845a 0x25443d448a58542))) (q (q (w 0x26de49a881692a3 0x26dc49a89751019 0x25d618e8af300ea 0x25d24dbcc9d0b19) (w 0x50409d80670222 0x19fc4eb8c751b9e 0x27c4118865a92eb 0xa94151843b0bfa)) (q (w 0x24d420d80150e0e 0x33e42c68039088e 0x260c0a0813b0b16 0x1efc45987d10266) (w 0x25441a9867f12ea 0x8c63d688690952 0x106e152843b1ce5 0x35bc53d83fd070d)))))))) (q (q (q (q (q (q (q (w 0x379423c8ac88e0f 0x10ec3ab47bf8b12 0x37dc2fc85f31962 0x1c6c3ac87bf0b0e) (w 0x1a7434d86ab0d42 0x9fc168471b8abe 0x1c6c38b87068eb3 0x106c0c981971772)) (q (w 0x1d431981110272 0x19c4a3441b8abe 0x12d425c887b00e6 0x1ef466e841b027a) (w 0x19fc6e787ab1d2a 0x21a411684a913c6 0x1d62118c7a90462 0x2acc1508a41039e))) (q (q (w 0x1e4218dc2f10636 0x173c4d942318462 0x106e3018605059a 0x319c178864d0ca2) (w 0x1d43d985510f5e 0x2f22383c141021a 0x1c1c3d4471b8b9e 0x15446fc87bc8e0f)) (q (w 0x98c73c83608eb3 0x375c3fa47bf9bd2 0x194c34a87bf0fa3 0x182c03a87b30eb2) (w 0x319c3e887fa8eb3 0x19c3d9875905e2 0x454088807513ae 0xd82383c7070282)))) (q (q (q (w 0x36dc3acc35f1c1e 0x8c438387a88fa3 0x4ec3d687ab045a 0x2f2420d864c8e0f) (w 0x9443aa441b8a86 0x65c165832706ba 0xbc415082a504fe 0x106e6f487b70836)) (q (w 0x21a63ab83271bcd 0x106e3d9841b0f5d 0x28fc14989bf0381 0x1a7416782cd0dbe) (w 0x79c0f281970366 0x1edc33e8e9504c6 0x24d60cb8dea9167 0x8c420d88b30f5d))) (q (q (w 0x4e408880751b9e 0x1eac116810d0e0e 0x22ce2718cbe8837 0x1cc3db8dd70f61) (w 0x28c082816a928f 0x213470084b692a3 0x2eb24bac5ff050a 0x106c09e8231128e)) (q (w 0x375c3f3441b8f52 0x1d43f487c100e6 0x380c0cb86a6928f 0x2fbc1138bbb0eae) (w 0x150c45987e70b82 0x22ce3e087d31bd2 0x391467283fb18bd 0x1b7c6db81c106ba))))) (q (q (q (q (w 0x2ee434e86a70ec2 0x2eec3f981e5032e 0x22cc33e85bd04c6 0x1e0c4a3813d0222) (w 0x1f946e78de902de 0x1f043e987e90fda 0x8c4383816d0836 0x50a0e0c075045a)) (q (w 0xdd432688ad039e 0x106e11887b6845b 0x812116c31b0459 0xd141a08ab30e36) (w 0x1a2c2a1810d045a 0x1a2c2a18b7a845b 0x1b7e6eb891c8683 0x1b7c1a085cf1481))) (q (q (w 0x25d415082f11792 0x8b409e807300ce 0x8b63d58dcf0d16 0xd0610882090bf1) (w 0x1df2116c22d0f51 0x6340a087a900da 0x2eb420d822d02da 0xd4c35a422d8382)) (q (w 0x38440b68d068837 0x1fb42a1868b0836 0x1d40e0822d0fd2 0x26820e0c7910462) (w 0x1fdc0b988c11356 0x8b603a88131022 0x2552118c60f0f71 0x397220dc1cb1cc6)))) (q (q (q (w 0x1ee4254841b121e 0x8b60e0822d0462 0x1eb2118cc5303dd 0x3a343dc422d845a) (w 0x8840f6422d845a 0x18141b38a410c96 0x24840e58c47059e 0x8b44f087b886cf)) (q (w 0x5041278b6e845b 0x5cc3db46b586c6 0x1b7e15281910d6a 0x5cc1ab865d1045) (w 0x92c0a1810d0276 0x16cc43a85d514b2 0x72c2a8864d0c2e 0x1c6e3128c968e0f))) (q (q (w 0x72c36f8bad0e0e 0x1c1c17886de8e0f 0x97c6db46df8396 0x1ebc36f87aa8e0f) (w 0x1ad643186b48dbf 0x7bc10d854d0c9d 0xa8c12285dd0322 0x72c13f82930b66)) (q (w 0x226c5f648138c4a 0x72c40982d10696 0xbc435a48138c4a 0x43402d87b31026) (w 0x72c0b9813b0282 0x2862409c0750f6e 0x204c3d54863834e 0x8b436f860b0d2a)))))) (q (q (q (q (q (w 0x36b432d422d8382 0x1b7e2af8a750bf6 0x8c2116c22d0f5d 0xa8c43a81910872) (w 0x8c60e5827f0b66 0x17a42f3852f0805 0x33cc2b180170026 0x27c43a086a70cba)) (q (w 0xa8c3e882570bfa 0x93c0f781910f7a 0x8c4168832706c2 0x16c35a82f905e6) (w 0x5040868111022a 0x15fc03a86330276 0x346414540138396 0x8c614a8231150e))) (q (q (w 0xdb2145c6e30ef1 0x934185846702be 0x37c421c80550772 0x4f402d88750ef2) (w 0x1df414582d1021a 0x4c0b782310f66 0x4e03a81cb0952 0x19f432482231471)) (q (w 0x152c00988870c4a 0x8b40e087af0f56 0xd7c38383628027 0x43418d836682bf) (w 0x8b6490816d0276 0x4f218dc68b0f56 0x7cc02d823114d2 0x72c116867f1922)))) (q (q (q (w 0x1f7436f87e2845b 0xc6c0e584a9045a 0x704254801310d6 0x57c0fb8e028027) (w 0x4c3d6415f8fa2 0xa4c16840138f22 0xd6c61f41c18696 0x2994259422d85e2)) (q (w 0x8c633088370baa 0x33bc2ea8a65133d 0xc6e08b8dbf022e 0x354410782d31b5d) (w 0xb0c662883b045e 0x45c14088991a82 0x3144445887a86cf 0x180c5f3436d92fa))) (q (q (w 0xd9a297c54311ca 0x45c14088991656 0x4e0098cc50f56 0xbe4152820906c5) (w 0x157c08b836c8c93 0x1ad617c883a86db 0xfca009c0130f21 0x339411c46df94be)) (q (w 0xcd444a8ae50bb2 0x114418186f90d4a 0x1b8e2af843b0b76 0x1be62af883717b1) (w 0xfca383c5bb0bdd 0xe4c2db85b30872 0x18a431384a51372 0x2d0c4a647d18c06))))) (q (q (q (q (w 0x185c59786050c2e 0x204e13187a88fbb 0xb3a435c1cf1545 0xf4678487b80aa) (w 0x29ec27f89b4910f 0x222e1dd80730b7e 0xc6a44dc1151739 0xcbc37c431b865e)) (q (w 0x22ce0c98c6a915b 0x3a20dc41b0c1d 0x16fc6c64921950e 0x25365d7800e928f) (w 0xd8c1af832b166d 0x22ce14088b292ab 0x221a4bac15707e5 0x221e25a84b70aba))) (q (q (w 0x15ee1f683ef0af5 0x12d202ec45500b9 0x367a4bec56308f2 0x11342fc85f70b92) (w 0x35622e4c7271962 0xfc4b949b388f6 0x25ce1d080630972 0x26d619a81b51281)) (q (w 0x26fe6f48c4d06b9 0x3a4e7c0fb0025 0x28e60bf8bd3191a 0x1104471843d0b2d) (w 0x16c02583cd0b72 0xdec09381d30296 0xb8252fc4e7094e 0x297c0074a65805a)))) (q (q (q (w 0x299451c83bb161e 0x1284241848102fe 0x29d62a184e7094e 0x3c3e685bf14bd) (w 0x5fc5328a3914ea 0x129c25084830902 0x3a51cc54309ce 0x99c3bf4a5f8116)) (q (w 0x48c654477f84c6 0x4c51c87b694eb 0x24840a54a39939e 0x2486558848302fe) (w 0x2e2449080271195 0x3c69e87b09243 0x120c2a18921024e 0x1d451c88711562))) (q (q (w 0x21c63db89cf0026 0x2486132807103c9 0x53213eca3f04f9 0x4c27380fb02fe) (w 0x120c2548134939f 0x4c27380fb1562 0x28e62028e7a826b 0x12d42ab88c50b2d)) (q (w 0x15402985b91472 0x2e242388481026a 0x150c43880fb1562 0x273c086801309ce) (w 0x37d411786f0826b 0x464667875f1366 0x83c1408ddf08f6 0x2b9a438c8991076))))))) (q (q (q (q (q (q (w 0xa0443888c58236 0x12b435382b890e3 0x10ec160875f0372 0x21c41998cc31662) (w 0xae61408899032e 0x1c2a09ac1350f6d 0x31bc09a44ad9482 0x193443587dc826b)) (q (w 0x127a3eec55f0aa2 0x19ca29dc53b0902 0x640cc46739a26 0x21c630382c890d7) (w 0x12924cec1171339 0x16e24e7c5ab1af6 0xed62f081d1076a 0x21f40d286050555))) (q (q (w 0x30746224a3f862e 0x2a8e2a188e312c2 0x2e02573c25106c1 0x34f4250814b0906) (w 0xcc45734b2b89d6 0x26cc1998c6095cf 0x377a597c281118a 0x2cbc14f88c5162a)) (q (w 0x33258ac2811366 0x30ec0f04b2f849e 0x2cde0c38b7a9667 0x1af444f82370be1) (w 0x2dbe18b87ae9687 0x1f525bdc31d0f5d 0x86413c47d58646 0x1c6e5bd871a8433)))) (q (q (q (w 0x2e3e54c8b950f1d 0x33f238dc71b0f79 0x13ac24f4b9588e2 0xa6c0094b9d871a) (w 0x157c15c8b14975b 0x2e7459b87868573 0x4a58ac64d0c06 0x197c1938b151742)) (q (w 0x262428e864d0c2e 0x1c6c2af89830b16 0x1544708471b96f6 0xed41f9498982da) (w 0x2dec4c44b15801e 0x281238dc7af0e36 0x21542e185f10baa 0xc9c2a882630f7a))) (q (q (w 0xbc413185bd06ba 0x98c4b989be9313 0x242c3d849738abe 0x2624152819112e6) (w 0x1eac38d82f10f52 0x8dc38249739742 0x193431287bc9313 0x1eb24dfc9730aa2)) (q (w 0x193430b88850fba 0x25cc4df85510abe 0x14ca38dc7b70e36 0x2e5459547dd9a02) (w 0x2ee2442c4eb0942 0x1046a3497380ce 0x1af24dfc4b3096a 0x1d9471d85db03ee))))) (q (q (q (q (w 0x28162288ce90dda 0x1f9a114c2290f5d 0x2e8c3eb82b90e16 0x3ec3a9816b0152) (w 0x129a15cc787063a 0xe34275875381f6 0x2d043f342b98572 0x1e1e3cd8013022e)) (q (w 0x242c0c88ad907b9 0xae43c38ad9871a 0x4344c184570bd2 0x12cc25a83270736) (w 0x340c23c8ac719da 0x8a432989b70d2a 0x162c2c6851d0882 0x1ea430580750c66))) (q (q (w 0x37ca114c57f0e36 0x1c6c11482b98952 0xae467c42298afe 0x16f42bf871b0452) (w 0x1dc43b342298f52 0x100453d8e3b00d6 0x12bc2528a0506f6 0x26bc1ce847108f2)) (q (w 0xae622885890a3a 0x5dc30087330d91 0x12b43f944af8502 0x4dc05e80a9095e) (w 0x29540f340a9821a 0x1c454a84af8b86 0x17a654c878f171e 0x17e453d81dd0545)))) (q (q (q (w 0x193c50285c307fa 0x2a42fe86170a12 0xe7415c84b50bd2 0x2e8c0b589af0fc6) (w 0x5b4319831d01f6 0x2a622885890a3a 0x5da15cc1010f55 0x1d2c03586a10d96)) (q (w 0x1f741fe81fb14f6 0x7920fdc47908f6 0x1a74373806b04ba 0x1b2449081768a13) (w 0x26cc15e83330a12 0xcdc16c86008a13 0x1b2436387330dfe 0x264216cc13702ee))) (q (q (w 0x12bc2fc45e986f6 0x12be1328071152a 0x10ec15288b10291 0x16c0bb86c90dce) (w 0x29ec2ec825d03ba 0x10041fe85ef0bf2 0x12d4086816d0fba 0x11442c4842503f6)) (q (w 0x1bfe3198075026e 0x33b411b850905b1 0x12bc37f861f158e 0x7ec25984b50742) (w 0x11442c480a9084a 0x4dc11480750c66 0x15fc38d867f0f52 0x1c6c254867f19ba)))))) (q (q (q (q (q (w 0x1b1c0bb40a98afe 0x2a43d742d98dd2 0x1f042388bb48153 0x24540098b4115ba) (w 0x4a284c4a90f26 0x1e9c37fc88b020e 0x162428e857f0952 0x2a3424f474b88a2)) (q (w 0x1474228847103f6 0xc745418ae283f7 0x10940fd84b30736 0x18cc2c4851d0e96) (w 0x19fc284845100ea 0x12a430584ff0e36 0x4f20fdc3bb0afe 0x1e9c03989790962))) (q (q (w 0x19fc28481fb0abe 0x2a427f82290e36 0xeec2bf84a90c16 0x1e642a886fe83f7) (w 0x12a405481fb0f86 0x2212054c57f0c16 0x11741f941fb81f6 0x15443a9422988c6)) (q (w 0x1ec422ec38d09d6 0x2b7237fc0a90a13 0x1e1c25a801308e2 0x12a440684ff0abe) (w 0x15fc38d867f0c16 0x11c44bd84b48e97 0x4c0838b41094a 0x2a43a5838d0f22)))) (q (q (q (w 0x19fc66e85510dfe 0x1ebc2bf871b0952 0x2e041ed40a99d2a 0x1bfe4c187b0894b) (w 0x1f742008e070f51 0x1d431984510b1e 0x1bfc2ae85590f62 0x1e6a22ec45d0152)) (q (w 0x7a3a5c39b15b2 0xe0c109820f00ce 0x1c0438786e70d3a 0x1d2c0888117067e) (w 0x170c02085f1046e 0x11e432784b50966 0xd8468182f105a6 0x18943d48263159a))) (q (q (w 0x260c22386950ca6 0x163467c851d0882 0x182c03a86330b16 0x2a41a9857f0e36) (w 0x334c2f8401f88ba 0x83c10a876d03c2 0x113c1698b430e46 0xd841788625113a)) (q (w 0x1ea41318acd0d2a 0x7c2af855d0ab2 0x15fc38d860b0c66 0x1a6a00fc0a906a6) (w 0xf2c00b847b00c6 0xe7468887390966 0xcfa109c7dd0a66 0x37dc0fc821105ba))))) (q (q (q (q (w 0x1d943b787510e12 0x11e411b84b50bb6 0x8b4109835d07d2 0x1624703851d0802) (w 0x1d431984511a16 0xe3469d41f984c6 0x7e407d87b10427 0xd4c34a86530c4a)) (q (w 0x1ea42bf871b0c16 0x316c2a880a9003e 0x25920fcc0a9003e 0x170c5f683250646) (w 0x1a5431287a91c0e 0xd4c00f81f90b0a 0x15fc38d860b0152 0x3ec1098b0e803f))) (q (q (w 0x323a0fcc01f0aa2 0x191448686090552 0x4c74085a50752 0x1a541c686251216) (w 0x1c6c30581f9161e 0x7c05483530afe 0x2a60fd87b0803f 0x226410786e30f79)) (q (w 0x7c3198bc11076 0x1eaa0fcc7af0502 0x7e445887d517ba 0x19420fcc01f00ea) (w 0x17e431285c30d2a 0x1474178835b045a 0x182c22885891076 0x260c0fc83530afe)))) (q (q (q (w 0x22c471a87aa83f3 0x7e600f807503f2 0x1eb20fdc8750fc9 0x3ec4d7839b10ea) (w 0x7e422885890a3a 0x13ac1f141f9803e 0xe342758c428427 0x7c2c684410f62)) (q (w 0x5b42a880a88553 0x3712054c1f90552 0x2e8c3d541f98232 0xf1400b83868553) (w 0x334c16142dd8796 0x1d9467482dd0962 0x157c69b86ed0e22 0xc9622885590aba))) (q (q (w 0xe6c2588dfb0585 0x11442c783fd078a 0xa0403a8633064a 0x1eb219fc2a90152) (w 0x1c4469b41bf837e 0x38cc1e283fd05ba 0x1d43d684510b1e 0xcfe19f80a9003e)) (q (w 0x5aa1c1caeb0f5d 0x9142018311013e 0x169c607837b0b86 0x8b414f81910b52) (w 0xe0c2a880fb064a 0x5b400f80750c66 0x2a419f85830b0a 0x284415482810c4a))))))))) (q (q (q (q (q (q (q (q (w 0x155c0df409f8152 0x2fa20dfc09f0152 0x48c0078397034e 0x289464680910292) (w 0x6fc07d816d0f5a 0x337404f833f003e 0x27e28480a90952 0x4a054c31d1c79)) (q (w 0xf7a04fcba3013e 0x25c609838d1a12 0x1ec40dfc86309d6 0x4c04f85bb003e) (w 0xc962dd87e68623 0x315219fc5bb0f61 0x16ec3cd846f0d3e 0xa3c42386088707))) (q (q (w 0x20343128245061e 0x31dc1c1836d0b76 0x69465988631216 0x1f9a187c09f003e) (w 0xc3c65985bb071a 0x27e04f801f0622 0x4a187c34b0515 0x6fe48581bf034a)) (q (w 0xd24009830f1151 0x303c0df83b900aa 0x27c3bc88750872 0x1edc00fc4a9003e) (w 0x6fe65a89ce813f 0x1282187c68b0f5d 0x11ec664431181f6 0xe0e0c18d8e8693)))) (q (q (q (w 0x1eaa141c2831819 0x9946f74403834a 0x1176198835c84cb 0x11be32785a30561) (w 0x2c4a00fc01f0269 0x27c00f854316de 0x81209ac09f061e 0x189c2e685cf162a)) (q (w 0xc5c60c86510c52 0x3d4084830f0f5e 0x27c00f8543026a 0x3c1da892a8213) (w 0x12041cb88e308de 0x2e2430186070906 0x150c273810110c2 0x4d6191801e8203))) (q (q (w 0x1ea43c880731bf9 0x4d41598b0f0322 0x27c084801f0202 0x4063d8801f020e) (w 0x2a1c2d9824103dd 0xa3c00789b9040a 0xc8c23741098522 0x42404f85430fa2)) (q (w 0x303c00f81a51966 0x7c083810110c6 0x116c1d783d88203 0x2eac29d80f5001e) (w 0x6bc04f854309c6 0x404485838d003e 0x50c2d784cc803f 0x27e33a86770c06))))) (q (q (q (q (w 0x1312080c12b1945 0x183a084c57309ae 0x199c30741359cc6 0x13120a1c5b3059e) (w 0x4f20f7c47f099e 0xed6266830f821a 0x124a237cb5f001d 0x6d46c945099222)) (q (w 0x14ee2e18b728a67 0x16322d1c8f10f79 0x15c0ea469f82ea 0x29ca371c5b30b62) (w 0x57432642438486 0x1d43da415d982e 0x1664313815d0e03 0x56c28d415d8a6e))) (q (q (w 0x14dc31384811562 0x57429b85990f66 0x4fc5aa83ca82b7 0x1a41408d8282bb) (w 0x4ec0a082a10072 0x1d2e00f87b28e37 0x1ebc3a8c16f0ef9 0x1d9603a874a8ea7)) (q (w 0x1a2c313853717cd 0x1dbe27287b88ecf 0x1e1e00f8a3d0f71 0xe9c26247d18f66) (w 0x2cec2b88aa28fc7 0x1ed423f84cf19ce 0x1f443d9868b0ece 0x10bc20483f28fa3)))) (q (q (q (w 0x1f4638087d0908f 0x1f8e2b884d70fc5 0x2f8c2e6876707e5 0x59401480b290c7) (w 0x10bc2668b7702ce 0x218c2b8859b08be 0x17342e786030c52 0xc745f181850c9a)) (q (w 0xa63e887670d16 0x1d9e4f4891d0f89 0x2dfa014c54b0051 0x79a3e8c4d70ae2) (w 0x10142d548858322 0xa7c0c883f30812 0x326438182f10502 0x16642b68d1f0d16))) (q (q (w 0x1c0e345818b09b6 0x1f043c185c1095d 0xa438187ef0fce 0x1a2c68f844116f2) (w 0x1194381c54b0f56 0x15b464c8d1f07e6 0x1a2c0c584db0b32 0x1fbe22f8e2a8f83)) (q (w 0x62c2ce857107e5 0x14dc2a3868b09b6 0x1f043f787029117 0x2fd2381c7c11116) (w 0x9ec71587c18ae2 0xc841b98e11047a 0x62c3818d17062e 0x238211ec68b09b6)))))) (q (q (q (q (q (w 0x238213dc68b04ee 0x1c0e11e868b04d6 0x2a420adc56d02b5 0x62c34584db1566) (w 0x1a2c0ad870307e6 0x170c325470389b6 0x214c3f387830eee 0x1ee419384cb021a)) (q (w 0x1f5c3bb87808fdf 0x2de401487ef0fbe 0x93c1b9827b1736 0x192c2e1823d06f2) (w 0x15c40c5859d085e 0xba434584db0e06 0x2acc1bc83731126 0x9ee0c5868b047a))) (q (q (w 0xbc135824303d5 0x3c13d808b1942 0x10bc2658129024a 0x8f438185710b3a) (w 0x8f634584db0316 0x1f4426d815b0dbd 0x8f6345818b047a 0x216a121c15b07e5)) (q (w 0x15f213dc7d115a2 0x144e26584c90a26 0x1b7e2b085d70cc1 0x1c0e2ee83b10b61) (w 0x194432786250d29 0x1e0617f8e2c8eef 0x29c23ebc52107d5 0x125c2498039002e)))) (q (q (q (w 0x2f123f7c13b0282 0x4b4074488b820e 0x1fa2074c487052a 0x1fe244ec7eb00ea) (w 0x115425748a98036 0x1bc43b085ca91c3 0x1c2c12585b28b97 0xd723b0c1ff039e)) (q (w 0x14ec2d6490d85f6 0xa9415081910bfa 0x332c52f453b85f6 0x244653a81cb03e2) (w 0x245603a801f1021 0xcf2490c2fb053d 0x136c2ce49918af2 0x273e2a28596936f))) (q (q (w 0x349a1dfc3fd077d 0x21942b344018802 0x27a62a48c1090cb 0x124a502c55317e5) (w 0x150452e4a1188ee 0x1a142b989b6947b 0x29565808268936f 0x20d252ec3331661)) (q (w 0x2ef241ac37d0b8a 0xa8252fc58b0a3a 0x129a539c5fd0c6a 0x15cc53f4a758a8a) (w 0x99c0b783629507 0x222e2a2888a951b 0x186419789871835 0x89473e863a930f))))) (q (q (q (q (w 0x19ec4b44a918b86 0x20d62958834952b 0x16dc2d882470bc5 0xdcc45c83789533) (w 0x2ac6267849e9547 0x1622559c5270b11 0x29d2568c4510ab2 0x15c46034a7589ce)) (q (w 0x2b762b68c0695b3 0x249a436c18b10d9 0x941ee48f391e6 0x88420481b115c7) (w 0x2982575c9270b4a 0x28a2580cdd10bae 0x149c4134a2982ea 0x181432182ac9627))) (q (q (w 0x2c56294858e8c87 0xcc5534b2b8896 0x33c21a80c48067 0x9bc52940c58302) (w 0x2cde131890c954f 0x238a59dc1ff0bc5 0x2d9c264850d086e 0x10f4262443788fe)) (q (w 0x1cc0ae4b418b62 0x3141f9415d8aae 0x2912062c54f0a7a 0x2dd40194a458762) (w 0x85410683628067 0x27f603089fc9687 0x2d82288c51102b1 0xbdc2994b558906)))) (q (q (q (w 0xebc03e83dc96c3 0x2dd62e08d6896df 0xb025bbc4e30b2d 0xfdc1c34b799cda) (w 0x2dfe07d8ca696f7 0x30d214ec4450539 0xdec29d4b818ada 0x2e3e29e84a09713)) (q (w 0x2dda53ac0fb14e9 0x11844944b778a8a 0x2e561c88e5707c6 0x2e7624180f50941) (w 0x228218bc3171405 0x9c4ed402f805e 0x29d45cc81530942 0x1322450c17f0a8a))) (q (q (w 0x36463c49db824a 0x2eae1c98c049743 0x2be1f78549015d 0x39aa2a4c24d0175) (w 0x130443f4bb58bae 0x19842c1836090ff 0x2f06638859a9777 0x169c2d4840d1391)) (q (w 0xedc4dd49c9834e 0xa1e14385329377 0x2f1619983350601 0x2f262df825d0bf1) (w 0xd9652d8aa706c9 0x36c26385150c11 0x38430444c781b2 0x1284251850f086e))))))) (q (q (q (q (q (q (w 0x10de005847f098e 0x1522251c8e30945 0x18435044c7887e 0x212441f450f80d2) (w 0x15261978bc48a2b 0x1456219842f0a29 0x19ca41fc67f1c49 0x27bc00746738cfe)) (q (w 0x181c16384cc94b7 0xeac12385b6954f 0x212c7044bc58bc6 0xf3401e83a49097) (w 0x110c2c44bd3878a 0x28045304bd98ac2 0x20bc47882d30c72 0xedc2644a018c32))) (q (q (w 0xa5409682cc97bb 0x120c0798c8e97c7 0x2f9e07f8dba8907 0x213a465c0fb1195) (w 0x15041f94be9820a 0x162c0b98a0097db 0xf2c5bd83c89403 0x2fbe529816496f7)) (q (w 0x19c2236c46d082d 0x189433a8c650496 0x2fd60c1859697e7 0x2ca2602c32f04c1) (w 0x2ba1c7c38f149a 0x2be0bf800b01ee 0x3036016840f0731 0x11ee23c847b123d)))) (q (q (q (w 0x247e4c085fd0f01 0x504608c0151131 0x1d9e3b3813c9833 0xb4260ec3af175d) (w 0x2ce60e78b390496 0x20aa16fc2df1609 0xb7e06e82df01c6 0xba458280d91055)) (q (w 0xa3416f860905c6 0x73c18f820485bf 0x36416642e385be 0x812174c2e3051a) (w 0x16cc174899b1536 0xb7e14682df05c6 0x6bc74889bd1455 0xb8c732894c85c7))) (q (q (w 0x286a171c2df051a 0x16cc0e982e99426 0x16a218fc2e305be 0x18240d5899b0936) (w 0xb4452c866d0696 0x74c2db80551672 0xb8c16f828d05d2 0x17041e442df863e)) (q (w 0xedc5d742e380e6 0xf26242895a863f 0x178a24dcbe3001d 0x4ea4adc63107e2) (w 0x1d43cf47538ea6 0x1d43e44a138f3a 0x1c043d94a1b8f8e 0x2c160d58e0a9457))))) (q (q (q (q (w 0x30ee2dc866f05a1 0x1f7c3fe89211049 0x30fe1a3836e9243 0x310e304866d05a1) (w 0x1f2440e8b370ff1 0x311647185a4903b 0x6840e0c1c10409 0x105a626c5a91c26)) (q (w 0x6fc05881670b2a 0xa4c1a581590ba2 0x313452b82cf119e 0xb7c27e88e30a82) (w 0xfcc1db83af00aa 0x3c4a6868103a6 0x105e4718be0837f 0x6fc27f84f90836))) (q (q (w 0x1541d783b705be 0x11b20dfc00f129a 0x85c2e8854f13d6 0xfcc16f8c4f0362) (w 0x2534028804b075e 0x6fc27388e3001e 0x17441a5870a842f 0xfcc47182170b56)) (q (w 0x85e007894d00aa 0x50e02a81d30285 0xf3c205817f0b35 0x19bc33385d10b4a) (w 0x13dc02a82cf0696 0x16cc1db83af0286 0x16fc40443cf83a6 0x1eca236cb0f0f9a)))) (q (q (q (w 0x13f640e84f78036 0x6fc10b83cf07e5 0x1ff210bc00f129a 0x13f43e68825166e) (w 0x70c0d08cca879f 0x1540df82170387 0x1f6a0dfc00f129a 0x85e3ec87df0036)) (q (w 0x1694205817f02cd 0x56416f8c4f13a2 0x13fe00780550386 0x19d419384fd1241) (w 0x11b410b827f0c0a 0xb4419383ce89fb 0x3c02a857b09fa 0x74c34b846d042e))) (q (q (w 0x6441db8143075e 0x13fc02a81c305be 0xfcc10085d1188a 0x102c3274143801e) (w 0x27440a18625168e 0x15462081c305be 0x3c1f985d103a6 0x7041f985d10b4e)) (q (w 0x3c02a81d31c26 0xd2c2e885a48287 0x70602a81d3059e 0xf3a0c7c18f05c1) (w 0x70e23682170cfa 0x63c0e18d1d079d 0x21020c7c46d042e 0x5640c780c90432)))))) (q (q (q (q (q (w 0x184c1498327069a 0x102c2078a57059e 0x74c0e08405081a 0xebc1db81bf07e6) (w 0x3c02880550096 0x31040a182df0216 0x50e007805503a6 0x3994303854f093d)) (q (w 0x6fc1f9814311c6 0x63e4718c4c8287 0xa4c2d381a10489 0x1de46268c43081a) (w 0x1540a1818f0916 0x3c1f981d3076e 0x105420785a48287 0x1e6c48e8976831f))) (q (q (w 0x6fc56b80c8837f 0x244c52c41bf8f26 0x18647208b728383 0xa4c45c41c385f6) (w 0x18f416989cc842f 0xf401d8a168433 0xebe0c687c0848b 0x1eda1e7c88b0f55)) (q (w 0xb0a202c7ab1116 0x21ba207c2c11926 0x83431d44fd8a96 0x1c8a27fc2fd06ba) (w 0xfec63d4595884a 0x1652337c3bf12ae 0x1bbc67984b308f2 0x20bc11b8a608b2b)))) (q (q (q (w 0x1f361008d288f27 0x26da3ecc17b127d 0x121456e47db8316 0x202624389da8fbf) (w 0x232a28ac5790a29 0xec45a0481d89ce 0x21be0938c489083 0x1d9a445c6251409)) (q (w 0xc45324767826e 0x244e0478b949197 0x12ba2e4c5bf0b91 0x8fc05d44af8b7e) (w 0xf7a063c0cf018e 0x244c00780551b52 0x1d404b81511a96 0x3a540c5823f89e2))) (q (q (w 0x25c6da44f18036 0x2ee46ae83dc9227 0xe14494871708c2 0x1d4008808f1cae) (w 0x27ea1eec37b0776 0x124c1fe813d1c1a 0x2682230c8c908e6 0x364230897b06ee)) (q (w 0xff41ee810b01a2 0x123446484730926 0x27fa06cc4f1105a 0x4344d087970502) (w 0x46a3410b88e6 0x27ec4188421129e 0x1e943ca85230216 0x232424983fd01b2))))) (q (q (q (q (w 0xeec239807506ee 0x1fc206cc82d09e2 0x42e03a87a5154a 0x20c40018421129d) (w 0xeec4bd89fb08c2 0x42c291849507fa 0xdde239849309e2 0x64431a8a910b59)) (q (w 0x1e5c0c288991076 0x147408583770f2a 0x1d424a849306f6 0x11cc41680d909e2) (w 0x3c07082c88217 0x26840e5828b183a 0x3c0708a7c86ef 0x1bec0e58377183a))) (q (q (w 0x36403a80350216 0x8fc4d24035934a 0x1d43dd40d982fe 0x38421487ae81c3) (w 0xc6c3d6410b806a 0x148c37b87470ad2 0x11cc2bf84910a56 0x8fe4fd88310842)) (q (w 0xdec6598aa50fa5 0x27ec1cd8875047e 0x8fc55281fa847f 0xe6c08589a501c2) (w 0x25ea01ac03513f6 0xa5452d41fb85be 0xd40fd87aa847f 0x3643c840358216)))) (q (q (q (w 0x3440074035806a 0x11cc291849281b3 0x7ee2dd880a8217 0x6c2dd80350f61) (w 0x32cc0d28d30806b 0xdde19f801a8637 0xbfc6b582111261 0x3534296895687bb)) (q (w 0x18f2214c6e90e72 0x141431e44618a4e 0x112c6d544f18c36 0x1a45618bd68b5b) (w 0x147c0b987270282 0xd43fc46358a4a 0x78237bc7fd0fee 0xe442d441e19616))) (q (q (w 0x1c5e094800e8df7 0x1ce616a82d30581 0x301a3a3c0fd0565 0x3cc60a47958ae6) (w 0x1f0466f859e8fa7 0x2f3443247c194c6 0x117c2b88596905b 0x24762b683f29063)) (q (w 0x2982490c4211bb5 0x25b2494c41f083a 0xee454c493f8bbe 0x26864f48b58929b) (w 0x2696240853511c9 0x35124dbc4df16b5 0x3a6c21c8e7110fe 0x16cc30988751126)))))))) (q (q (q (q (q (q (q (w 0x27360e58c7f0526 0x2d741f680091465 0x15545f749d19532 0x276e1f683f10bc2) (w 0x1af24fdc3b916b9 0xb7c3d549ff9bd2 0x285e5cc800e940b 0x1692122c0390489)) (q (w 0x218216dc38b05b6 0x34e2430c4810a6a 0x125c249847508ee 0x4a426f8c3894af) (w 0x4942438a9e94b7 0x25cc0a04a6389b6 0x2b2458a49738276 0x36642ae855907d6))) (q (q (w 0x2a7e2af879294cb 0x358a552c39d1649 0x104c0b04ac984ae 0x2b5e29389668827) (w 0x2a1c5ae4add82e6 0x130443a4b0b9a8a 0x110c2c64135826a 0x186410c89568887)) (q (w 0xec42b88c688433 0x2c3e5f38cda8983 0x244258ac3310d49 0x9c69549118342) (w 0x9cc10d83d10132 0x68448881ed186e 0x72c43a80551c2a 0x8144b6894a8133)))) (q (q (q (w 0x13342d7867887a3 0x252e31286969223 0x18e24ecc0f713b1 0x2c96294858907f6) (w 0x112e225837d1b19 0x35325a0c5c71791 0x1a41e64b478ab6 0x2e560898e5296b7)) (q (w 0x18ea5dcc54517e9 0x27de22685c513ee 0x103a4d0c4d71341 0x83452a4be18512) (w 0x125252ac5ef0bee 0x3b41564be794e2 0x211c1ef4bef8522 0x6d40f048478b4a))) (q (q (w 0xc1e18387aa83c3 0x1eea4d6c3fd1359 0x2b641f94bf5803e 0x1a842e447df8fbe) (w 0xc4c13a837495b3 0x30563158674980f 0xd8a24ec49d0565 0x26b444f4c3782e6)) (q (w 0x20dc5db8c589873 0xf1453385f69893 0x311c04c828a94cf 0xf7a04cc1cb0592) (w 0x2f74007428b871e 0x311e0948bdc8593 0x26fa143c289050d 0x1eea4dfc55f1bba))))) (q (q (q (q (w 0x13bc3db4c4d8e02 0x31864f087ba98bf 0x3162632c1911131 0x18641ee882f164a) (w 0x8e6572823898cf 0x18ac2bb81570855 0x2be617b8af898d3 0xb0439c822f1d05)) (q (w 0xeac2524c6b8586 0x30d2252c4df1856 0x30ac0074c6f8aee 0x296c63dca6b18e3) (w 0x354a52dc12b09be 0x33cc4174c8d850a 0x15c02483da991f 0x324609e87a680af))) (q (q (w 0x1ed464bc0350f65 0x12402382ce993b 0x584288816a9943 0x8441524ca38632) (w 0x32a617f8d6b194f 0x1eaa0d4c1a90e8d 0x2b144784747907a 0x8c007483d905e)) (q (w 0x245648a88188047 0x174a562c6830bc5 0x32d62d485a70726 0x32d2622c9611889) (w 0x28b44b24cb58362 0x2592516c7ab05f6 0x174c1cc85a7035e 0x7441dc83ed124e)))) (q (q (q (w 0x1b8c2d985b103fe 0x32cc6f0831a83a3 0x2b9c7018954997f 0x2e0e26e8b8292ab) (w 0x21ee0e9887b175d 0x1ec2664cbb30f91 0x105a665c7a91766 0x106a20bc62b13e6)) (q (w 0x105c4ad441b9cba 0x32d410081ff12be 0x106c665441785be 0x18ac2448608996b) (w 0x6c407189528913 0x16a42e8834b07a2 0x12241f9838b0b4a 0xa5416f89f31c26))) (q (q (w 0x88e11181688913 0xd4c2bf86930c1d 0x32d460e800f0912 0x19ac04e84cc8913) (w 0x28cc1f685e31886 0xa542438b390c12 0x134c18f8a4d001e 0x184c5d2848909ba)) (q (w 0x181c25e82ca813b 0x122670983d10696 0x25c43e78bb31015 0x3240df877f0cd7) (w 0x2a64629824d0736 0x2e9427084890bc6 0x23dc0c7861306a6 0x16942e8857f07da)))))) (q (q (q (q (q (w 0xe542d481a7004a 0x6fe16f87ab013a 0x1eec3bd82fb1c4d 0x16a40d3877f0cd6) (w 0x122c27682df0f56 0x16942e88a9907a2 0xee42db81cf072a 0x6fc1f7800907da)) (q (w 0x936309809d0016 0x2aac126804f0191 0x6fc1dc85b7039e 0x23dc2d481a7004a) (w 0x15fc1f6818f072a 0x6fe04e800906a6 0x93600484c71749 0x322335c43308d1))) (q (q (w 0x15fc5d2866b049a 0x1ecc17d8c5c8193 0x249c497837b0f76 0x27416f87ab037e) (w 0x9362938a2c837f 0x1f1c4a9c26312e1 0x1eec0d6824d0f3a 0x13d427489ef0df6)) (q (w 0x1eac309809d037e 0x13745f5409d85be 0xe4437d80250f6a 0x6b616f809d0026) (w 0xb7c0dfc0130f69 0x2740d6800f1706 0x4d443f41ad983a 0x72c30988750836)))) (q (q (q (w 0x9362d7887e826b 0x1c2c20dcc5b115d 0x182406484bd0efe 0x27b432082790193) (w 0x2884013802d0b4e 0x13e418f860f06a6 0x3254005857f0c26 0xb604e813505be)) (q (w 0x313c0128aab0191 0x16942d485cf0c82 0x10f464a8aa7005a 0x16dc54c81cf07da) (w 0x184c30784f9049a 0x2741a98ba50afe 0x2012012c2df026a 0x2d3a016ca1b1766))) (q (q (w 0x12244f685cf043a 0x4d4016802510e6 0xb7c04e8013035a 0x138451540258f5a) (w 0x1eb404e80250c26 0x4d46648804804b 0x257c428800e805b 0x7fc4b286410c8a)) (q (w 0xc7c23f88410bc6 0x243c09a84d312d2 0x4c01640c985be 0x322016c2df013a) (w 0xa9c487802d152a 0x1eb404e8ba5004a 0xa542438608804b 0x1eba016c31f1442))))) (q (q (q (q (w 0x105c0074025804a 0x29641f68baf125e 0x183c3418689158a 0x16dc43d83b8813b) (w 0x2740e785e10496 0x27630984d3121e 0x1034064c9630b51 0x2a6c4b2893304fe)) (q (w 0x1eac307868903fe 0x276a0d6cba505be 0x37606e82cb06d6 0xa5430480e301ce) (w 0x15fc27c8391001e 0x4dc30786890c26 0x56411140e3974a 0x30346a785a70016))) (q (q (w 0x38c5df802d1466 0x249c2aa820112b6 0xfb41f88baf1266 0x2740d68ac514b2) (w 0x1a245d2857f05be 0x943d6860f0d06 0x38e4e68098805b 0x372073c81b0f21)) (q (w 0x39c2458a2f0a32 0x24cc100895b0c12 0x2a6c56283ed07e2 0x274341857f05be) (w 0x183c3448ba501c6 0x1bec1cd8aea81bb 0x1e7c00786990722 0xb7c48d8c1d0f4e)))) (q (q (q (w 0xfb4004894c835b 0x16a449382210362 0x33745a8421d8b4a 0x16dc163814902da) (w 0x9c49981ff14b2 0x2e9416f83950062 0x38c30786830d12 0xfb43b085e28063)) (q (w 0x8740188a3311be 0x15fc16f81ad09f2 0x38c04e86830c26 0x183c34487bb174a) (w 0x2a9a018c0dd052a 0x9342db8a99087a 0xb406e87b30062 0x183c34180e3013a))) (q (q (w 0x1eb45d280250c26 0x183c34687b6804b 0x184c26c87b6805b 0x206204ec0250063) (w 0x1eca06ec0130d0e 0x13bc10e837b1192 0x184c3db82df09ca 0x38c34087b681c7)) (q (w 0x1ed43d68025013a 0x1d440c40e3813a 0x6b627982a70f66 0x5a4313862902b1) (w 0xe642a58a790016 0x2a2c1788cb91a9e 0x5a6407837b181a 0x16fc0b488850b51))))))) (q (q (q (q (q (w 0x1394277880500e6 0x1f243cf881904c6 0x6b400980dd0ff2 0x1eac04e861301c6) (w 0x1eb4012802d05be 0x9627287b68027 0x4d404c8c1d047d 0x57a009c7ad0026)) (q (w 0x1f4c00740999692 0x11942cf409d97b6 0x38e17e86f081bb 0xb2209ac185151d) (w 0x74c4674169949a 0x20a20d6c169001e 0x5340a98b990246 0x88e03a8b9e843b))) (q (q (w 0x91c0248b6d07c1 0x4c15a85b716ba 0x30b401386ac847f 0x91e307831b1966) (w 0x92e14880f50561 0x9360a589d91d15 0x16a41c98a030939 0x2b220d2c1a50b4e)) (q (w 0x5cc53286f1065a 0xbf412f836284f3 0xca451142c782e6 0x4c163817304f2) (w 0x1ef43d788c10f76 0x32fa13cc7bd18fe 0xe8425c42c79392 0x14842c4411b8236)))) (q (q (q (w 0x16d451c83e08593 0x28343c842df87be 0x8ec2f586a88637 0x1ef430c86390c1e) (w 0x1ed418d852718fe 0x183a11dc9e10f76 0x8ec30a87a10d1a 0xbec41d80128477)) (q (w 0xb1c309436b8f56 0xc6c246836b072b 0x269c3cc436b8c66 0xdae11d87b706d6) (w 0x1d450989a71031 0xc6c246836b0f76 0x105e4c6831a86d7 0xc6c319848d058d))) (q (q (w 0xdac30984170f56 0xc6c626823b0f5e 0xdae34e8b528477 0x15dc1e482e517f5) (w 0x105e6fd895885cb 0xb1211dc0e70475 0x3722143c2c1050e 0xe941e344898502)) (q (w 0x127638b8b66878f 0x12f63c889a70f6d 0x2d9a272c2ff16c1 0xe0224ec49d024a) (w 0xe0652880cf0ba2 0x285a277c1ab138d 0x3e418a8cd91502 0x1eba07cc17d11ba))))) (q (q (q (q (w 0x31f43de451998c2 0x2e9430785d50d06 0x14643d784bd140e 0x12045c745198f22) (w 0x18cc1538a328aab 0x177c49c86628b5f 0x174649185a88b6b 0x1eaa2f5ca871539)) (q (w 0x204c1b142ad855a 0x5ec1c04615944a 0x8ec3d582fb0c2a 0x23dc0c7851906a6) (w 0xe0625e857f07da 0x1a4c24584ef0b69 0xfbc1c0860f054e 0x340048a870b5e))) (q (q (w 0x4c15a8b1f190e 0x14641a9857f0476 0x12f45d287910c66 0x1eea153c7911036) (w 0x25921c0c2a71182 0x368c40243ed9676 0x8ec3dd8a1b00ea 0x2e942ea8519054e)) (q (w 0x39c18d848d097a 0xfcc740869281cf 0x2e94306823f0872 0xd4c25e857f0476) (w 0xe0407384f50a32 0x28941b040e78f22 0x19ac02888ed04c6 0x1eec50d8a9918a6)))) (q (w 0x27ec585861309da 0x8ec2bf82b5163e 0xe043de832f054e 0xfc43c885190026) (w 0x12f45d280e707de 0x28c7911036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,3173083187703512612868),(9,2039862),(13,66527433515093),(15,139102516093015),(16,66498889919009148279898245),(17,81923415285894),(18,136903762026592),(20,139103321989303),(22,16711688288),(23,98417364869254),(24,16711868512),(25,8302007727800624390277),(26,123703179010133),(39,13825794191),(40,2039832),(43,7969930299079092658311),(46,468414498118705159),(58,16979255381),(67,92918531629193),(76,38386973868998526354497568),(78,990910679573143686),(79,77380661294731186580938902),(80,3837138962656239214599),(84,1139516821348810801),(87,123708816695429),(90,1216014784571498502),(98,66801010715975157009186952),(99,62871743399174749788635270),(100,13153771570),(108,8993669139),(110,77379554481080115515359377),(111,85222285688964),(112,8322211925),(113,15089999637986056552494),(114,100067639189659),(116,968374535534575763),(120,12617949331),(124,972895729965506713),(128,968389382095954073),(132,9408852905719624179910),(133,68725584355413),(141,423386198628032519),(142,3557064723),(143,84023517582450822507331602),(153,47830903496723),(154,140202833617079),(161,77077064708699684179427460),(171,1126021967399051411),(173,9445872500154771898583),(174,4361238031037185552546585131614233),(175,1819524072808554528),(180,7969961829223413989508),(199,1679501),(205,869295345343234198),(210,1135026417404649641),(212,846776247359053957),(214,7969961814377792422020),(219,69827377356839),(223,139102583685272),(224,9372081034555299676359),(225,572025876515373109),(232,76171108249787605666152616),(239,217707194990636),(240,3837170492802037260324),(247,1013431976379195590),(252,1787976884513071108),(253,1135017065582633065),(254,220455974060076),(265,7859249834636835233928),(267,860288146155643045),(268,38388006873149258003284014),(270,7969817686545534189713),(273,6510272597),(274,16913375373),(276,119860794826897),(278,626473225859164144200652922913),(280,747667363440812094),(284,38387453335714109019439118),(286,1139534415212847257),(289,77380587521266242058567884),(290,47832446869511),(291,9187446939188897161385),(292,7047444454062500708488),(293,959370086870974611),(294,65287897906426778783727761),(297,1819489987813892140),(300,119686017586325442493947928),(304,436884902143926289),(306,468396903651024913),(316,1121465582958075929),(317,9445746393866841956377),(318,1144019871287615632),(321,4362559541),(323,2287643987311497232388),(325,65289927318518905378889864),(334,4575224926977527521353),(340,16980287540),(342,103366039601204),(348,117108257234996),(355,1135026417337540777),(356,563003286044237904),(363,4575224926977527496773),(364,27203708975713413387976720),(365,112713432350856),(366,97926828689898649003040838),(367,8043753304171084038280),(368,8117549265121833009292),(369,4464440867097980248089),(370,9408979025201492320443),(372,117110136258694),(373,968391031027835033),(374,14094393499),(384,2361457992901419450412),(386,4575067281746565644332),(387,106115422822452),(389,12282372271),(390,12685058222),(391,10133643272),(392,990910679573217433),(395,1067465274826399925),(399,14429905031),(400,1153060604975915181),(402,900819989153259574),(412,106115690905654),(413,4648867771589467684908),(414,1148540514956067020),(415,13422764137),(416,57179973722149),(417,140200686117036),(420,51682885181459),(421,140200551833772),(424,38387490274247046858850308),(434,1153027619761160337),(435,391843407708094489),(436,17047077030),(437,3173191300482848571396),(438,572010484828921881),(443,109959283662933),(449,8302034753247350694033),(455,968391031363510455),(458,1135044009523585193),(468,17114456265),(471,77379554463065167384551569),(473,8302007728900203028615),(474,8191322758108934250504),(478,1315084628981489668),(479,468425493705203782),(483,6612323048313472869391211394301958),(484,139102919516338),(487,123709488275508),(488,1148533365982740652),(494,572025875844210733),(501,224306412503116),(502,9372022479511591747752),(512,4021822604766240997454),(513,11342749748),(514,118211794960436),(519,10846933240811196956678),(521,8154384221868064456852),(523,891782549570248757),(525,860271098221568048),(530,69824827482185),(532,2576175533691123951939648359972910),(533,968384434159108228),(534,161084493905996),(539,986407080080089235),(541,69825297096763),(545,436900846203641888),(548,436900846203306001),(549,31435650361178962618818585),(557,123709689569481),(558,571992890830880815),(560,563017030140862524),(566,136352864993385),(567,7969930299079226704006),(573,215426654924434048146781577222),(574,14351972260597132320786),(577,120960574890131),(580,2398355985748178935849),(589,968374536339767428),(590,999917878961709188),(593,8043753310768959438996),(594,7933036810931673440388),(598,106115154411670),(599,43985364394001),(608,1013428127551381657),(611,16040190086),(626,309503447969474753250602401796),(632,68725852823612),(635,116556353568855),(637,1153061709319610556),(638,140204712927454),(639,563017027993190445),(644,50583239622709),(647,1787969185918369801),(648,121508518387858),(649,76775054659769705311027350),(650,9445881502405955821775),(663,9445872500154369122497),(665,17531453724441157293981700),(669,107760528662581),(671,139104060399804),(676,4685756755037546512428),(678,139103053717710),(682,120411020501140),(693,4649007398023202455628),(695,77380661308244735987122336),(701,123160269340877),(714,314463066919297108472376967212),(720,3186787),(721,139646366089276),(726,436895898267099168),(740,119688342020209862838272041),(741,4575283464424686731308),(744,1679524),(756,7315431461),(757,118761216090247),(761,3984965138266129244168),(776,139104932864215),(785,4575224925327924543566),(791,120410953179314),(794,240188478282967626896837632025),(795,563009883046584356),(801,1157564209300938900),(804,35737685041184),(823,4686036001855420047430),(824,1153061709319880926),(825,140204712779969),(832,17114800353),(845,213856219611140),(846,216055242866692),(847,436900846270685201),(848,218254266122244),(849,68725651243061),(850,213858904293420),(851,222652312633348),(853,224851335888900),(856,3318025),(857,9335178458384990478353),(858,35737819324461),(859,3318031),(861,3252503),(862,4575283472122610548780),(863,123705863905296),(864,3350807),(865,3318043),(866,25692699257127271980384260),(870,2361467000100808409132),(871,3318049),(872,3350817),(874,3219749),(875,3252517),(877,3350821),(878,3186983),(879,69825498570814),(880,3252519),(881,130854098944168),(882,3350823),(883,216057927548972),(884,213861052039244),(885,68726725247061),(886,216060075294796),(887,222105241501740),(888,224854020571180),(891,9150598488138068787264),(892,572010484828979255),(893,13490225285),(894,3350845),(895,109957673107488),(896,16980295765),(897,17114521807),(898,4648863265240792809516),(899,544996035299770441),(900,3350847),(901,104465886970006),(903,3219781),(904,3252549),(905,2662693),(906,3318085),(907,968358042658816132),(908,3187015),(909,3173168776439746789401),(910,3252551),(911,3318087),(913,222657145061452),(914,14647120165776485146642),(915,217709342736460),(916,14757823148216879308818),(917,3252323),(918,3342435),(919,29017540449518823783596048),(920,3318097),(921,3219555),(922,3309667),(923,123314270960358154520010800),(924,33539064520726),(925,12953329760),(926,15100813376),(928,3318109),(930,4649011904371877331020),(931,106114818711604),(932,3318111),(933,139096341798996),(935,3187055),(936,79169199546393),(937,105562780147734),(938,2213848004917117108228),(939,2213848004917117394950),(940,1819489987746766880),(941,140202833862860),(942,140204712886465),(943,47832917008403),(945,99517144924307),(946,16979533911),(947,900812294114713622),(948,9408965508355497320620),(949,633902378470167533840254664852),(951,123709622493304),(952,14647138180724011745284),(953,35738288914449),(954,40134322102289),(955,76473708738658527365038268),(956,15973408937),(960,562979093835259945),(963,139103322153047),(969,69827377741871),(970,9408852906269715611783),(991,314456416978594864539795243012),(992,77379554481080116186448017),(997,139102718173331),(998,7121222419309793493125),(1000,9445746393866841956512),(1001,120960776315027),(1002,139100905013300),(1003,15053106167432971141196),(1004,990895282383364229),(1005,9408852905719489896601),(1006,4575211414528975290444),(1007,8302007728900404772999),(1008,35737819275296),(1009,1013428127752904905),(1015,3394583758416938008601),(1028,972895730300821651),(1038,1013427024415604872),(1045,104465887043734),(1046,3542202751401538994252),(1047,69827377741886),(1048,68010194893611054184792209),(1049,779213455983067284),(1050,68725181620297),(1051,69825297276990),(1052,110511187443849),(1053,4026982453),(1054,58337164770965571198763100),(1055,1148557009979424961),(1056,118761685926095),(1057,2576009637332894140240437096529924),(1058,47832447057945),(1059,8043753308569332121736),(1060,1153061708313116883),(1061,4685968426419525967894),(1062,51682885394454),(1063,117107988676740),(1065,34088551882774),(1066,1153061709319864540),(1067,6174728277),(1068,1062966073983828165),(1069,1013428127551529110),(1070,1148557009912430812),(1071,17114194086),(1072,1013430326977274009),(1073,139103322095809),(1074,3542202753600629358668),(1075,106113677860960),(1076,472931482903063828590546460678),(1077,1315075283132653581),(1078,77077323035185857238147225),(1079,7969961814378463568007),(1080,116011228913830),(1083,7083937073459135692840),(1084,972895731106521238),(1086,9445872513898734166197),(1088,66526292647977),(1089,1013428127148482695),(1091,240186664783530690872353038340),(1092,10805780544),(1093,140204712763580),(1094,99517480640660),(1095,10268876852),(1096,3172948079714691497988),(1097,106115355779241),(1098,30239925592079),(1099,972894631259349140),(1100,3691421732),(1101,391835709717291015),(1102,1139528367697477686),(1103,3320765255823988736044),(1104,1013428677709602964),(1105,139100368715908),(1106,824241199409233973),(1107,990910129817165977),(1108,7896071221203576725568),(1109,495453137709432877),(1110,572010484829003831),(1112,84122639433780),(1113,1764713253186938012756388855562244),(1114,14832804046),(1115,972890232944377992),(1116,105015844151461),(1117,972894631259349139),(1118,100617327526020),(1119,1148557008301686958),(1121,16980025491),(1122,391843407506776071),(1123,1153060607593250925),(1125,8117549285463603429509),(1126,1315080231606091780),(1128,9335052421375286984858),(1129,16980353230),(1130,5704810547),(1131,468412297619251205),(1132,10773137254018569101316),(1133,118207768879236),(1134,972883634532065416),(1135,100615582834820),(1136,57179503927313),(1137,119861063303365),(1138,1013430876733325513),(1139,972894631594893460),(1140,117108257235078),(1141,571992890495279136),(1143,1343597),(1144,69827377725500),(1145,16913146052),(1146,1712333),(1148,571992890495336480),(1149,1139529467276443853),(1150,8117549295912521187534),(1151,571992890495352870),(1152,84122639843460),(1153,10268876934),(1154,4686035998007666155573),(1155,972865490711019653),(1156,68725651284021),(1157,14295834788),(1158,562985691710398512),(1160,631424986090592612630371033238),(1161,905329640121639065),(1162,1139533865389334624),(1163,4685909891719199383577),(1164,572008834085085222),(1166,1013432526134952140),(1167,562985691106353193),(1168,69827377619015),(1170,3320792278522472734724),(1171,16913105092),(1172,69827377635407),(1173,139100905971886),(1174,4649079449018291306540),(1176,32989040255012),(1178,727940177163600655280634904581),(1179,892997),(1181,16980222116),(1182,139102315307155),(1183,140204578824364),(1184,34088551882790),(1185,106115020243117),(1186,16980091054),(1187,360328106927792153),(1188,12147925126),(1189,9482775009797043126464),(1191,3320765255824928448516),(1192,8117526762517664243845),(1193,4612122903328927850521),(1194,14905541204447678767136),(1195,69827377856604),(1196,571992890495377446),(1198,900811739527299112),(1200,139104127500494),(1202,129754453082280),(1203,53332488560672),(1205,4612122903329531928601),(1206,140204578291884),(1207,562985691106377760),(1209,1842020079102066713),(1210,9224371956932157210771),(1211,436889300727308296),(1212,436889300727308313),(1213,100061396803607),(1214,69825095983126),(1215,30240126844950),(1216,68727664549933),(1217,53332622778400),(1218,328789163828887577),(1219,572025876515356727),(1220,4649079440771954163756),(1221,68723839262773),(1222,563003285440045109),(1223,50583239565348),(1224,140202699579596),(1225,13221199957),(1226,68725651431484),(1227,90168342839381),(1228,4685909879623900274713),(1229,99517749108884),(1230,3579060193706555678737),(1231,391851654649405465),(1232,68010268689594547875405984),(1233,554659404659050867546205044872),(1234,123709756711113),(1236,29140413915141),(1237,10133700633),(1238,68727664648261),(1239,4462657519994195737160312458649670),(1240,7969817686545534091396),(1241,51682885427219),(1242,571987392802971689),(1243,999917328266371222),(1244,102266125492391),(1245,972895731307700359),(1246,116561655660693),(1247,314474552489423269086462836808),(1248,8254881845),(1249,436899746289295385),(1250,563000536661000252),(1251,13758734500),(1253,139102650851475),(1255,8302034751048126169248),(1256,76776087659415187662225576),(1257,572010484829126688),(1258,46733808017444),(1259,40134926139417),(1262,436889300391763993),(1263,1623493642813708484612),(1264,16980582593),(1265,105559626096665),(1266,109960827248721),(1267,1139548159443697837),(1268,8302034751047589240992),(1269,554659404659050863697914347656),(1272,69825297104947),(1273,17114800335),(1274,14351814601070975533060),(1275,37783433336927844183842849),(1276,972895731307806868),(1278,328793011515498503),(1279,307042076292124062644452106281),(1280,38388006895683750760710169),(1281,138554371571901),(1282,1499188),(1284,117651435364375),(1285,53332622934089),(1287,136903762026582),(1288,6174711827),(1289,1139528367697231896),(1290,999917878962200726),(1292,14295531653),(1294,68727664451629),(1295,16711868629),(1298,79171347292193),(1299,68725986992210),(1300,436884902009708561),(1301,16980295892),(1304,8265118742703144231064),(1305,1135023668021756036),(1306,3837251556495415623705),(1307,136904298913985),(1309,468414498118770705),(1310,77379554463064067738771616),(1311,9445872497404247711913),(1312,106115691372716),(1313,140203773083820),(1314,1013428677844287695),(1315,3837283098737250934825),(1316,123709756727497),(1317,972895730301067411),(1318,118209782145156),(1319,77077322904563873509220500),(1321,12953559214),(1322,272378243665860954894954201104),(1323,414377900197355526),(1325,968384433085481113),(1326,69826370822199),(1327,7933059328923166031904),(1328,69827377872990),(1329,1148541614467260563),(1330,1837537373954170912),(1331,6124787450818182283312),(1332,100617260679191),(1333,972865490711134341),(1334,139100368961689),(1335,468414497984487432),(1336,3136320334185749331972),(1337,68727731888181),(1338,123709353918617),(1339,104465887019183),(1341,468427692459982856),(1342,1148524020133937318),(1343,1013431976379195542),(1344,103366240837765),(1345,1148541614467752086),(1346,35736879570961),(1347,1122439),(1348,9445872482560035258516),(1349,46733808074805),(1350,35738154639377),(1352,76171071383292465218822266),(1353,9408852906269715513494),(1355,19647295310230786880356356),(1356,17047339206),(1359,572025878663061551),(1360,824249999797502003),(1361,9445602263833949544608),(1362,3837359664329499680776),(1364,76472675504764283819761758),(1366,6494006103054195196039),(1367,900799095143538729),(1368,8302025743299115630788),(1369,563003286044188752),(1370,1315081331319046148),(1371,69827377872958),(1372,9445881522749269876959),(1373,37782953658532082641051652),(1374,963869838073323654),(1375,752158315597078564),(1376,106115355779217),(1377,1787959290313760772),(1379,69825498669118),(1381,257510570782376071020819980296),(1382,35738154770464),(1383,34088551653395),(1384,436899747497435209),(1385,53332421550148),(1386,1139534415213011140),(1387,563003285440110624),(1388,2576088872447580480642132840857604),(1389,4575080794195117850668),(1390,4612122914325386502169),(1391,1148557009912176828),(1392,9408812373322977894601),(1393,7674750867053080780933),(1394,69822679752751),(1395,571992889958408224),(1396,7674750854956036792453),(1398,131407545172048),(1399,53332018831392),(1400,328785314934104086),(1401,12953329680),(1402,4648867771589669011500),(1403,990910129817329812),(1404,68725651234869),(1405,69827176046639),(1406,69825296998447),(1407,1148557009039663292),(1408,572025879132758064),(1409,122060220833993),(1410,139101375733933),(1411,1139542110049312935),(1412,30239858483222),(1414,22542136057861),(1415,68010194893609953733582981),(1416,14430052518),(1417,9372080965826292457557),(1418,14352138882237063446572),(1419,69825297129531),(1420,15973671113),(1421,990910129817288852),(1422,103908211408928),(1424,572024229395554336),(1425,572025876515348512),(1426,563017030140936269),(1427,247720521641435143),(1428,118211795820694),(1429,563003284903239712),(1430,990910129817288885),(1431,7674566190327676338225),(1432,69826370846779),(1433,727940177163578140033491959817),(1434,68725651497020),(1435,562985691710398505),(1438,68725584339012),(1439,1139540462862188716),(1440,562993938785738793),(1441,59927746158624),(1442,972895730972303496),(1443,314474552932176656450661597230),(1444,1824027674583752780),(1445,1783495277937418316),(1446,138544975421525),(1450,972894630655205523),(1451,9297978721614351212598),(1452,981902929958609095),(1453,3837283095438514397189),(1455,972891882211819653),(1457,65289669010057028514799751),(1458,8191327264457543311495),(1460,8117490733720645304465),(1461,14631403599),(1463,936859236566179975),(1464,1148538315999994054),(1465,563017030878896181),(1466,4464440855001540362265),(1467,8302034749398523125920),(1468,38083524775852071021019158),(1469,97926828689894800309157892),(1470,436900845800595473),(1471,1013428677710069913),(1472,1013430327178879126),(1474,9335065917328211574932),(1475,4685968442362645880865),(1476,68724107780149),(1477,6382978816356022435886),(1478,8191327264458147291289),(1480,1148557009173881022),(1481,7969961822626344386713),(1482,40135865606151),(1483,11006746693),(1484,972865490711117959),(1485,9335065917328211648672),(1486,990910679572979859),(1488,968391031363133587),(1489,16980287669),(1490,16712056929),(1491,720660063086321797),(1492,972895731307823254),(1493,1013428677710028948),(1494,139098422173749),(1496,140204712829121),(1497,1121449638428680233),(1498,314474553005945612848089907244),(1499,69825297277007),(1500,8302034751048126169233),(1501,38387453493360987906490416),(1502,120960709206217),(1504,633893310382759229058416877628),(1505,12148162693),(1506,1144045711421718729),(1507,468414497984552977),(1508,486432745120440361),(1509,563003285842878496),(1510,6376087637),(1511,77378373745324965554774164),(1512,990910679573217413),(1513,98531291608713162979352644),(1514,887312492832915590),(1515,53330676228118),(1516,572010485164662857),(1517,990910679573143685),(1518,972895731106103431),(1519,8302025743298712903840),(1520,10846933235312430833670),(1521,118209782268051),(1522,7933005268139210096788),(1523,3136297815087563980804),(1524,14295408774),(1526,1013431426824708302),(1527,103366240968851),(1528,2140029502325107499012),(1529,1153061709319749852),(1530,117106310848599),(1531,972895731106570390),(1532,1153060607593390268),(1534,972894631594926228),(1535,1148536666665402575),(1536,4686035998007800373303),(1537,549493036112338997),(1538,4685909879623900274705),(1539,77378373754332165681971345),(1540,139102651064473),(1541,66498963782546636447826065),(1543,16979959977),(1544,30240126607365),(1545,117111478493331),(1546,1153061707239350462),(1547,1139534415481462938),(1548,247727118711201797),(1549,571992890830938160),(1550,13490380935),(1551,65289669010057028514816133),(1552,571992890495352854),(1553,571992890495377430),(1554,495453138514878481),(1555,999919528296767623),(1556,495453138984640553),(1557,118210990121107),(1559,534855084371945943980223701127),(1560,990898033041555609),(1561,824256599484973119),(1562,999919528296767638),(1563,436884902009765913),(1564,309521885379608566890307633196),(1565,77077249140102827827576982),(1566,130299107868720),(1567,9408708775686329204896),(1568,1148524020133838998),(1570,139102852391118),(1571,972895731106128007),(1572,38386863166019934989246508),(1573,4685909891720541560857),(1574,14362312789),(1576,423386197419933718),(1577,139654017433777),(1578,139100369002632),(1579,1837528577726980174),(1580,38386715538020300621275180),(1581,83569393803297),(1583,136903761928288),(1585,423386197889835033),(1586,11073413173),(1587,314474552489441285133971152949),(1588,77077138554231571474866308),(1589,37479061866044756433608726),(1590,563000534513369133),(1591,1148538315999994006),(1592,968384431072002180),(1593,53332622712849),(1594,53329065615377),(1595,16980025517),(1596,118211795820692),(1597,65289927264453166841905286),(1598,572025879535558743),(1599,17114800321),(1600,999917328870719511),(1601,4575260957424149569584),(1602,959382182840967316),(1604,869299194305052817),(1605,6235720156976914792583),(1606,549493036447866899),(1607,314474552120425323471982411820),(1608,1143997876691714056),(1609,1324092927747874822),(1610,76472380428956835377381508),(1611,123709286195287),(1612,9445746396616225054880),(1613,12839492372788973043793),(1614,123709421158521),(1615,747667363440812054),(1616,104465886683271),(1617,58337533764411984031400076),(1618,1139534415213011092),(1619,59927410679853),(1620,69827377405997),(1621,1837521980522930254),(1622,224308560019506),(1623,38388006895679902000422967),(1624,217707195015209),(1627,140754468692149),(1628,1153060606586691772),(1629,40134926082070),(1630,391853303446970393),(1632,47833453633555),(1633,33539064520742),(1634,47832447000584),(1635,4501410923036805791794),(1638,1148538315932745878),(1639,47832447107091),(1640,563017029469773901),(1642,3837305613436785328133),(1643,88255421988844984502124548),(1644,7969961813278951940243),(1645,8301994206003068993669),(1646,139652338819167),(1648,9408852905719624155286),(1649,53332421533776),(1650,57179973738535),(1651,1139534415213011077),(1652,37480759160173565156376652),(1653,999917878961578119),(1657,38386900045993434027507756),(1658,4027015221),(1659,123709689569425),(1660,53332622811168),(1661,53330676531217),(1663,1697280620208058318852),(1666,1144037465621504206),(1669,495453140125556784),(1670,495449290224042025),(1671,14905261978522136944672),(1672,3837359664329499680836),(1673,140204712665279),(1674,999917878961954963),(1677,96768366002309),(1680,67103352950413652806238343),(1681,968389931113570457),(1682,999917329071923353),(1686,314474552341826793549437788213),(1687,572024230133956687),(1689,14429765767),(1690,14429790343),(1691,1783478785128718412),(1695,15972491303),(1697,15973531687),(1698,963883583378350217),(1700,968374537145335961),(1702,4612176960270029504558),(1706,218261246066738),(1707,720660063086248069),(1709,7969961814378463568008),(1711,18438258778623220931403782),(1712,1842007985816510510),(1713,436884902143983641),(1714,3837161484502867968005),(1715,68726725238869),(1717,69827377856572),(1718,162179173105668),(1719,572010485164728393),(1720,972894630453649558),(1721,486445939528638512),(1722,14160724053),(1723,14647043587536429703177),(1724,17531453733450004876681220),(1726,68723436593188),(1727,1787976336301154310),(1728,314465485176787228646323568644),(1730,3837359658831538552840),(1731,1787959290783539204),(1732,8389091381),(1733,572014332650053680),(1734,3837283095438514528281),(1736,3837206520499544596488),(1738,35738289143849),(1739,68726725271643),(1741,68726724976693),(1742,1153061708313116735),(1744,68723839320109),(1746,495453138984509485),(1747,60480119504941),(1751,2140029502325107515398),(1752,1148557008100139191),(1753,563017031013433421),(1756,468414496575381521),(1758,4685909891720541642777),(1760,572025878663061566),(1761,468418345939894319),(1763,7969952790685863182469),(1765,468418345805676589),(1766,999917328065257622),(1767,47831507476487),(1768,57180980633648),(1769,1148524020133937302),(1772,441403896880578610),(1777,1567320846489067599),(1779,69827176153135),(1780,35737685041193),(1782,15101305038),(1791,67623992074276),(1793,1819489987679658030),(1794,15053115172981817532478),(1795,486445939729899561),(1796,572024230267854903),(1801,17114259631),(1803,2400355),(1804,1783494178157273166),(1805,2140065532221906542598),(1806,572024227046481959),(1807,69825297104943),(1808,1139532215182164040),(1809,69825297080375),(1812,222855504012178968679329153063),(1813,139103322218702),(1815,15101304956),(1816,30240126869509),(1819,1148557007965921332),(1820,572024227247915055),(1821,110621361560691084022628393),(1822,869299194304921649),(1823,10805780496),(1825,1819524076835184693),(1826,572016533283807279),(1827,436896996973273113),(1829,31435022969197578850189316),(1830,59380607868976),(1831,68726725025845),(1832,53332488167441),(1834,9408915955563980447878),(1836,819724955532304406),(1837,1933349),(1840,382838957232398341),(1844,139101174472756),(1845,37782363340203724858834988),(1846,311980235037594166445973274646),(1847,20937105661722705870220209271324483606),(1850,495453140125351953),(1851,10773191302162571132932),(1855,122608030015634),(1856,16980222153),(1857,4575080794195117850661),(1859,3837251556495415623687),(1860,1076464776828543126),(1863,15973621967),(1864,13490364549),(1871,140204712665277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2603198 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e2c685050fb9 0xb7a11dc45b16bd 0x37211fc04700a6 0x60c3e040dd8306) (w 0x18c410186e2854f 0xa441f786090382 0xad44e8800f1466 0x266440341c18026)) (q (w 0x4c02887f50f8a 0xc6e30f886485bf 0x1fe21c0ce090025 0x1eba245c7f700ea) (w 0x18640e885d50702 0x1a1c3de87bb058e 0xad427c860f0d02 0x1eac02881370026))) (q (q (w 0x317c30941d18c26 0x19c20e8c03103a2 0x742163c5dd0af2 0x184a012c613004a) (w 0xaca0d2c7ab034a 0x26f42e885a71406 0x12ec1db81c1035e 0xb401241c193a2)) (q (w 0xad40e084f8804b 0x184c02881370026 0x1a2463f80250afe 0x283c0e0c7ab0c1e) (w 0x7461dd861303ae 0x184c3e484d30381 0xe520e8c1d10776 0x27840d287ab13c2)))) (q (q (q (w 0xdb43de41a583a2 0x14401281a518fe 0x156416441a58026 0x9e4329869283a3) (w 0x13e45d181a50c1e 0x15fc02881370952 0x1eac30983bb004a 0x5cc31a89668593)) (q (w 0x2ecc3e3832f0dbe 0xe06012801300a2 0x945d285d51a19 0x2e8c1c087ae872b) (w 0x2d221c0c1a50f56 0x29742f786ef0b8a 0x175412a825d14c2 0x11442df8ba5072a))) (q (q (w 0x69400987c30ffe 0x945d98395804a 0x134c56b87c6897b 0x5cc25e87c90f9e) (w 0x943098381072a 0xfca1c0c0510592 0xb1c1918cb715be 0x1f1c56e87cf0cf6)) (q (w 0x184c3d587c909a6 0x945d98051004a 0x1ebc1c087bd0592 0x34d427c42c9834a) (w 0x228a1c0c1071292 0x7cc6a28693076e 0x17842ef8d1b0b6e 0xe0444681c70482))))) (q (q (q (q (w 0x184c0288137174a 0x6941dd80250afe 0x69616487ab0c1e 0x391c3de8c7f0f5d) (w 0xdb40098051004a 0xb260098051004a 0x20121c0c5d71a99 0x361a1cac4e909a6)) (q (w 0x13743e444bd961a 0x24dc6b344ef8f8a 0x170c4c985a489f3 0x18e42fd8a268a33) (w 0x203a28cc0250a32 0xe561ca880309ba 0xb241ca85270a31 0xb260d280250c26))) (q (q (w 0x2b7c1cac2e507e5 0x27cc2ef892b040a 0x70463b82df0f7a 0x942bf87ab174a) (w 0x694164848d0f76 0x1eac123861309ba 0x70630984dd091a 0x1fe40b988eb09dd)) (q (w 0x1eec03a81c113c2 0x184c01281a50592 0x3152123c01300a2 0x33ec3c48247012a) (w 0x201433d87bd065e 0x1eac4f087f90026 0x69416487bb00ea 0x9630780250382)))) (q (q (q (w 0x184c01284e90f65 0x1ec2012c1a50f62 0x14409b81bf09ba 0x6fa0d2c0250536) (w 0x4dc01281bf8536 0x21642d241c180a2 0x173c4dc85b6848f 0x23441238c95097e)) (q (w 0x134c0d283bb07de 0x2c07286070382 0xad4012829b0532 0x5b40a041a58026) (w 0x26e40f9816300b6 0x21741f68c53181e 0x6941f985cd031e 0xad4072829901b6))) (q (q (w 0x14400980250536 0x38243d740db974a 0x278425d86090c2e 0x173442e87bd1532) (w 0x4c06d83c907e6 0x234c0e08ba50baa 0x36e0e084d90f6e 0x1b8c2e683950bc5)) (q (w 0xa6c00982b512ca 0x63e1018201004a 0x2a6425f88d30a35 0x18a424282e505da) (w 0x3a0d2c1c101b6 0xfcc2e881a71396 0x36c0c78d35034a 0x105c3de40db8382)))))) (q (q (q (q (q (w 0x4dc26c8a310026 0x940e084d300a2 0x27843d780db13e6 0x33dc715859e81b7) (w 0x184a0c7c18d075e 0x89c1b440db81b6 0xfca0d2c1b31b5e 0x36c3dd41c196e2)) (q (w 0x5040378af2848f 0x287c3d9429982da 0x125c1bd80c88593 0x149c01280130502) (w 0x1ed401882470592 0x4c1b682788063 0x1eba018c03100a2 0xc401680519316))) (q (q (w 0x166a009c0250026 0x3742b7402588ca 0x36c00987ba805b 0xc62a287d28027) (w 0x342a064c3150f55 0xe5c4fc40db849e 0x111c2ae858881bb 0x9e607d8c84848f)) (q (w 0x30ba164cb091b85 0x2bf42fb42df874e 0x35dc09d42e58bb2 0x13c42b443158282) (w 0xe5630e8c8c86db 0x1eaa1d7c32f1095 0x15742214107820e 0x153c1c984a687db)))) (q (q (q (w 0xa443d5444381f6 0x12e46608d808523 0x2bec2fb44658cde 0x55406b44a78bb2) (w 0x1b0c2b184ab050a 0x77c37787710d42 0x11941e084a71b12 0x10940308619143a)) (q (w 0x2fe41f940d78b76 0x119600d874a82ab 0xd8c5b982091bfd 0x2d02255c2f91686) (w 0x227c21484b988a2 0x26b422683cc8977 0x331c06984b6897f 0xf041e186a108f6))) (q (q (w 0x176425385c91b66 0x18c21286190b82 0x1cb4646447b80d6 0x2f2470383010de2) (w 0x172425d86a1089a 0x170423d8d4d1ad6 0x1ac03184250c32 0x1a9c0698d5488f7)) (q (w 0xf045a086ef03be 0x158c2598793096a 0x18c30c847b08f2 0x1a1428a43c180d6) (w 0x6743d5447b8fb6 0xaae15587aa833b 0x1eaa157c2af0f55 0xac43d543138626))))) (q (q (q (q (w 0xace15987aa8563 0x1eaa081c1030f55 0x3d43d540ed81da 0x3f607e87aa81eb) (w 0x1eaa0d1c1a30f55 0xa3c3d5428d851a 0x6ae0d587aa851f 0x6c20d7c1af0f55)) (q (w 0xc8c3d541b18536 0x12ee46e87aa8647 0x392186c30d0f55 0x2a043d540e58536) (w 0xbae17587aa8537 0x1eaa190c3210f55 0x2a243d544d39256 0x13a655e87aa89bb))) (q (q (w 0x1eaa277c7630f55 0x2cb43d544f19056 0x146658387aa8a2b 0x1eaa2acc9490f55) (w 0x2f3c3d5456997aa 0x167e43e87aa8adf 0x1eaa2d7cbc30f55 0x229c3d545b59862)) (q (w 0x172666c87aa8b7f 0x1eaa2e8ca4f0f55 0x2e143d5460d9736 0x18563b587aa8c1f) (w 0x1eaa314ca6d0f55 0x230c3d540f181e2 0x18d674887aa8c63 0x1eaa320ca3f0f55)))) (q (q (q (w 0x2e743d5464598aa 0xc5e18b87aa8cc7 0x1eaa321c6430f55 0xba43d5466b96aa) (w 0x19c64cd87aa85d3 0x1eaa33dcb050f55 0x301c3d5468390c2 0x92e12587aa8d0f)) (q (w 0x1eaa0d4c1a90f55 0x244c3d5468997de 0x3e607c87aa8d1b 0x2752349c9430f55) (w 0x219200bc017002a 0x186432e882f084e 0xc1e18388928cbb 0x1a6649489210795))) (q (q (w 0x2aea354cac30279 0x398415246ad91ae 0x1b8e2dd88e08d87 0x1d860f28d3f0795) (w 0x35e23b1c1930549 0xccc14082c3136a 0x1dae0cb81931282 0x1dfe33c894b0ced)) (q (w 0x116a3cfc4d71689 0x1e9e2b9859d1492 0x1eae267847f11f9 0xf641f1804b05d1) (w 0x139c45043e38cd6 0x38e17a80e28cd7 0x12961d58c1f0949 0x1f062998e870d4d))))))) (q (q (q (q (q (q (w 0x2b823e1cbdb109d 0x2ea23e2c47f09a2 0x2e8442d47c796c6 0x2ef42a0853507e6) (w 0xf6c67580228f93 0x15c423f838d11ce 0x135c1f9845b16b2 0x1f245de85410a6a)) (q (w 0x1eb401487ae8047 0x1f3e3dd87b70f93 0x1f3a3e9c0290f59 0x2c623e7c331066a) (w 0x80465147dd978a 0x1f6c203886c9027 0xac05944078ae6 0xa8417c8dae9037))) (q (q (w 0x2c8444f48298506 0x212e02f81e69057 0x18a2427c4a7168d 0x11a406348518806) (w 0x28c17083f107de 0x5ec005800901ee 0xc8c44782ac85c3 0x8cc11b894088d3)) (q (w 0x16f412a85f7046f 0x304c41c821290b3 0xe344234213871a 0x304c41c848109d6) (w 0x1fc2109c2790426 0x28243f542799132 0xe3429d44eb92f6 0x211e00f87b48a77)))) (q (q (q (w 0x2992278ca4d09e1 0x11fc5bf485b92e6 0x1a7e229869e90bb 0x14841068b231055) (w 0x5cc71c83630a52 0x186417d88f116e6 0xc740c08950841b 0x8442f8482b8aa2)) (q (w 0x218617c825f053e 0x97c2f8821506b9 0x227c7358b3484bf 0xbec5c48a8a86bb) (w 0x21ce1988e1e90db 0x21d66b585c706b9 0x24c243dc4511565 0x1144383487d8412))) (q (q (w 0x18de31b898e8e0f 0xdec43fc19113a9 0x522442c5a50b4e 0xfca446c0790252) (w 0x3742450c5cd0762 0x295a451c41d1b4a 0x4b426648a7806e 0xdf421648af890e)) (q (w 0x125c00e819908ea 0xc02216c98f0926 0x44c39c82c50376 0x250401f88528377) (w 0x23061be84968603 0xfde24b83f70fdd 0x295a14ec4510539 0x14742a3853716d6))))) (q (q (q (q (w 0x1fbe2e08e868a6f 0x1d2e3da87010e95 0x194430185910989 0x135c12144c58c96) (w 0x6143e842438d16 0x164634585cd0486 0x192e178883b1cd1 0x1a2c1d387d1098a)) (q (w 0x19421d3c59109ae 0xe9c12185470c96 0x14bc515868b0b22 0x61464c43a78d16) (w 0x1dbc262c68b0a86 0x131626284cf108e 0x14be3c8823d0e95 0x131450986110f45))) (q (q (w 0x8f4515452f8a5e 0x1ee2297c4c50a5e 0x13143d945478026 0x4f43018c80898b) (w 0x1df4178806f0c9a 0x166c22f842f0542 0xa043198e2f0ae2 0x1314380868b0a5e)) (q (w 0x6343ba877c898b 0x1ec429784c502da 0x3941e444c5874e 0x1314431452f982e) (w 0x1c04458860e898b 0x1646262823d0316 0x1ed2307c4331d1d 0x3a308c7b30f0e)))) (q (q (q (w 0x133c65c86630fbe 0x180c3088ad519ce 0x1a2c3d985430b3e 0x2912308c4c51cd2) (w 0x1a2c0aa464b8c06 0x167c32584c51cd2 0x192e345815b098a 0x19361488e690559)) (q (w 0x1dea331c1a30565 0x192a3a5c79b11c2 0x164c320464b8a96 0x192c262868b0c1a) (w 0x183651b87b88b27 0x552320c7c10ddd 0x152c2cf86271cd2 0x1d9a0aac68b098a))) (q (q (w 0x117c217874b1902 0xe9c2c881850b36 0x13142a5859f0c06 0x164c3d485c10d16) (w 0x5560aa85710c1a 0x110422f8aaf0bf1 0x11b40c285710b36 0x170c0aa85cd07e6)) (q (w 0x152c2cf86510c4e 0x1a2c51b85930f52 0x5562628e69074e 0x5560aa87010c21) (w 0xe9e19a8e1d1281 0x1efa217ccaf01c1 0x21c3d4445f961a 0x11b60ac8166810f)))))) (q (q (q (q (q (w 0xe0a262c7790f51 0x149c375459189ae 0x167e19781c28b27 0x1252261c4c305a1) (w 0x27d2306ce090bf6 0xec2074611821e 0x1b74308897f027a 0x1fa2207cab50da6)) (q (w 0x1d440f46dd96ae 0x39542db46eb902e 0x263440047018b66 0xeac084474b902e) (w 0x1d9e140840e8213 0x15a2201c4030f51 0x15a615c82eb0192 0x13543b7c1291ae1))) (q (q (w 0x7d43d447798ad2 0x3f40d782b283eb 0x1efe064829a8f0f 0x1edc0c584db02a6) (w 0x1ea23e0c7b501fa 0x32415944ef89de 0x1f04344800e8fa3 0x20432247c18192)) (q (w 0x38dc2088afe8c8b 0x10241ed47df9cd2 0xa3c15543db881a 0x223c54381488813) (w 0x1ed43e088670252 0x218e4478b988f83 0x30400780850f1d 0x93c2c58589107a)))) (q (q (q (w 0x22c629387b28183 0x172443185690182 0x33ac3df800e8183 0x3062e480c10aae) (w 0x1efc00782910e8d 0x133430382ac8ad3 0x23c441e82f10aae 0x155c6e645c99162)) (q (w 0x149c22985890e8e 0x172440b880d0f1e 0x5142b480790096 0x93c06084d5028e) (w 0x6ac1a140c182fa 0x223c064836f0566 0x30612780c102fa 0x3040a3c4df01f1))) (q (q (w 0x31c2060c7c10f6a 0xa4415744538102 0xd743d942af81da 0x15a644787d086bb) (w 0x16c3d481e70322 0x3063d485bd0182 0x12ea0d4c3130351 0xc4e06087b509be)) (q (w 0x1eca06fc12901bd 0x2e5c31f44bb8ef2 0x6bc15982f1138a 0x494094800f0a4e) (w 0x163a2e4c4bb0292 0x1de60b6818713ca 0x223c25d85270b92 0x1f043da80c10626))))) (q (q (q (q (w 0x5ac2e680b28183 0x155c2c4851d0c9e 0x4a40a4804b099a 0x6bc0d589e5001e) (w 0x18a426e86430c0e 0x223c0be863108d2 0x1eec3e087b51cd2 0x3b4326404b8182)) (q (w 0xdbc12482048167 0x2b0414d81a90056 0x18a4446828f001e 0x12c0c3888f08d2) (w 0x1eec0598e690f6a 0xae3da81470182 0x18b417780df0291 0xdbc44981e9051e))) (q (q (w 0x15a4331819d0686 0x1ed444780c902fa 0x15bc2da404b8056 0x1a3c44780c902fa) (w 0x322a060c51d0afe 0x39a4331800f0252 0x214406040df8166 0x1c5c5f240c18c16)) (q (w 0x191400740ed8cc6 0x2cc73480ed01fa 0x2cc06087788167 0x2cc44780de8167) (w 0x37e3bc83788167 0xc1c06f82f10b45 0x182c2bf868f0182 0x12c34680b30f76)))) (q (q (q (w 0x1ee43e087b50056 0xdcc14788b88057 0x5f42b4874706f2 0x2ce30382aa8097) (w 0x3e2060c5571c45 0xae3da802b09c2 0x1ec206fc6050559 0x2b0440d40ed8426)) (q (w 0x39fc1b781611066 0x3e655186690af6 0x19e41a1821f1025 0xac254817d01f2) (w 0xa3c15985d101be 0x290a06fc2ad0522 0x6ac06f82ad051e 0x104c2da40df8566))) (q (q (w 0x13b451983ef02b2 0x1e1c0078b9909ea 0x1a3c1568689051e 0x12e025817d01be) (w 0x12c03a82a90f65 0x325c3dc404b8056 0x13a415640df8056 0xac2548b99029a)) (q (w 0x37a015c04b0316 0x12c01584e709e6 0x24a44d7402b8192 0x223c015404b8aca) (w 0x1fe03f87a88057 0x1f3406784350175 0x2140c381ff04ea 0x37e07d866a8177)))))))) (q (q (q (q (q (q (q (w 0x2cc207cc1f10f51 0x22dc1f9414785a6 0xcac12d86f082b3 0x2b9c6b0835f06c6) (w 0x6ae26d847a8353 0xc6a0d7c7cf1bcd 0x2ccc0f341e987f6 0x148c295865c83e3)) (q (w 0x96e2ac816a843f 0x12a14dcc5b0f6d 0x179455b404b873a 0x2f0428e835712ae) (w 0xab60b684410b36 0xbbe3f5801f1139 0x295a06bc06901ad 0xac3c843078602))) (q (q (w 0xc6e0bd8ba68627 0xb7a1bcc4e31479 0x135c3d342df89be 0xfee26d840687df) (w 0xd92203ccd101c1 0x189441f43658302 0x10d626f84a48827 0x38205dc0090175)) (q (w 0x28c062410b8216 0x56e0ad818e818b 0x1dfa016c1830059 0x17641c0418f8026) (w 0x11a61a18c148703 0x6b223dc00b1195 0x186471c41ad949a 0x9360bd824c894b)))) (q (q (q (w 0x2a4225dc1971165 0x9c43d444dd8c66 0x9ce13987a884e3 0x1ea20cfc19f0f51) (w 0x9ac3d4419d833a 0x9de13b87a884d7 0x1ea2136c26d0f51 0x2543d440918122)) (q (w 0x25e04b87a8812b 0x1ea2045c08b0f51 0x20c3d4407b80f6 0x68e0d187a88107) (w 0x1ea20e2c1c50f51 0x7343d441c7838e 0x72e0e587a8839b 0x1ea20d0c1a10f51))) (q (q (w 0x23c3d441a7834e 0x7260e487a8811f 0x1ea20f6c1ed0f51 0x7cc3d441eb83d6) (w 0x7560eb81d483e7 0x26a0d8c1d70361 0x34236409b83ae 0x135c22d83d883af)) (q (w 0x11b620185a887b3 0x16a42d282210361 0x13860e585b68363 0xf7e26f809707bd) (w 0x13a63fa82130fed 0x170c276c9c10c75 0x13ce15281910b56 0x1ffa27acca90d99))))) (q (q (q (q (w 0x9745ba45699852 0x1dc462c8c93032a 0x1b8408d8c5118c6 0x46e08b897d0e4e) (w 0x15be09e80150545 0x126a2bdc1a103d5 0x17fc362449b8116 0x12541fe83848b47)) (q (w 0x16d60d3800e8b57 0x1b5434e82851ced 0x174600b8cd48b93 0x2442308c61118d5) (w 0x348c6208dd30c0a 0x18ee50886a68c63 0x163c2c685611955 0x1604253889e8c87))) (q (q (w 0x160630c85290ac2 0x29f2322c5cd0eed 0x11fc558464d8396 0xe4e2a083930f6a) (w 0x29041dc80550e15 0x11406543b989c2 0x24fc33a4045819e 0x17146b940cf8cee)) (q (w 0x1d0c379852d04d2 0x3552331c6f10d4a 0xbdc25081df08e2 0x19a472d89308cd3) (w 0x3ec1ee83a709ba 0x1ecc30c84e70a8a 0x137614080350f76 0x336a077c0ef0299)))) (q (q (q (w 0x21a465046698116 0x3ba01bc03700fe 0xdc00740ef8246 0x139c0778b0f1362) (w 0x9c46f40378316 0x29d407d8d7102a6 0x1b320a9c4e70316 0x1e4c335c82f1b12)) (q (w 0x35a344c619143a 0x186433784bf0962 0x28746c48cf281af 0x1d943dd80d70c32) (w 0x35e3d8833f0f22 0x8bc4c281cb06d1 0xe9c57d8de70f5a 0x1e4432980d7044e))) (q (q (w 0x1ec43b287bb0c32 0x12c66c4889e81af 0x198a337c619143a 0x366c5b9807300de) (w 0x171459284bf0c72 0x186450e84250cde 0x741e6406f8f26 0xbec5b982a50bca)) (q (w 0x77c366850f0d42 0x2c5c3444663943a 0x25f408d81150cc6 0x20bc1a4806f07ce) (w 0x109406b8a610f26 0x1e443dd87b10c32 0x1be1bb8765067e 0x43416783270461)))))) (q (q (q (q (q (w 0x3a06bc1cb193e 0x19a407789b100fe 0x2dca077c4e710ce 0x1ebc17d88f10802) (w 0x1ecc3db861901de 0x158c66e87650f76 0x1094254865301ae 0x7941d08e1a81df)) (q (w 0x98c2e285950782 0x2dcc252891f0656 0x1ebc30c82fb0386 0x46e2dd87650f76) (w 0xf0436684bf191d 0x1df2118c6190b76 0xdc470868f06ca 0x194c30588f10a3a))) (q (q (w 0x1eec30c85bb143a 0x54c54f87b6806f 0x287401b82f70462 0x1d943dd87b30c32) (w 0xad4077811b06a6 0x35bc2908c66806f 0x222426e87b70abe 0x1d943dd87ad0b3e)) (q (w 0x1bc01b842500de 0x1b9a01bc7b106ee 0x69c0f6406f9b12 0x46e0cf81ea81df) (w 0x8c60e4812f059d 0x11ba1a4c09102a1 0x2c645e284330bd6 0x10409e43778756)))) (q (q (q (w 0x22d45ed403d807a 0x2dc429e8c688783 0x132a200c7c50782 0x4041d586071876) (w 0x2dc40ac41018256 0xbc415941598752 0x23c041800e884b 0x11be12781ea8107)) (q (w 0xbaa26ec08b1b8d 0x724620453d872e 0x69c50c41c9824e 0xa2e1d5828a8b2b) (w 0xf8a278c34709e1 0x30ac1bb43e391e6 0x198e68284a08bd7 0x68e07e81a30565))) (q (q (w 0x126a334c5511779 0x1fc481449b8396 0x7ca337c14d02a2 0x85e16782cd042e) (w 0x812166c3f90e89 0x29405d43f984d6 0x2ee14a8dd2814b 0x3c138808b0235)) (q (w 0x72c303829507a2 0x226208dc64d0392 0xbdc25d41c9803a 0x12d225dc8991076) (w 0x17ba25bc4b70842 0x217a326cb41125a 0x2ea08dc11b0396 0x85c07c40bb8246))))) (q (q (q (q (w 0x85e00287548247 0x3332344c0671ac9 0x8c21e9cc6f07a6 0xdfc4ef468d868e) (w 0x8140ce81f48d8b 0x2152379c1c50092 0x104c2a6857712c2 0xa43f344138ce6)) (q (w 0xa43f4470b82aa 0x2fca38bc7f702aa 0xb1e2b982c71c56 0x271a3a2c883001d) (w 0xfcc2ef82050342 0x19d460a86770c5a 0x11ac05284688e8f 0x1f6c1fd849d07e6))) (q (q (w 0x6ae2b981ab09b6 0x33821fdc18d0d0d 0x1bcc0f644699092 0x166429a845a88d7) (w 0xde43ad84e30b3a 0x173c0d085a686f3 0x1fc045800e8a6b 0x86c11081f48b33)) (q (w 0x167635387588443 0x1fda2e7c98d0f75 0x6c3f546879152 0x82c6e546f38fd2) (w 0x11d414e83cc8eab 0x226424b8495002a 0xca458e429d8392 0x17bc2e185cb0eee)))) (q (q (q (w 0x14742b584271146 0x260c3f0858f0a0a 0x114400d860b0b5a 0x16b619187768a0b) (w 0x1b4a2cecacf0b39 0x11823accab50c22 0xc9c1ab86750c2e 0x5cc50287968c2f)) (q (w 0x1d962838dd88eb7 0x263c2c985e9092d 0x13f23b8c5270bd3 0x13f6312867d1572) (w 0x1fc23bcc0350f69 0x2e41f9477f89fa 0x11602280cd0156 0xcb41ab831503bd))) (q (q (w 0xc561e184948173 0x4ac00785991aad 0x1e2e0c0878a8f0f 0x226441d82810eb1) (w 0x18b413883f88eb3 0x29ba1bac67506ea 0x175433c406580ca 0x9c41358d0b12da)) (q (w 0x29ea1b7c36f049e 0x241a1fcc1c91822 0x2024007467582fa 0x1e9e1ed87768f1f) (w 0x6623d4c2671ce9 0x844389c3850e26 0x1b0c1528a8b0a56 0x84617d89091c9e))))))) (q (q (q (q (q (q (w 0x37b424984710fc5 0x4343a947bf8a3a 0xe0c5ef83f31702 0x1d4e2b984d713d2) (w 0x60c1f085391341 0x135c23380950706 0xf5c11085d28307 0x100c23685a70716)) (q (w 0x149c4ca8a268707 0x1fc436e85e887af 0x19cc469875c88cf 0x3222233c4670a73) (w 0x2b840e045e984ee 0xe0c303838b0856 0x3c4155846d0c6a 0x7d2078c4030192))) (q (q (w 0x17a204ac277012a 0x2fc20cec19d0686 0x20ec44c8d8905fe 0x64402781ea8383) (w 0x2894498809113d6 0x11444698505045a 0x26343dd87b10c4a 0xedc263422d8ca6)) (q (w 0xe0e02785b30b6e 0x2cfa116c22d0f5d 0x17e451285c304da 0x14d422888d30a0a) (w 0x93c4c687bb0f62 0x1c0c329822d0f5e 0x1edc19f87910f5a 0x306414d87ae845b)))) (q (q (q (w 0x8b43d68767026e 0x9b619286f2845b 0x8b41c5c98d1899 0x16ec34344c78f6e) (w 0x8b426385058fea 0x4ac24d8122845b 0x1e44263c31f0396 0x64423745e9845a)) (q (w 0x48403b811d1a16 0x5c01c805b0f52 0x5c2e486af0d72 0xad40a0813b0072) (w 0x72c2d985d50952 0x181c261446f82e6 0x384c29a834b07a2 0x11ba1a5c1cb0b6e))) (q (q (w 0x11be1a5898d03f6 0xd2c237886d1041 0x11be11685e90f5e 0x1c0454380550245) (w 0x11bc091c1cb0b6e 0x19f4163422d845a 0x16640bf8906858f 0x136c2b9849d14c6)) (q (w 0x13f44c587a488df 0x8b4237822d0f2e 0x130e436877e88df 0xa7411388bf1015) (w 0xd5c28e89411052 0x400e8c19092e 0x1d9c4c5883b1132 0x11bc19f84c30502))))) (q (q (q (q (w 0x1eea237c7af045a 0x1bdc27e84c39316 0x11bc116826d0c16 0xd2c43687ba845b) (w 0x8b409187af045a 0x4341618796845b 0xf2466684df04fe 0x9b674083f316e2)) (q (w 0xeac1ef839118e1 0x1e921efcb11039a 0x9b63d0898d04da 0x24f400781a70df5) (w 0x14d41f98205090a 0x2c440e381cd1d02 0x5cc00a814088df 0x1fc441082790ece))) (q (q (w 0xf7c136846f0422 0xeec58883a90366 0x137c0ac42118756 0x2c420acc3ab012e) (w 0x1ffa108c2110396 0x1fec3b883a908de 0x1eda108c22d0422 0x1fe2136c2110716)) (q (w 0x84413687fb0446 0x121c11f800e8423 0xeac0848a930476 0x1de4084c4d71492) (w 0x1eda108c22d0422 0x67c0f6422d931a 0x16cc2ef83d104e2 0x1a345f18871001e)))) (q (q (q (w 0x8443d683470396 0xdc42ea80da833f 0x36e33f8e9f1722 0x8ee1fc84511c95) (w 0x1eec2dd8d1301b5 0xf5a06dc7b10422 0x21ec2ab836f05e2 0x16ec228858f02da)) (q (w 0x284411d423f8a4e 0x9b62dd89410602 0x8441368327047d 0x1ec406d819f0a4e) (w 0x14e43dd40db8f6e 0x1384233419f8422 0x103a11fc2110756 0xa043c884970392))) (q (q (w 0x5640cf823f0a4e 0x1c0206dc7b701b6 0xd1c16784e100aa 0x88c3da40558396) (w 0x6aa06dc0db0f6e 0x1d1a0cfc68502b2 0x1a1432987030672 0x84406d87790ae6)) (q (w 0x7ec14e8758847f 0x1e420fdc7a51016 0x1744207419f833e 0x25040d985b70736) (w 0xbc414c8375064e 0xa040cf883b0f62 0x4243428573047e 0xcfc10880db0ef2)))))) (q (q (q (q (q (w 0x36e06d87790212 0x169c4de86470565 0xea4237419f8806 0x103450182b28423) (w 0x100c2d385a9137a 0x9b650287ac847f 0x100c4cb427181b6 0x24ec19e861484f3)) (q (w 0x100c0cf8703137a 0xad406d81590f76 0x2c098415984e2 0xe642bb8c27186a) (w 0x16a4381893b07e6 0x182c28082b50806 0x1eec06d827102b2 0x9e2098c7bb0422))) (q (q (w 0xd3c60a41598a4e 0xfcc0ff82010aee 0x11b4381840d0ba6 0xad406d84030b4e) (w 0x182c09886330d2e 0x36c0ac8c4d04e2 0x28ac3dd41318f6e 0x103418b82b2833f)) (q (w 0x100c2d385a9137a 0x9c606d81310423 0x36c098853901e1 0x2560ce809481e3) (w 0x252078c0f104e1 0x39443c440958192 0xc4c71b851d012a 0x20a04ac7bb01c2)))) (q (q (q (w 0x174c34982210522 0x100c2d385a9081a 0x9c404a86330107 0x25607880db0262) (w 0x25448a80830421 0x20e078813101b6 0x20c1638109047d 0x1de4041409581b6)) (q (w 0x1bc2041c7b3012a 0x299425582571b12 0x25617d8173186e 0x260a02ec3a100b9) (w 0xef206dcb2b1a6e 0x1a9c44c883b0db2 0xb240e040f19366 0x280a098c1f910a6))) (q (q (w 0x3a243b4419d881a 0x24b20e0c1ff069a 0x77a110c5cb07ca 0x2c345618de90fc2) (w 0x9c614181730276 0xf4c66683d50199 0xf5468a40cd98de 0x22403e800f115e)) (q (w 0x9e62e187768113 0x182c0c785d50be2 0x34343db42999b62 0x3654193818f0baa) (w 0x35d426642c984c6 0x1ddc28e88d30762 0x182c2288e070b86 0x20c6d8812b0b7a))))) (q (q (q (q (w 0x36c416487b705e2 0x1ebc3d880830f5a 0x234a18bc7ad1b62 0x36c40c782990bba) (w 0x4ac4db83168533 0x251446343178f5a 0x17542ef86650be2 0xcf613f82a08673)) (q (w 0x240c0bdc17b16d1 0xb440e781d3128a 0x36545128327067a 0x9e470341cf959a) (w 0x1edc1a9860b08a2 0x20e43d342798b7a 0x1ec41d584df1856 0x234c0e782f104f2))) (q (q (w 0x20c30583530f6e 0x15dc1f987ad0256 0x13ea0e7c3170af2 0x73c3d78e9f0cfe) (w 0xc5c2bc857707e6 0xc5e1a38630839f 0x27a0e7c1cf0f75 0xd4c59b8697064e)) (q (w 0x4ac18b433d8c66 0x4ac305833d0f5e 0x18c1cf83ca862f 0x74c063433d888a) (w 0x2ac26f80930202 0x3a080c7f50f0a 0x74c02789e50f9a 0x2ec62084ad14b6)))) (q (q (q (w 0x110422b816d0202 0x149c43d85890b16 0x39fc0b041018256 0xa4c18c80b11206) (w 0x31046e984ad03a6 0x4043fd817d0176 0x15e42bb83f3045a 0x4ac0e783170aae)) (q (w 0x381a058c0830f5a 0xbe417988590442 0x194c16484511a1a 0x16f413183530162) (w 0x4064db87b10106 0x234c4a287d90ef9 0x17542ee85df0f52 0x236c4298327031e))) (q (q (w 0x2c41a98101021a 0x2262080c0830b7a 0x4043dd41cf83b6 0x185c3db41018f6e) (w 0x18cc59b896f0d2e 0x98c1a9860b0202 0x64c2e541018106 0xbc46ca829f0652)) (q (w 0x114413c88591c0e 0x8862de83f50502 0xce41108b190f61 0xfcc13187bb11a6) (w 0x20c2de85770af2 0x2c4080898b0f6e 0x33341db800e8203 0xfcc31583f312ea))))))))) (q (q (q (q (q (q (q (q (w 0x8b629c87ae8443 0x1d5457a42798202 0x9e613c87ba853f 0xb2617b861d08c1) (w 0xcec44882550141 0xb24299894112fe 0x9e43c085271422 0x4dc2de84a90ca6)) (q (w 0x2c471881010502 0x2be40ef40a18106 0x1eda058ca110d42 0x8b43dd40a18142) (w 0xd4c20d818e8203 0x9e614d8982831f 0x34342ea818f0aae 0xa620c7c08304c6))) (q (q (w 0x30dc6b182f1064e 0x2c6214cc7ad0f22 0x1ec41f985530672 0x63c14c85790aee) (w 0x20c05085bd04c6 0x1edc3b881010f76 0x20c13887908203 0x1eec11681010142)) (q (w 0x43c29940a18ee2 0x1392080ca351976 0x63e65d8985021e 0x6aa050c0a10f6d) (w 0x6ae342818b07de 0x4ac63780af07e5 0x1eb2138c4db0982 0x1eec138829980a2)))) (q (q (q (w 0xb1c26d849d0356 0x2820d5c0a10ae6 0x1ec2138c7bb058e 0x1c142c8822f130a) (w 0x1d444848cf50a3a 0x247c59b8acd0f22 0x15cc329826305f6 0x32ec3d842c78106)) (q (w 0x1a142bf873b07de 0xd1c04f8791021a 0xb1c3d687af0d0a 0x20c050857304e2) (w 0x262c138409f8356 0x2b0c65842c7813e 0x1d4a0c7ccbb031e 0x36240c787f50f7e))) (q (q (w 0x1e6439e883b1352 0x36240c743178502 0x1ec441d89a90633 0x1a1439d83ef0f22) (w 0xa0413882c7062e 0x15fc04181ab013e 0x20c44087b50142 0x28644087b4813f)) (q (w 0x295a0d5c09f04d9 0x147420c876100c6 0x222c29f864f07e6 0x381c2ea85c30646) (w 0x98c31284511a16 0x16b2138c7bb0b7a 0xf6c23184350816 0xea40498b7107e6))))) (q (q (q (q (w 0x9c43d883ab09be 0x1acc015860b0efa 0x20c3dd85bd0c4a 0xac3d787b7013e) (w 0x1f841364093813e 0x17542f88215060a 0xd8419382d30cf2 0x16f4131829b159a)) (q (w 0x189404f80830126 0x162c28e864484db 0xb1e726845884e3 0x9c2116c26d0459) (w 0x182c14d8acd05e2 0x155c4c887df0f5e 0x24c04f8083045a 0x1eba049c7bb0f6e))) (q (q (w 0x16bc278422d8056 0x9b604f87ad051a 0x164c24b85ed0d59 0x9c62de84510a4e) (w 0x113c2b584f91679 0x194c2c5858f083a 0xa3604985270952 0x15aa18bca050fc9)) (q (w 0x109c2e28323979a 0x149c6148e070b12 0x289c23a82708673 0x194c19c8271888e) (w 0x27c11685bd0952 0xc5a19cc0930106 0xa3419c875b04da 0xce43c8426d813e)))) (q (q (q (w 0x25e42108322862f 0xfca19cc4a9106a 0x1f402980cd05b6 0xe0c2fb81d5049e) (w 0x2c642ea85dd0bbe 0xce43d883ab1622 0x20c2de86530efa 0x24c293816d0b12)) (q (w 0xa340b8826d056a 0x24c0418271062e 0xb9c33c40538f6e 0x37b428885dd0c5a) (w 0x242b9825b02c2 0x29141f940098146 0x19e2049c6030c56 0x2418685df0492))) (q (q (w 0x298c2b980850146 0x136c057809301fa 0x29241d483f2810b 0x214371877c8127) (w 0x348400780830f62 0x15cc26d809f111e 0x24a042c05314c6 0x15cc042809393d2)) (q (w 0x14c0bf805309b6 0x17741d88468810b 0xd0c06740af8ae6 0x24e26b8092819b) (w 0x79a067c0850f21 0x17540c88c29062a 0x181c23886790556 0x16e207ec2630c06)))))) (q (q (q (q (q (w 0xaac3338191157e 0x3f6131860701fa 0x2bc6f680250441 0x3f467040258ae6) (w 0x156409e83b7021a 0x1cc2b985bd0566 0x2be1318b750322 0xbc46ca82bd0279)) (q (w 0x27c0398a35015e 0x98c02985bd0356 0x2cc67040af8106 0x156409e83b7021a) (w 0x177c6ce40b38566 0x2cc178830d1b2a 0x1cc5ba80af0322 0x15cc04f82630f62))) (q (q (w 0x2be067808300a6 0x1eba059c28f0c5d 0x40c00440af815e 0xdfc46a40098016) (w 0x9408682870582 0xfec19382070012 0x1a143cd86e30ef6 0xc3c01240cf8192)) (q (w 0x1cc371877d0012 0x33c3d880c90d0a 0x15cc0578685019a 0x14c04181ab010a) (w 0x14c2b98093013e 0x14c0c280ae8013 0x28402981090012 0x11dc30040098106)))) (q (q (q (w 0x291c1e540258512 0x1eca029c073088a 0x294c61f40098012 0x181414981c11582) (w 0x2622041c1871ba6 0x744714408585e6 0x1a6a049c45119ca 0x1c3435285a1072a)) (q (w 0x78c12a8197070e 0x2d040398093130a 0x1932049c3a108a2 0x24c2e28d9b0be6) (w 0x1cc4bc8d8d154a 0xb3425a409388a2 0x186c7038e4d0c7e 0xbf44c085c70bf6))) (q (q (w 0x37441b6409f84c6 0x2be0338cc48143 0xe8c1ab80731595 0x26cc6608dd10142) (w 0xca413181b90a66 0x27c12987490e3e 0x91435340a1822e 0x94c0508ccf03ca)) (q (w 0x98c0578117013e 0x27c05782870b7a 0x125204fc1170b7a 0x235c24b40a1870a) (w 0x33e0d987ee819b 0x18e207ec2810f01 0x2f5a081c63d042a 0x77a084c6a7021e))))) (q (q (q (q (w 0x2b0c5f041618d52 0x94c0ef86a70dc2 0xcb433c85d51b4e 0x1a9a0c2c3270652) (w 0x21841aa8253042e 0xc9c33b85d51a16 0x155c140859d0fc2 0x1e420d5c1731306)) (q (w 0x155c37f41c19a4a 0x19d400741d182e6 0x11c4d141e38b32 0x3d42774047809a) (w 0x23c0d381f4809b 0x2ffc2a68bd081eb 0x69e23f84d5093a 0x5cc4fe81850b39))) (q (q (w 0x1eb43d783f908a2 0x2458187b10c4a 0x1edc00481a70f22 0x13542ca849c830b) (w 0xa0c38241a78012 0x5cc61b84ab04ae 0x1fc43f2896b05f6 0x6140d387910ca6)) (q (w 0x5cc4fe81aa842b 0xc0411d41ab87f2 0x1eba10bcacf1282 0x6ae30586970356) (w 0x6ac405898b0fe9 0x245818791042a 0x6163db8185034e 0x182407288d11889)))) (q (q (q (w 0x7b20d5c6250a9a 0x8140d085a70436 0x19b40078609052e 0x13342d983b70bbe) (w 0x214c4a0810d0366 0xc9c004859508fe 0x1c0c0d586970e8e 0x11fc3058185064a)) (q (w 0x104a0c2c0091606 0x31942d441a18cfe 0x7b631581ab91c6 0x13340868d4312fd) (w 0x2423f85dd0762 0x6860d087ba842b 0x17dc115829f0541 0xd4c32986790baa))) (q (q (w 0x85c19384510502 0x1ec410a800903da 0x1eb43c880091606 0x6163db81a7030a) (w 0x18ac28d80e50c11 0x22d4004847f0356 0x2c0c0c28703064a 0x10dc00741858012)) (q (w 0x29141c9859507e6 0x12a40c284cf0f2a 0x22f20c2c00908fe 0x293426682d1076e) (w 0x7040c241a78396 0xd2c0c241ab8012 0x16540d341c18f76 0x11fc4b58327034f))))))) (q (q (q (q (q (q (w 0x1ebc0c280090356 0x39c2c741ab8f6e 0x6ae0d581c081cf 0x11fc0d58347034d) (w 0x29320d3c009030a 0x6140d38a830b2a 0x73469941858012 0x18ac3048291001e)) (q (w 0x100c38185a911c6 0x2423f81850b2a 0x10ac45d8b58830b 0x1f1426883c10802) (w 0x6ae561897e834f 0x127406ec0ff01b9 0x3fe3c8800909aa 0x25e4039839b0769))) (q (q (w 0x614004847f01fe 0x1edc0048b030f62 0x49406e800e8383 0x736354872681bb) (w 0x4340c28cbb01fd 0x1ec40e080091506 0x3fe00481c10046 0x61600484d50f21)) (q (w 0x11fc3dd88fb0011 0x15e42bb83f30012 0x1eda0c2c18501fe 0x155c3d7813704f2) (w 0x6840c280ff0ae6 0x238c58d41858012 0x61614c81848343 0x13543b788e917f9)))) (q (q (q (w 0x15dc1f9800908fe 0x6143c880ff0af2 0x39431686088383 0x2dc529816703ae) (w 0x9dc03d8aad00b2 0x2445a81a080b3 0x1ee07f85790aee 0x2fa402383b700b1)) (q (w 0x1df413b80ab00f6 0x11fc45a898302da 0xeec2bc857707e6 0x242b98b7d030a) (w 0x1edc0e080ff0aae 0x5a2023c0ff0ae6 0x4ac0e584dd17c6 0x2423f879109aa))) (q (q (w 0x22d45f481a080b3 0x16602c804680f7 0x1641dd81d10f5d 0x15dc03d405981fe) (w 0x1a3400480ff0af2 0x15cc3db804700b2 0x1354188404781fe 0xfcc2a7847f0f22)) (q (w 0x2407f85790aee 0x135415c8bfc80b3 0xfcc3c8807b88fe 0x11c07f85790aee) (w 0x22d460540b78012 0x5c4026877d020e 0x155c05b898302da 0x3fc2bc857707e6))))) (q (q (q (q (w 0x15cc3db80470012 0x1354221404781fe 0x15e42bb83f30012 0x278c4c1404d81fe) (w 0x3fc2ab804d0f22 0x245d887ba809b 0x59c1768e7e816f 0x68407984f305e2)) (q (w 0x22d4579837b08fe 0x2dc3be8a7b0156 0x2402c807316fa 0x15e42bb83f30aae) (w 0x13402385c101fe 0x238c45a8514808f 0x15e42bb8009008e 0x3024410404781fe))) (q (q (w 0x11c3db404d85f6 0x1ec4023c0ff0ae6 0x2ac2ab8a5e8157 0x1f1a055c00901fe) (w 0x69c44b87c308c6 0x1df426883890a9e 0x15dc1f981710f62 0x2402c80ab0af2)) (q (w 0x15cc3db804701fe 0x1663de804781fe 0x19542638c030f59 0x2f4c2478ce90e56) (w 0x1ecc2928b4b0e3a 0x2ae2b084510952 0x16641e5839b115d 0x236428740b780b6)))) (q (q (q (w 0x2d2c36d80170eaa 0x2bbc32181410e36 0x12a43d9898308a2 0xf0c5f340e580b2) (w 0x260c2ad80aa81e7 0x1e44228858f0a4e 0x1ec407287b300b2 0x39609581488157)) (q (w 0x20ea07fc32f060d 0x240a0a4c8991d06 0x30f43284167914e 0xa820c2c2f106b6) (w 0x1eb40c281cb1542 0x160c2c3851d0f76 0xc6c48080e4830b 0x24140c240918122))) (q (q (w 0x182c02383530d2a 0x357c41d41858afe 0xcbc01f8661046e 0xa04610889912b2) (w 0xa543c341a1962e 0x6120d3c2310596 0x2420c2c5830342 0x1df43d6812b114e)) (q (w 0x2f640ba816d01fe 0x1642bf829b030a 0x2e2c52040918156 0x18843d786df0bb2) (w 0x69c193865f0cc2 0x147c0b687ad0256 0x5d605585830a4a 0x5d20c2ce3d0bed)))))) (q (q (q (q (q (w 0xc0a0bac0590122 0x1bf441d8899041e 0x17dc05487ba8343 0x1ebc36f85d7064e) (w 0x388c0d08cab02da 0x2a62c385270b06 0x52419a82370cc1 0x24405481748343)) (q (w 0x392054c0ab00b2 0x155c2c287ad016e 0x2f640b38a0b02da 0xdf453d40b780b2) (w 0x17dc52a8c59017e 0x196419983351b4e 0x2f642c2855b060e 0x2a402c80b71416))) (q (q (w 0x1ec43c880910156 0xc9c32c81848123 0x125c0e4869c8153 0xa04180811f0d72) (w 0x10ec67a40b79422 0x1d544f882a0817f 0x32ac384889f066e 0xb9405f85250a3e)) (q (w 0xb9452a85d701cb 0x83c2164167817e 0x161c2c1816682eb 0x2440b981710f7a) (w 0x14220b3c0470156 0x59c5ec898f02ea 0x1d620b3c0470f7a 0x31ac09c83cd06fe)))) (q (q (q (w 0xa040b985870a4e 0x125a0bac8991076 0x83c0ba8a110d8a 0x59c41d8899172a) (w 0x682048c0910156 0x2ae2c185271c46 0x32b2048c0910f61 0x8ec0de80d50dca)) (q (w 0x59e67282810c42 0x85a048c0910f65 0xcfc04841758666 0xe6443f893a8123) (w 0x21ea0c2c1b106f6 0x68630c8451109e 0x149c164895717b2 0x6c60a38ada834f))) (q (q (w 0x7066148989166d 0xfaa0e8caa90e0d 0x30cc4f841d78da2 0x175c4ff41ed84fe) (w 0x14943d78e071852 0x85631984510a3e 0x18c0bb82630ec1 0x1ba452b85d50d8e)) (q (w 0x1624460855b19d2 0x18e2288bd90b1e 0x12b43be80a50309 0x4dc0958063042a) (w 0x114425787ad0c66 0x1e420c2c09100b2 0x295a110c10d1976 0x18c65d89790082))))) (q (q (q (q (w 0x12bc10a823197b2 0x856319809108a2 0x160c289841901c9 0x1e444bc89d70736) (w 0xd4c228857f008e 0x140410a82310442 0x15fc3058633030a 0x24402c8451095e)) (q (w 0x147c29289fe81cb 0x15a470385d700c6 0xd9422884af0ffe 0x1144257878d026e) (w 0xb9474182a080c7 0x155c069811d017e 0xe6c1bf84cb000e 0x251c4eb81730082))) (q (q (w 0x1e941108cbb12f2 0x69c3f880630a02 0x182c22880e50d1e 0x12a4048857f008e) (w 0x19643d4404180b2 0x1ec2031cc7304c2 0x6a465540418082 0x20ea05fc5610b06)) (q (w 0x17e42e1865105e2 0x1474413845104c6 0x182c1a986950a4e 0x161c1e540d38afe) (w 0x7646b083611c0a 0x2fc44c848903b6 0x34c4da832f12b2 0x1040488525008e)))) (q (q (q (w 0x17e421186bc817f 0x76c0ec89771a1a 0x22640a487551986 0x34e22888591076) (w 0x2c841808a71198d 0x52405586210666 0x147c2938e310502 0x24402c89b50a4a)) (q (w 0x3fa055c0bf0082 0x34a05fc05917b2 0x162424b8bcd06fa 0x2be40d040d388a2) (w 0x1645ec80d312ae 0x10404880ab017e 0x12241808a968083 0x1ec2055c9b5065e))) (q (q (w 0x95468640418082 0x1d9429840bf8bb2 0x39626c861281a7 0xeac07fca4b06ed) (w 0x6260c48348830b 0x6863fd85270ffd 0x205a0d3c2ff0ec5 0x741c341d99626)) (q (w 0xc2473f8162842b 0x2c0c089510146 0x15c43d5400b820a 0x314c07740a38ada) (w 0x2f8c2d983b1001e 0x3be0e584e1063e 0x2d6a082c1cb17c5 0x17645da416386fe)))))))) (q (q (q (q (q (q (q (w 0x225467282388443 0xbfc0ef4231866a 0x44c2ce423985ee 0x21a11dc32f1846) (w 0xbc0f54087820a 0x166413e83b7029e 0x41626d83b2805f 0x2b3a122c4db10b9)) (q (w 0x28a124c10f1cda 0x2fda12dc57117da 0x1eda130c00f0252 0x17841dc426d8046) (w 0x72c1b485b303fe 0x29dc07a88bc84e3 0x30741b4834504d6 0x1e4c36640f58396))) (q (q (w 0x39ba13cc563105e 0xbfc13ec1170502 0x7e60fc8286851b 0x932143c68506f1) (w 0xfc423d88df0062 0x3ec53a84e702fe 0x11440b989d2849b 0xb6016877c8523)) (q (w 0x208a149c0df0f21 0x1d5a14bc8170446 0x4cc22f4299894a 0x35aa099c1731136) (w 0xcd45f8429f91de 0xcfc10b83f902ea 0xa041dd82a3041e 0x10c5bd41758a8e)))) (q (q (q (w 0x1a84561850f0586 0x1ef210bc1df0e22 0x6aa0bac7b702ea 0x8c20d5c1df1b5e) (w 0x1e42118c281046e 0x6aa0bac83b02ea 0x824115832913fa 0x30641b1893106be)) (q (w 0x8de1808dae8413 0xaf65618d851695 0x482160c20b1155 0x157c09e83cb007a) (w 0xa8414289f10a1e 0x1cda161c6bb08a2 0x1b34161426984d2 0x35c3f842c383be))) (q (q (w 0x11f2164cbad0abe 0x1b4c2d0860119c6 0x33d416142cb8332 0x175c2b0865a8587) (w 0xb0c4e084a6859b 0x9c43f542c388a2 0xd0415242db8ff2 0x1b4a161c4510586)) (q (w 0xefc0cc83a50e32 0x5044b380e700d2 0x7453d40e788a2 0x9a45e942e780d2) (w 0x39c38c86f502e2 0x1436986db0dae 0x24424682cb0332 0x176422883bb05b6))))) (q (q (q (q (w 0x151c15182e70bae 0x18401e83ca800b 0xb545638004807b 0xb2456d862105a6) (w 0x176422882c30eaa 0x370461c8bd2800b 0x8e4366871d158e 0x175c002861905ee)) (q (w 0x114416187550bb2 0x1b4c38c8bd2800b 0xb9c35e819907fe 0x156c2b085fd0546) (w 0xb2456d82e5094e 0x51c38384510eaa 0x129c36640e78a8e 0x51c0738619156e))) (q (q (w 0x11441618755000a 0x3bc138400582ea 0x151c2dd800481cf 0x1c7c1fe8bd2800b) (w 0x260c0af80990ac2 0x5cc22889c30522 0x1ef42a380050b76 0x260a002c7910f6e)) (q (w 0x1cc2e08af1057a 0xc04567836a8133 0x522054c5610152 0x25e418e80a91c46) (w 0x2640b680bf08a2 0x151c2e0846507f2 0x20ea054c0050f76 0x17041fc80a90632)))) (q (q (q (w 0x260a054c547000a 0x51e22885c102ba 0x2b6a054c0a90f59 0x7b415087550876) (w 0x2fa426681d30aae 0x15444158b1b149a 0x25e41cd845108fe 0x2fc0398a7b06f6)) (q (w 0x1eca0a4c5470b82 0x1df40a480418082 0x17041dd89d702e2 0x1eec5d687b50a8e) (w 0x19aa0a4c0a9000a 0x5762288b41017e 0x24840ae855b0961 0x52430c8b41097e))) (q (q (w 0x11444bc80a9056a 0x1405f80730b82 0x27743de87af0a8e 0x184444c4005800a) (w 0x2a61408e311076 0x379a002c0050f6d 0x21d20a4c2551b22 0x1b240bc805305f6)) (q (w 0x12fc50e8d890dce 0x170403986190292 0x143c8415d8a8e 0x2f4c10a8d7c800b) (w 0x149c388871d0dde 0x163c5a58b490abe 0x5c62288b2b1306 0x151c0048047108d)))))) (q (q (q (q (q (w 0x4ea0bac0050f76 0x151c002804709d6 0x1eb4146883a83a7 0x194c0e981730f6a) (w 0x5d42a38005008e 0x85602387b483a7 0x1543d742698a8e 0x140238269012a)) (q (w 0x74c2a381750776 0x20ec124821680ab 0xfe414085470b82 0x151c5a085c110b2) (w 0x24c3f5409588a2 0x2562a385c1012a 0x25415a80930f69 0x5d44eb81731b12))) (q (q (w 0x11c004848d0ca6 0x151c02a85c1000a 0x17e2002c7910f6e 0x2be463685c504b2) (w 0x17407885831a6e 0xfe409886cb02ee 0x2b4202ac4510502 0x1714376405d8a42)) (q (w 0x1b1c3a786c91c76 0xf941ce82dc8127 0x24e364870f0126 0x256267864b0f75) (w 0x3c626789ab1751 0x2f8c0d6803303d5 0x1e3452281cb04ee 0x16c1bd8ad50fe2)))) (q (q (q (w 0xe6c51d83cb078a 0x151c2dd809501e2 0x1e0a019c47f099e 0x133c345802902b6) (w 0x2f8c05381ac82b7 0x72c0c68087018e 0x56c3f8878d076e 0x4345c08bf707e6)) (q (w 0x115404a80f10276 0x11fc26780330882 0x306411d87bc8067 0xedc06c40878f5e) (w 0x4ec0308069000e 0x3c43dd8ce70282 0x1eba019c033010e 0xdec5e34087812a))) (q (q (w 0x1fc204acad502b6 0xeec04a80a781ce 0x151c2dd87af010e 0xd5c09c8852810f) (w 0x2b541bd883b079a 0x143dd85470b76 0x2ea452687ac812b 0x339c1bd83c50736)) (q (w 0x16ec04a87bb15aa 0x25600284cf0a8e 0x1ad44398b171b5d 0x1ef42ab8b9511fe) (w 0xa043dd85430b2e 0x26ec5f440c7899e 0x31c3dd8ca50f5a 0x133c04380950882))))) (q (q (q (q (w 0x14019816d000a 0x21e60c87668067 0x256222844d01e5 0x1ebc05387d30009) (w 0x2e2043c3bb010e 0x8242ce82f305f2 0x34a05cc9fd1832 0x1b4c36c85a10e82)) (q (w 0x284424a83fd0332 0x1c142811d08ee 0x151c2dd8163007a 0x1840348094818f) (w 0x4ec0a08649018e 0x15fc04380b90f66 0x1d9a043c033000a 0x16ec38b8095853a))) (q (q (w 0x7ec40a40b98a8e 0x151c00283bb0172 0x23d430783f28173 0x152c2cd40c78a5e) (w 0x14bc2e683f30ae2 0x1a2c01480c7110a 0x1ebc053816d0e2e 0xa600283bb0172)) (q (w 0x2562a385bb0129 0xd5c1ad8c83106d 0x29e5458495092e 0x221204ac0950f59) (w 0x16d205cc4e11142 0x16a42b6862702ae 0x31e1bd80b9063e 0x14dc06380a70f79)))) (q (q (q (w 0x151c2dd857f007a 0x175426240a7812a 0x113441687bd170e 0x1ecc04a80a7088a) (w 0x21c01487bb0afe 0x1692014c0050066 0x1ed2019c4c515da 0x23840bc40298052)) (q (w 0x16ec2bf80a90d8e 0x143e4854713ae 0xe6c5d440878052 0xdec09e82e3021a) (w 0x25603984cf15aa 0x11dc2f88b970929 0x40470d80070466 0x1ecc65d8283007e))) (q (q (w 0x65c0c98191146a 0x151c2dd826316ea 0x29c04a87b4814f 0x151c0028029010e) (w 0x36240d540298f76 0x28744fe8c19074e 0x150400540878c32 0x3441f9800f0efa)) (q (w 0x1c53f8b8117ba 0x4ec0308069021a 0x11fc52287750282 0x155c4e7400b899e) (w 0x17642538a610882 0x21c00540958c32 0x39c3f9400b8f7a 0x1514153877c814f))))))) (q (q (q (w 0x1a4417d8a8d099e 0x151c305800b0f5e 0x1940bc400b8c66 0x1bbc0d586cf0392) (w 0xf742dd8d89172a 0x1ef42a38619074e 0xe6c0f740a98afe 0x20bc0bc85571476)) (q (w 0x15fc37786cd0d9e 0x287404a8d890b76 0x5b42a385bb0c32 0x1ef4267800b0152) (w 0x14741538750812b 0xbec34887bd11e2 0x151c305809506a6 0x1ed400584cf0c66))) (q (q (w 0x66470b86008017 0x1c142811d08ee 0x4ec0a0806100d2 0x21c3d98619143a) (w 0x18601480050016 0x1d9c43680a70f5d 0x18440b814100d2 0x14014800b0776)) (w 0x248473580b080c3 0x28ec0b184a7007a 0x186450e85bb08aa 0x1ec5471b12))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123155503456309),(3,3173083187703512612868),(4,17114497145),(5,5152289176725114676653441058930713),(9,249),(11,46732801024005),(13,66527433515093),(15,139102516093015),(16,66498889919009148279898245),(17,123709488275657),(18,549493036313665555),(20,76772397914220997990850585),(21,12953264180),(22,9445881507354093748240),(23,23203747265785429126880602039468256135252720877608),(24,123709555384467),(25,882806139258535976),(26,123703179010133),(27,900789752583348277),(30,38388006841629007742705681),(32,64987585124560023898038325),(34,65894131807253458274287751),(35,17114521721),(37,4462657519995044427008637865156681),(38,554662125221656728397125492789),(39,13825794191),(40,105561505325109),(41,3837278591838685831193),(42,170158465392023590824340379433920081698840),(43,7969930299079092658311),(44,14429438073),(46,563003285842878537),(48,628919482311287308147977617433),(49,4685941422414149001233),(50,468414497984487429),(55,1769983376590487596),(58,16979255381),(61,968391031631585332),(63,84121834545192),(65,77077212224096680593768593),(66,311994439989770625131672412204),(68,8191322753160126275721),(69,84121834528808),(71,110510113595432),(72,64987585124560023427915816),(73,48020917240856591232584289109771100201),(75,110511187370024),(76,2576165630472413803877867223982084),(77,7379346223155702169641),(78,990910679573143686),(79,2555893131643480028539668612325401),(80,11953873010817193541636),(81,1013432526470570197),(82,869289846107152517),(85,38385793097221177853755396),(87,391843406902665221),(89,120410953179188),(90,1216014784571498502),(91,27808467073957205939494936),(92,76472601839415963567956008),(93,1148524020133732499),(95,572010483889332265),(96,122604069806135),(98,66801010715975157009154181),(100,12953559092),(102,3837337145229770563589),(103,6161757496309298044935),(107,824228557106110504),(109,14610384309663539208224),(110,7969961830870668206214),(111,15101239449),(112,8322211925),(113,1842040971433844782),(114,16711950551),(115,1144024269468393512),(116,968374535534575763),(118,14295441480),(119,139652406632488),(122,1144024819224207400),(124,91270472073256),(126,562980193548214313),(127,9371918885174954737847),(129,68727664771117),(130,1013428127551135879),(131,14295408692),(132,122407318197095717618630660),(133,6107619413),(141,1148524020133732392),(142,3557064723),(143,84023517582450822507331602),(145,1148535566146920488),(152,8052426129094815907143177862447108),(153,38386973832963681216176153),(154,140202833617079),(161,77077064708699684179427460),(163,532377689962792241374788059161),(164,4686022491054524407816),(169,1013427027100229785),(170,139103321989175),(171,1126021967399051411),(172,563003285439938600),(174,21104029971996175851074102223003918352),(175,1819524072808554528),(176,17531453733450004876558340),(177,3837305617285277491205),(179,1416238893689845902305795387627835753958137862),(180,7969961829223413989508),(184,21104029991806843441656549836499288096),(189,8117490733720175542417),(193,8302034750497564532776),(194,1144033067037958327),(196,8302007694811517296680),(199,2535481958140453287676306220326916),(205,869295345343234198),(206,138554371514557),(207,14363033724),(208,9298167925025503092800),(209,846760851511083048),(210,9371207222414780194822),(211,68723033874473),(212,15090008645184774283296),(213,1176515946436082684948172836487172),(215,572025330585042991),(216,38387970060725903742582828),(219,69827377356839),(221,158475065629483205501621837831),(223,139102583455797),(224,20937876492328590543127312419338420265),(225,572025876515373109),(226,96218475716648),(227,11745419304),(228,37936842579973),(229,12282290216),(230,27203708975708465048649732),(231,247727119315296265),(232,5131994380165357724457938189008969),(234,819750800901324841),(235,158885470650444),(236,9372081013107238641757),(239,217707194990636),(240,3837170492802037260324),(241,7969862718693047320616),(244,314473948469262345536983933006),(245,792724804889280552),(246,6752256010987735072819),(248,88859884907663347172057124),(249,96768164429864),(250,96768030212136),(252,119989097609474187471429636),(254,220455974060076),(262,4686035998006323879961),(264,954873085117759528),(265,14295834777),(266,17113751638),(268,38388006873149258003284014),(270,7969817686545534189713),(271,38388006891179600975142974),(272,38388006958733595318370348),(273,6510272597),(274,16913375373),(276,119860794826897),(278,10268180532),(280,4685941413067629174831),(283,153522096325152130390546513959),(284,1783494176009527342),(286,1139534415212847257),(287,1135023667752108072),(289,76472860093845647872565441),(290,123709488275609),(291,53332488675407),(293,959370085729984564),(294,68010194880095855645499537),(297,1819489987813892140),(301,1013432526336352469),(303,495453137977983021),(304,65289927305011402011459716),(306,468396903651024913),(309,106114751782952),(310,118211795820640),(313,97318390079528),(316,314474552268048816757071593516),(317,9445746393866841956377),(318,311987186397950438711348264985),(321,4362559541),(323,9408852904619508506784),(325,7969961830873889693832),(327,12550823988),(329,15101239320),(331,1144037464882528343),(332,314474551308696521685982322694),(333,123155503390753),(335,90168477327420),(340,16980287540),(341,103366039732276),(342,633893310382394418244058882081),(343,90170222338100),(344,846774597487591476),(345,103365100077108),(348,117108257234996),(352,60480119349293),(355,6815157053311060354261521510301712),(358,69827176439887),(363,4575224926977527496773),(364,27203708975713413387976720),(367,7933032307332046069895),(368,67707963366615713831780485),(372,117107787350068),(373,968391031027605556),(375,1139528365683712054),(384,34088551882759),(386,4575067281746565644332),(389,12282372271),(393,12952436760),(399,14429905031),(400,1153060604707446836),(401,4649007395824112091212),(414,468417796855111687),(416,57179973722149),(424,38387490274247046858850308),(430,524924358466898575778549973036),(435,391843407708094489),(436,17047077030),(443,1144033067037958290),(448,4686036005705858367546),(455,968391031363510455),(467,572024226576769071),(468,17114456265),(471,572017630178107414),(483,6612323048313472869391211394301958),(484,139102919516338),(487,123709488275508),(488,1148533365982740652),(492,8302016736099055485124),(495,118210990121000),(497,9298131907780604887092),(501,224306412503116),(502,436896997912944672),(507,3394583760066339667993),(508,3837359656631307509765),(513,11073388584),(514,118211794960436),(515,67076048461901),(516,103366643712052),(523,891782549570248757),(530,90169886089268),(532,2576175533691123951939648359972910),(533,968384434159108228),(535,4685909891720541708343),(539,986407080080089235),(548,436900846203306001),(549,31435650361178962618818585),(553,968384431072026756),(557,123709689569481),(558,571992890830880815),(559,314456416978594864540265103366),(565,6862981519123384008744),(566,13153763368),(577,120960574890131),(580,2398355985748178935849),(581,1139528367697559616),(589,7932924194548750532648),(590,999917878961709188),(593,8043753310768959438996),(594,572025876515356719),(595,572024229865324591),(603,47834259382294),(604,563003284634574889),(605,37782141844153106822406162),(606,1787959291387576345),(607,4612235514761699729416),(609,138542827626549),(610,15973408808),(617,139100905914420),(624,13289054248),(628,864775246732394560),(630,68726724984885),(631,81373725884456),(633,107760528621621),(634,314474551271816547086895587374),(635,116556353568855),(639,563017027993190445),(642,7896161336632739307584),(644,50583239622709),(649,76775054659769705311027350),(652,1139542110049198132),(666,16979959848),(669,959377229937647669),(670,968391028141760564),(675,120),(676,4685756755037546512428),(682,120411020501140),(684,10000318516),(695,238718269719232517),(701,792728653314195496),(704,2576175536109233895133781820915756),(713,68726725288021),(714,14295277608),(719,572025876515315765),(721,3136270780844275187716),(725,11953909041263882600452),(735,990910129816936500),(741,4575283464424686731308),(743,1134960438116098101),(757,1144033067037958297),(774,4685968437415044980791),(785,4575224925327924543566),(788,139099228020788),(795,563009882509713444),(797,1824008432324231172),(800,17281444704722641977908873823422398468),(814,38388006891177951707627582),(817,628941248031092350388593606804),(820,139102651064521),(823,972865490711134248),(824,97868145918004),(829,139101375668276),(832,17114800353),(833,1013430326977044532),(836,3837161484502868107269),(844,4686036001855554265096),(845,213856219611140),(847,436900845800923153),(848,218254266122244),(849,68725651243061),(851,222652312633348),(853,224851335888900),(856,3318025),(859,3318031),(861,3252503),(862,4575283472122610548780),(863,123705863905296),(864,3350807),(865,46733271146501),(870,2361467000100808409132),(871,3318049),(874,3219749),(875,3252517),(878,9298113876332685008950),(879,69825498570814),(880,3252519),(881,66525352763409),(883,216057927548972),(885,1144053407936053374),(887,222105241501740),(888,224854020571180),(892,572010484828979255),(893,13490225285),(896,1148535566146781318),(898,4648863265240792809516),(901,1139534414206214216),(905,22972247214597134723883012),(906,3318085),(907,1139534415010627648),(911,3318087),(913,222657145061452),(914,14647120165776485146642),(915,217709342736460),(916,14757823148216879308818),(917,3252323),(918,3342435),(919,29017540449518823783596048),(920,3318097),(921,3219555),(922,3309667),(924,33539064520726),(925,12953329760),(926,15100813376),(928,3318109),(930,8302003217600370327684),(932,3318111),(933,76774611829776611520815157),(938,57179973853229),(939,2213848004917117394950),(943,47832917008403),(944,71934923550165873067368456),(946,53882311630898),(947,247727119248072708),(949,38385424153325907137044505),(953,35738288914449),(965,1008912430208385040),(967,7969961822624330858628),(969,69827377741871),(975,1013428127618637960),(997,139102718173331),(1002,139100905013300),(1003,15053106167432971141196),(1004,990895282383364229),(1006,139652406821065),(1008,35737819275296),(1009,1013428127752904905),(1038,1013427024415604872),(1046,3542202751401538994252),(1047,69827377741886),(1048,68010194893611054184792209),(1050,68725181620297),(1051,69825297276990),(1052,110511187443849),(1053,4026982453),(1056,118761685926095),(1057,2576009637332894140240437096529924),(1058,47832447057945),(1061,3837138962656105013255),(1062,51682885394454),(1065,34088551882774),(1067,6174728277),(1069,4612122915422750375961),(1074,3542202753600629358668),(1077,1315075283132653581),(1078,68725181521973),(1079,7969961814378463568007),(1081,69825297129519),(1082,314474552046647362073114656814),(1083,7083937073459135692840),(1084,972895731106521238),(1085,563003286044188745),(1086,270246217769164845),(1090,15838388277),(1091,240186664783530690872353038340),(1095,10268876852),(1100,3691421732),(1103,3320765255823988736044),(1106,824241199409233973),(1110,572010484829003831),(1111,999917328065290387),(1114,14832804046),(1122,391843407506776071),(1126,1315080231606091780),(1131,468412297619251205),(1135,100615582834820),(1136,57179503927313),(1137,119861063303365),(1138,1013430876733325513),(1140,117108257235078),(1143,1343597),(1144,69827377725500),(1148,571992890495336480),(1151,571992890495352870),(1154,4686035998007666155573),(1156,68725651284021),(1157,14295834788),(1158,562985691710398512),(1163,4685909891719199383577),(1164,572008834085085222),(1166,1013432526134952140),(1170,3320792278522472734724),(1171,16913105092),(1172,69827377635407),(1176,32989040255012),(1178,727940177163600655280634904581),(1179,892997),(1184,34088551882790),(1186,16980091054),(1191,3320765255824928448516),(1193,4612122903328927850521),(1194,14905541204447678767136),(1195,69827377856604),(1196,571992890495377446),(1198,900811739527299112),(1211,436889300727308296),(1212,436889300727308313),(1214,69825095983126),(1215,30240126844950),(1217,53332622778400),(1218,328789163828887577),(1219,572025876515356727),(1221,68723839262773),(1223,50583239565348),(1225,13221199957),(1228,4685909879623900274713),(1230,3579060193706555678737),(1231,391851654649405465),(1234,123709756711113),(1237,10133700633),(1238,68727664648261),(1239,4462657519994195737160312458649670),(1241,51682885427219),(1242,571987392802971689),(1246,116561655660693),(1247,314474552489423269086462836808),(1259,40134926139417),(1267,1139548159443697837),(1275,37783433336927844183842849),(1280,38388006895683750760710169),(1282,1499188),(1285,53332622934089),(1288,6174711827),(1290,999917878962200726),(1294,68727664451629),(1299,68725986992210),(1300,436884902009708561),(1301,16980295892),(1307,136904298913985),(1316,123709756727497),(1317,972895730301067411),(1318,118209782145156),(1323,414377900197355526),(1326,69826370822199),(1328,69827377872990),(1331,6124787450818182283312),(1332,100617260679191),(1333,972865490711134341),(1336,3136320334185749331972),(1337,68727731888181),(1338,123709353918617),(1341,468427692459982856),(1343,1013431976379195542),(1346,35736879570961),(1349,46733808074805),(1350,35738154639377),(1359,572025878663061551),(1371,69827377872958),(1377,1787959290313760772),(1379,69825498669118),(1383,34088551653395),(1385,53332421550148),(1388,2576088872447580480642132840857604),(1389,4575080794195117850668),(1393,7674750867053080780933),(1394,69822679752751),(1395,571992889958408224),(1396,7674750854956036792453),(1399,53332018831392),(1401,12953329680),(1403,990910129817329812),(1405,69827176046639),(1408,572025879132758064),(1409,122060220833993),(1414,22542136057861),(1416,14430052518),(1418,14352138882237063446572),(1419,69825297129531),(1420,15973671113),(1426,563017030140936269),(1427,247720521641435143),(1428,118211795820694),(1429,563003284903239712),(1431,7674566190327676338225),(1435,562985691710398505),(1438,68725584339012),(1439,1139540462862188716),(1440,562993938785738793),(1444,1824027674583752780),(1445,1783495277937418316),(1446,138544975421525),(1458,8191327264457543311495),(1463,936859236566179975),(1466,4464440855001540362265),(1467,8302034749398523125920),(1468,38083524775852071021019158),(1472,1013430327178879126),(1475,4685968442362645880865),(1478,8191327264458147291289),(1481,7969961822626344386713),(1493,1013428677710028948),(1494,139098422173749),(1499,69825297277007),(1500,8302034751048126169233),(1501,38387453493360987906490416),(1506,1144045711421718729),(1507,468414497984552977),(1509,563003285842878496),(1510,6376087637),(1516,572010485164662857),(1521,118209782268051),(1524,14295408774),(1528,2140029502325107499012),(1530,117106310848599),(1531,972895731106570390),(1536,4686035998007800373303),(1538,4685909879623900274705),(1548,247727118711201797),(1549,571992890830938160),(1550,13490380935),(1553,571992890495377430),(1554,495453138514878481),(1555,999919528296767623),(1571,972895731106128007),(1572,38386863166019934989246508),(1573,4685909891720541560857),(1579,1837528577726980174),(1580,38386715538020300621275180),(1594,53329065615377),(1596,118211795820692),(1597,65289927264453166841905286),(1598,572025879535558743),(1601,4575260957424149569584),(1606,549493036447866899),(1608,1143997876691714056),(1611,123709286195287),(1613,12839492372788973043793),(1614,123709421158521),(1619,59927410679853),(1620,69827377405997),(1624,217707195015209),(1629,40134926082070),(1630,391853303446970393),(1633,33539064520742),(1634,47832447000584),(1635,4501410923036805791794),(1639,47832447107091),(1643,88255421988844984502124548),(1646,139652338819167),(1649,53332421533776),(1650,57179973738535),(1651,1139534415213011077),(1652,37480759160173565156376652),(1658,4027015221),(1659,123709689569425),(1660,53332622811168),(1663,1697280620208058318852),(1670,495449290224042025),(1671,14905261978522136944672),(1672,3837359664329499680836),(1680,67103352950413652806238343),(1682,999917329071923353),(1686,314474552341826793549437788213),(1687,572024230133956687),(1697,15973531687),(1698,963883583378350217),(1700,968374537145335961),(1702,4612176960270029504558),(1706,218261246066738),(1709,7969961814378463568008),(1712,1842007985816510510),(1713,436884902143983641),(1717,69827377856572),(1718,162179173105668),(1724,17531453733450004876681220),(1727,1787976336301154310),(1732,8389091381),(1733,572014332650053680),(1738,35738289143849),(1739,68726725271643),(1744,68723839320109),(1753,563017031013433421),(1756,468414496575381521),(1758,4685909891720541642777),(1760,572025878663061566),(1767,47831507476487),(1768,57180980633648),(1777,1567320846489067599),(1779,69827176153135),(1780,35737685041193),(1782,15101305038),(1793,1819489987679658030),(1795,486445939729899561),(1801,17114259631),(1804,1783494178157273166),(1808,1139532215182164040),(1809,69825297080375),(1815,15101304956),(1816,30240126869509),(1823,10805780496),(1825,1819524076835184693),(1826,572016533283807279),(1832,53332488167441),(1836,819724955532304406),(1844,139101174472756),(1845,37782363340203724858834988),(1851,10773191302162571132932),(1855,122608030015634),(1856,16980222153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2603198 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1764580882d14c1 0x5e4364806f15f6 0x28742dd8835007a 0x2c3d985470c32) (w 0xa4002857f00c2 0xcac580835c80d3 0x70c4fb84a506b2 0x186450e806905f6)) (q (w 0x14014800b0b76 0x75a034c0610a8e 0x58c59e8179088a 0x1fcc3b381c900ca) (w 0x20d4436880101ce 0xeec0308069102e 0xa400585bb0afe 0x582005c547000a))) (q (q (w 0x37b405140619b12 0x32ec0868a7f17ee 0x2c00284cf08fe 0x1ecc01e815c80cb) (w 0x20ea01ec0050afe 0x1a66c48e31031e 0x1c143678b3702f1 0xa146aa406f8dde)) (q (w 0x1c70c8a7114e6 0x339401f844514ae 0x9545ba8985032e 0x20d42dd86e300de) (w 0x1a42a38d89034e 0x19401e88171922 0xa4002857f13ae 0x1e3da800b00e6)))) (q (q (q (w 0xa92005c7171029 0x1a014ccf517e2 0x1a82003c547042a 0x1eea01ec6e1126a) (w 0xdc3de403f975a 0x2612032c3bb0a8e 0x77c65881791b72 0x1a636585470b76)) (q (w 0x1a44c2822f1219 0x44401e81df1962 0x69c65e8dcf027a 0x194003406993ae) (w 0x1945fa800880cb 0x212037c547000e 0x2a34612877305f2 0x2162a385bb02de))) (q (q (w 0xca043c1350f59 0x1e1422a8bc706f6 0xf44139857a8067 0x351400681430902) (w 0x13843808e130bba 0x2560e58595098a 0x17bc2f88441165d 0x21e1b380868147)) (q (w 0x1e0a053c3670f59 0xca054c7e5010a 0x1df2019c5470b76 0xd9c0548033010a) (w 0x29a019c653010e 0x141dd8033012a 0x1c03280090952 0x362403440338a8e))))) (q (q (q (q (w 0xcc03985470b76 0x1bc00380050afe 0x339c3e58168800b 0x1e42003c4cf08fe) (w 0x22946ca4005800a 0x11d419e8c588067 0x943008843023e 0x362411c86bb0e56)) (q (w 0x186450e883b1132 0x38c441a89b50502 0x21d419e8756804b 0x362441a8619143a) (w 0x2044048880e80cb 0x1642a340698a8e 0x1ed2042c7b500df 0x11c3f9405980b2))) (q (q (w 0x6dc0f240878fd6 0x1eda04ac61915f6 0x11c3fc40a7841a 0x11c41140a99002) (w 0x329c27640b19032 0x83c44c40c785fe 0x21f460d40d19076 0xa540cd40d385f2)) (q (w 0x2c643f540d9825a 0x17e2078c4c50fce 0x1eb2079c5cb058e 0xc0467f410189c2) (w 0x179c06141119282 0xe40a0411f8bca 0x2c408412d8276 0x50e2a88af68017)))) (q (q (q (w 0x56e197823712b1 0x200c3f38007100d 0x1654241800e800f 0x379c6b181e882bb) (w 0x21cc19885f71ba2 0x58612b8e450bb2 0x380c44f8b490891 0x5d64d58b2882d3)) (q (w 0x125c29285831891 0x72460c8ad3092a 0x13843f4418d8ece 0x19a40c687b2831f) (w 0x4061d581008337 0x20520cdc7b10336 0x1fc421e818d1606 0xeac58c84e1178a))) (q (q (w 0x151c023819b1016 0xa0c0d2419b800a 0xcbc0d2c9590602 0x3c0088e76835b) (w 0x77c0ab827f0dae 0x89c2b686270792 0xc7c1b482830172 0x6b43f3895d000e)) (q (w 0x1c2c3fa8e21008e 0x1e4058547100e 0x6bc26680c115b5 0x125408685fb08e2) (w 0x20ec3b381c90ade 0xeac140826d0016 0x134407f87ec8173 0x3061d580470046)))))) (q (q (q (q (q (w 0x21dc3f6868b04f5 0x2e458c8bc509c2 0x1c1d58547008e 0x4f408688788173) (w 0x1e7c24a805b08e2 0x2c1ec845b06f6 0x208426b80231492 0x2e00383ab0172)) (q (w 0x99c3698b1506c1 0x5c03b85a31cee 0x4ec0a086b10072 0x1e0a03bc28302be) (w 0x155c27087ed0306 0x5bc07885d5170e 0x105c060818f00ee 0x1c00585470756))) (q (q (w 0x151c02c80050336 0x30740ae40078f6a 0x1e01f80068017 0xfe00583a91169) (w 0x1a03bc0050f61 0xa2c3d6400781a2 0x434268813d00b6 0x40403b405b9652)) (q (w 0x23c5264007800e 0x23e59484d10516 0x1e3dd8007037d 0x2e658881b30ed5) (w 0x2e42ea81b11261 0x1dc00389b51632 0x3061d584168173 0x34403780770172)))) (q (q (q (w 0x1eb40978be88173 0x127a068cb290286 0x22405140ff8aa2 0x10fc442843d0b86) (w 0x11c58c87dd0baa 0x1df40c087b30a8e 0x1ebc2a385bd18ea 0x3a0412140898f5a)) (q (w 0x1f943f6868b04f6 0xe4457186fa8147 0x10cc21e88af001e 0x11c58c87dd183a) (w 0x22405183ab0a8e 0x5cc0ba408981a2 0x1fb41c780fe8147 0x11fc01184d10146))) (q (q (w 0x162c0508c9a8147 0x187c32b858d19f2 0x7743968d630c02 0x117c142811d01aa) (w 0x2c3409d81410072 0x25543a087150352 0x1c044800502e6 0x4b2050c0b900ee)) (q (w 0x20dc15086a106ae 0x159c31185ff08ee 0x3cc0cb83e507ce 0x1cc43a486e103e2) (w 0x98c0b086ef03be 0x151c1418a850b7a 0x28405184a90f66 0x1c00280770112))))) (q (q (q (q (w 0x35b203bc06f0172 0x79c0f8884b00ce 0x7dc2a3825d0b7a 0x1c0c9811d0326) (w 0x6fc3dd80770172 0x73c66240078f76 0x200a03bc11712fe 0x2332044c80501c2)) (q (w 0x3542d540a18b46 0x1b6434d87150c76 0x5c01c80a10da6 0x1eca01cc13b0282) (w 0x1f402240a18046 0x255a022cae9001e 0x14846718a610bca 0xc30087250e52))) (q (q (w 0x7f436b81990e56 0xa046548d890472 0x18641d3883b1132 0x2b0c01d897e80fb) (w 0x8e46c481ab00c2 0x63403e403b9076 0x1ed203ec0071952 0x1ec403e805b80b6)) (q (w 0x16044ab407d800a 0x2adc4178ac70702 0x253c2b08bb68147 0x11d424b89ad003a) (w 0x289c29385930c6e 0x1864002807d0f66 0x23c3d6401d800e 0x1f600287b10f6a)))) (q (q (q (w 0x20bc047cd8909e9 0x741b3855f153e 0x76003820d000e 0x2e640280471019) (w 0x3462a3801d00b1 0x1ec43de803f0f59 0x1400e80d106ce 0x3fe004881681e7)) (q (w 0x74068822301e6 0x14a43eb401d8a8e 0xee1d3803a81a3 0x1ec2079c0c70c32) (w 0xea02dc00500b6 0xee06386191832 0xec02d80390f65 0x151c0028059000e))) (q (q (w 0x2d408f89568073 0x1ca41f4850714c2 0x18040bc89410e4a 0x1adc36786e1037a) (w 0x400a80190e5a 0x1bbc0ef81fd0006 0x22641d380f30de2 0x362406386190502)) (q (w 0x164246807d002b 0x1c00e80390a8e 0x1ec43ee87b48033 0x5424b8d2d0832) (w 0x194c41d80f30392 0x18da00ac54700b2 0x24a42fa80c310d6 0x298411a8bcd0ace))))))) (q (q (q (q (q (q (w 0x2bec2ec8de702f2 0x1b54373874d0d96 0x48435c86c10d76 0xc0008017027a) (w 0xe6c480c70c32 0x106411385e301e1 0x2adc5308865011e 0x194c29182210a56)) (q (w 0x151c02c8d89018e 0x125c2e28712802f 0xc00b8957131e 0x31c00c80150f66) (w 0x1400e8059000e 0x1ed2001c0390a8e 0x3d43f640158142 0x1f9a00bc8070ff6))) (q (q (w 0x6632987f501ce 0xd9c3d685450015 0x642a380350f66 0x2e1b38653002e) (w 0x208c3f6803f0011 0x1f9a00bc547100e 0x663fa880d026a 0x1ebc39d82870f79)) (q (w 0x5c01a80ff0032 0x142a383670016 0xe8a001c003003a 0x11e44be84b3022a) (w 0xa2005c3e90ac6 0x1d04005852d0d86 0x390c50e85c50e3e 0x186425288f11ad6)))) (q (q (q (w 0x14ec07f400b85f6 0x1edc3d88547006a 0x1c00e80030016 0x543d8400b800a) (w 0x5e01187b4802b 0x1b0c06384a50051 0x14005801505f6 0x743db80070006)) (q (w 0x5600487bc8007 0xc05c80b1002e 0x151c002801d0016 0x1400b87b08007) (w 0x16f41318b008017 0x31c14184a51cd6 0x5e17d85471212 0x1eb426b86530309))) (q (q (w 0x76c3b540198f6a 0xe9c00ec89900c2 0x186406380191c62 0x159a00cc0070006) (w 0x2adc3a48bcd0bae 0x8e36686ef105e 0x2c045308db31059 0x16f401182550bb2)) (q (w 0x151c6c480c70c32 0x38c44da801c8047 0x5c011801d818e 0x15fc00580191006) (w 0x2e0038003000a 0x4ec14280d5198d 0x156c5a585850d42 0x19c02f8a611b66))))) (q (q (q (q (w 0x1b3404a85d9094e 0x16f46c480c70146 0x1edc2a38619059a 0x2c0038003014e) (w 0x2e0038003003a 0xf200bc2fb0531 0x1cb464686a700ce 0x16f437786f103be)) (q (w 0x186450e8dcf1b12 0x36cc39740198a8e 0x1764253856500da 0x9e400c87930292) (w 0x16f46e78d89002e 0x1dc30c8547143a 0x740478dc0802f 0x2c00b8a9f0266))) (q (q (w 0x2e0018007000a 0x12d200bc54700b2 0x1cf45bb855714d2 0x1dc3d684f305f6) (w 0x274303847100ae 0x269422d854511ca 0x3fc00184e3071a 0x151c0058017006a)) (q (w 0x12dc62b4019800e 0xa1408686ab109a 0xa8401986890bfe 0x16f46e784ed0d46) (w 0x7613182fb0a8e 0x6600280190f61 0x8e2a38009052d 0x262c4a9801d0fd9)))) (q (q (q (w 0x1c00180170032 0xa61148044803b 0xa94019c1911215 0x5c00580190046) (w 0x79c01e8cb08073 0x221a01dc5470b7a 0x17fc01d80670272 0xcc6e7811d0546)) (q (w 0x69c13e82f710b6 0x1400e87b70072 0x5c00580190046 0x143d880070006) (w 0x121c3f140038f22 0x1626b87dd06ee 0x692003c0df0005 0x78a005c32f01a6))) (q (q (w 0x5e33781250252 0x66437849b1ab5 0x35245c9802f059d 0x72c0958be30312) (w 0xc26d8547008e 0x740c58018803b 0x2c3d6800309b6 0xa005c547008e)) (q (w 0x1ebc0c58017802e 0x1ed4005800309b6 0x2e3db87b500de 0x10e46a2830b03e5) (w 0x72c26284e106d2 0x1e00387b68033 0x1eca00cc1230031 0x2c3db8035000e)))))) (q (q (q (q (q (w 0x10dc25140078a8e 0x2104623800f11d2 0x16543da84d508fe 0x643d6400b8006) (w 0xc109800b0952 0x151c00f84c30017 0x285200cc54700b2 0x155c66e801d89aa)) (q (w 0xbcc0ad82330cc2 0x43406988ff0542 0xa04003800310a6 0x64005832f0ca6) (w 0x1ed426a80168017 0x151c5fa8084802f 0x15409880da8033 0xc09b85bb08a2))) (q (q (w 0xfe200fc547000e 0x151c003801f0b76 0x8e00587ae803f 0x2c042801f0f61) (w 0x6600182130032 0x6440081230fc9 0x1ef200fc4a90016 0x6400f87ad0236)) (q (w 0x7e00182130006 0x2a408d80ef103d 0x151c00c801f010e 0xdca005c00b0006) (w 0x5f419382f10d1e 0x15fc305882f1076 0xc2a3855f0ca6 0x7e01b85468033)))) (q (q (q (w 0x2e00182130016 0x2c0be80170005 0x1fd2005c0030046 0x1d2c60087f7085e) (w 0x1c3da85470012 0x21cc08840178016 0x157c3af85bb07f2 0x8e1978547000e)) (q (w 0x59c2928231113d 0x2dc2dd84510dbe 0xc04563802300d2 0xcbc0698c2311fe) (w 0x5c3dd80890dd6 0x2400181370a0a 0x2c003857f0502 0x243a540178a8e))) (q (q (w 0x101c4df40238a8e 0x1fdc3fc84730216 0x8e01186190b3e 0x56c12782331775) (w 0x2dc0c8828303d6 0x1be40d9880f1132 0x1bac19780d311fe 0x25c01187bb0916)) (q (w 0xc09b80170776 0xa040058009000e 0xf7c04840178a8e 0x1c00180170047) (w 0x151a00bc5470016 0x1a017c00b002a 0x5c3da86330032 0x5e005819f005e))))) (q (q (q (q (w 0x2440b8223103d 0x662a3800b000e 0x1c0018023002d 0x200200bc5470016) (w 0x2440b86eb0b9e 0x24143f4402f8a8e 0x2c00b80d70fca 0x2c01780070abe)) (q (w 0x2c0cf87b5000e 0x6600f8018805f 0x151c005800901e9 0x7c11187e8803f) (w 0x5c00580070032 0x2c01187b5005e 0x1e0018547000e 0x1eda005c0c505c1))) (q (q (w 0x5e00187bb047a 0x155c2c6844107c1 0x3ac07b842b0996 0xc0a8816d029e) (w 0x16472c87ae8033 0x151c2548019021a 0x6404684528033 0x3043fd40198006)) (q (w 0x12a400c87ed0162 0x301471f40198a8e 0x38fa00fc0070006 0x155c00f87e70d3e) (w 0x311c474801d029a 0x396200fc00308fe 0x643d7801f021a 0x16400c85470082)))) (q (q (q (w 0xb5a00cc5470952 0x1cb424a8de30eca 0x38c405584771422 0x1346b088110e86) (w 0x26d4197898b0912 0x1fb405887fb0502 0x151c00384a90006 0x135426f8040803f)) (q (w 0xc00f80190047 0x3ec2aa40198a8e 0x151c02380030afa 0x3494095847f17ee) (w 0xf8200fc0190006 0x2d941d685130862 0x4ac2a380470102 0xbe40b4402f8006))) (q (q (w 0x2b9c3be8a2919f2 0x2f471f4033800e 0x52c0b68033006b 0x145c074800f011a) (w 0x155c2be8b170a06 0x4ac0238b8d17ee 0x6401785470006 0x1c031877c805f)) (q (w 0x121c41c814b006a 0x64001812b005e 0xdec24a87b2805f 0x1324289847105be) (w 0x3ac07b842b001e 0xbc2a380470006 0x7c00c80030256 0x151c00f80410f5e)))))))) (q (q (q (q (q (q (q (w 0x94422e40198f6e 0x64037401f800e 0x6401180028033 0x1d5a00cc7b70a8e) (w 0x8e0038de9003e 0x5340868e5900b1 0x5fc26d85470952 0xa017c0030032)) (q (w 0x5ec1f94033848a 0xc0bf84db1062 0x80c20a8b3e806b 0x348473f83f30402) (w 0xd404d800d020a 0x152c010816b02ca 0x52c0408c7a8043 0xc095817f09b6))) (q (q (w 0x1eea01ac019005e 0x1c178802105f6 0x136c095814b1702 0x1eea010c00302fe) (w 0x7c3d887b300ca 0x98c0674037800e 0xdf46f1882d03da 0x1ec43d98a8b0a12)) (q (w 0x7f439f80370c66 0xa0c6f482a10046 0x12a4001812b0afe 0x842a38007003e) (w 0x640178033006a 0x1d14001401f80de 0x8e470877c8043 0x136c0a880790f62)))) (q (q (q (w 0x3c010812902fe 0xc07580f7000e 0x663d78019003e 0x642a385bd000d) (w 0x11c26f85ea8033 0x860018547003f 0xbe01080410a8d 0x23a45fb86630039)) (q (w 0xce26a847f188e 0xd600184d501b9 0xc2a380470065 0x135423f8c47006a) (w 0x96a019c57f0006 0x135400e87b71702 0x311c06e80330006 0x7600184d508fe))) (q (q (w 0x6400b802f805e 0x7600e87b2802f 0xc09b80250f61 0x1c00e80210952) (w 0x151c2548059002e 0xbc3db40178f5a 0xfcc05680ca803b 0x2f8c1d88275009e)) (q (w 0x3c67b8a4b01b2 0x29ac0a8886f0136 0x740c584db1702 0x4ac00c8021000e) (w 0x1ec200bc003002e 0x1c00b85c10042 0x2fd43da40178a8e 0x14400cc0170a8e))))) (q (q (q (q (w 0xcac2908380803b 0x370463e88f11ad6 0x743d6402185f6 0x5e00b87b4803b) (w 0x26d42af89b30975 0x3b40014025800e 0x2de408c84ba805f 0x20ec00380fd0502)) (q (w 0x2f2c1f54025804a 0x1c40bb8b2b07da 0x1a6c11586c703ca 0x333c4a081970d56) (w 0x4dc01281b503c2 0x1c14088c50006 0x961a98017005e 0x77c3958c8d0975))) (q (q (w 0x3f430c89b51b12 0xb2019c017000e 0x139c00388e10a8a 0x3b43de86850006) (w 0x943db80330006 0x763d68019003a 0xb3459282d902e1 0x4dc30c8a9f0abe)) (q (w 0x1c02e81a70006 0x260c0498176804b 0x11440038003026e 0x13dc00b402d80ba) (w 0x87200ec547003a 0x15544714033830e 0xde2a2824c806b 0xbc22882830381)))) (q (q (q (w 0x69c00e82b50042 0x6400380170f6e 0xb441938d948043 0x3c303881d0092) (w 0xc41cb84a111be 0x7407d8a750a8a 0x139c00c82fb000e 0xba010c0030042)) (q (w 0xf42011c0070046 0x2c170826f0932 0x49c0a2800f014a 0x1ebc01980bb0106) (w 0x9401685570f7a 0x8c05e802f0032 0x8400d801d0426 0x3ec2a380170f6e))) (q (q (w 0x6c274400b8006 0x2c00e800302a6 0x662a380170042 0xd401b86e30f09) (w 0x3ec53a81530032 0x139c2a3801d000e 0x1ecc01080030016 0x2e2a380170036)) (q (w 0x151c00185c101d9 0x1ecc001c00b000e 0x5a003c0170446 0xc00387b7192e) (w 0x13bc13040038a8e 0x14f423f84d50572 0xec43c740078006 0xc059400b988e)))))) (q (q (q (q (q (w 0x2b641a84017840a 0xb142eb87390086 0x306c4be899f159e 0x2bc08b832f075e) (w 0x138c1f1401984c6 0x1eea00dc003071a 0x1eba00ec0030552 0x140c432402182aa)) (q (w 0xc2024023889a 0x3c2868c26804b 0x1ec29e82af07e6 0x1e4400384d50b7e) (w 0x1e3da80030806 0xae415982f1053d 0xb60018403003a 0x740168c010f31))) (q (q (w 0xa4c3db4007800e 0xc1894007800e 0x238a003c007005b 0x311c00784370016) (w 0x14f417584d508fe 0x72005c7b50006 0x12e444f402f9802 0x86428e85210096)) (q (w 0x37041998335164a 0xbc3fe84e90b82 0x7430c848d0abe 0x17e2017c0030572) (w 0x306c15682f51a9a 0x158c2ec826306c2 0x16f44178ab70aae 0x106432986330d22)))) (q (q (q (w 0xae45d5868307e6 0x7401787b709ce 0x1ebc3dc8003065e 0xb43c880070016) (w 0x169c0ce85a8800f 0xc201801d0c66 0xae420182b30017 0x94c0fc402d8006)) (q (w 0x29ec393872300d6 0x14744d7402f9a22 0x24942ae8247073a 0x381c2e2802f11ae) (w 0x98c228805d1682 0x3b42e082b9091a 0x74003802d00b2 0xc116402f8006))) (q (q (w 0x2ee2017c02f0063 0x15d4470877d19ee 0x139c5d583f30f7a 0x3b42e086830572) (w 0x1c016802f0f6e 0x1e3c887b90006 0x1ed2016c3cf1009 0x11aa017c003079e)) (q (w 0x174c17482010436 0x2c236840d0496 0x100c00e86330b4e 0x23e402c400b8006) (w 0x6c14d403384c6 0x201a01ac01d0c66 0x1092016c003005a 0xc0588c1b020e))))) (q (q (q (q (w 0xb45ba8191005e 0x98c0198173006a 0xb600381370016 0x21140b98019013d) (w 0x2c003801d005a 0x41c63c87b08033 0x2d2a016c7b50006 0x280410c81bb1afe)) (q (w 0x1bc2017c00311e2 0xbc2c180d11c46 0x51c22889791682 0x186425f81490d32) (w 0x11fc01285bd00e6 0x6401687b5003a 0x9602c80070016 0x5aa00dc01b0f61))) (q (q (w 0x169449382250822 0x41c00e8633071a 0x3243d8802d8006 0x2c4ce87af15e6) (w 0xc00c8007004a 0xb4132878a805f 0x1fec48580c90322 0x18cc00d8003100e)) (q (w 0x6401785bd003a 0x9465e800b000e 0x1eb43dc80070016 0x1eba003c003140a) (w 0x4c003400b946e 0x664778956800f 0x71426984090409 0x1fc0fa80f90642)))) (q (q (q (w 0x71c269401b8006 0x3c04581a301f2 0x3e00182af0036 0xc20186290f75) (w 0x1c319823e8037 0x261c36e401d8006 0x6a012c63311e2 0x1e443da83df003a)) (q (w 0x1ed400f87908037 0x13fc17a80a2803b 0x1eec1978619004a 0xc8a00fc0070b7a) (w 0x343443d8835084e 0x7c40b80b904c6 0x7e00380090f76 0x299a012c0070f65))) (q (q (w 0xc141be8cc30366 0x1b7c70387550d7a 0x114405f82631b2a 0xc1978ac70f62) (w 0x7c01285bd0c66 0x1eb402c801b003a 0x6e3c880310f72 0x763d1802b0ff9)) (q (w 0x1fa417786dd10ad 0x7e2548007115a 0x2400f8223102d 0x7e3dc801b000e) (w 0x2004248893712ad 0x68407084730012 0xac245857f0fee 0x1e4400180070952))))))) (q (q (q (q (q (q (w 0x7c00e801f0036 0x245c40b401b8006 0x312c0ec401d8012 0x2400e807510ae) (w 0x1fa46de87f2803b 0xfca00ec009003a 0x1b840de4017802e 0xc147118cc31696)) (q (w 0xc10585270a4a 0x163c2b083f6803f 0x2b94089801f0b16 0xcbc47c813b06be) (w 0x7e012805902e6 0xb043aa841f0bb5 0x16f41318d6304a6 0x1db468789990fc2))) (q (q (w 0x7c5938b0d0212 0x6c00e87ad02e6 0xc0ac401d800e 0x560038014803f) (w 0x7e012801f0f75 0x6ec35085e70199 0x15245a58acf156e 0x16f408185c51402)) (q (w 0x1eec30c88f112ae 0x29c4249402d8006 0x2c9c2c58aef0ac2 0x2d34016402f961a) (w 0x6c00e8025003e 0x7e00380090f7a 0x1564001840308d5 0x279c016c20504d6)))) (q (q (q (w 0xacc1558605051e 0x100c28e87d50f5e 0x19ec01640338006 0xaac147849706f6) (w 0xcc3d78e690566 0x1c9a016c0030806 0x1ec43ee8419097a 0x1c0048b0d0132)) (q (w 0x33a2019c5250a3e 0x2c643ee85d50832 0x58c21181cc806b 0x1ec4039897703a2) (w 0xcc2c18587006a 0x147400380091456 0x147c31985250b7a 0xa2019c0030faa))) (q (q (w 0x17dc0ea824f001a 0x2c442ea85e107e2 0x112c3d88b190fba 0x1df451585bd089e) (w 0x7c01680331ca2 0x7401280070012 0x264c5b7400d8036 0x2c4421985e103aa)) (q (w 0x28ac3d88b190fba 0xb40198e510efa 0x940038009003e 0x335a014c01b003a) (w 0x33a436b85d51a86 0x58c2ad8b4b0736 0x1144505897717b2 0x18cc006802900e6))))) (q (q (q (q (w 0xcc017816d0b7a 0x9400e801f005a 0x243de80030036 0x4c3dc87ad000e) (w 0x1c4de82b28013 0xc158400d8006 0x76001828e8037 0x146200fc0030609)) (q (w 0xc33840258006 0xb60018a048053 0x223a017c0030431 0xc23640338006) (w 0xde0018402806b 0x8fa015c0030055 0xc10840398006 0xee00487b68007))) (q (q (w 0x169c00786470019 0x247424e400d806e 0xcc26d87d902f6 0x87c00c400f9062) (w 0xcbc00480070f66 0x8601087ba8033 0x1c64e40338076 0x6d4107801e807b)) (q (w 0x3200fc1e503ce 0x194c003879d000a 0x6a01fc7bb0076 0x71c47f894504fe) (w 0x18342ea85b30366 0x26f4006837b0f32 0x194c0038005006a 0xec3dd8155006e)))) (q (q (q (w 0x1401c400d807e 0x194c003800d0c66 0x7400d400d8076 0x8c48c401b840a) (w 0xec40d983c507e6 0x175c2d885b30736 0x35e200ec4a90baa 0x7412f83af14ba)) (q (w 0x16ec010832f1c8a 0x170c00680090f62 0x10341cc801106f6 0x1400380370b4e) (w 0x3601a803b0ca6 0x16cc1d881c7002d 0x71c00d40118b62 0x9040f54017804a))) (q (q (w 0x14d4008801706d2 0x26f4072800d104a 0x169c2068399004e 0x194c0028007006e) (w 0xafa006c0350076 0x148c2dd8d2f18b2 0x255c3fb87f50a56 0x4630c80070032)) (q (w 0x6cc00888ff0ff9 0x81c014836904fe 0x3431985d303fe 0x169c01a85c3081a) (w 0x39400289bd0006 0xec3298007006e 0x143d840038952 0x3601d8653000b)))))) (q (q (q (q (w 0xbc426d8e2f001d 0x1b8c35f877d1b2a 0x1e44001832f0076 0x3e00987b9001a) (w 0x6e458b8c8314ad 0x1cc4c28053003e 0x16f46ca87b3000a 0xec3298009000e)) (q (w 0xc0078263065e 0x11146c5400f8a8e 0x3e00780328023 0x5e367817913ad) (w 0x6612e82550ddd 0x5e430082bb027d 0x29c439386cb0c3e 0xd040ca844d0d42))) (q (q (w 0x26140dc81b50dde 0x1cc00c801116ea 0x4f2008c5bd002e 0x235c1e3401b821e) (w 0x14320800100d6 0xe0428586010512 0xab4390872d1c0e 0x36841b082f501c6)) (q (w 0x2c042ec85571b2a 0x16f455b8691105e 0xec25486530c16 0x98c19783530c66) (w 0x151c00786190006 0x5c39a80108003 0x17942f38760800b 0x20bc32e85d51b2e)))) (q (q (q (w 0x16f430c84bf156e 0x180415b81e48023 0x1b2436787330032 0x52401781790a0e) (w 0x10a419986190b7a 0x12fc34c80110666 0x238403989d70292 0x1c3fb802b0f3a)) (q (w 0x430c84a90012 0x34001800f0b7a 0x5e0188790800f 0xccc039801b0009) (w 0x238400b80730022 0x242de800d000e 0x400780030952 0xec000800b0f72))) (q (w 0x401e803a8003 0x54000c0130f72 0x1a043de40038f72 0x1eb400080030076) (w 0x5a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h51 h58 h59 h64 h79 h92 h114 h116 h120 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2603198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4078,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z176,(R u57 Z1239 57),(R u121 Z2096 121),Z3296⟩,⟨Z501,(R Z1521 u14 14),Z2275,Z3608⟩,⟨(R u78 Z817 78),Z1730,Z2437,Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4139,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u57 Z3118 57)⟩,⟨(R (R Z272 u5 5) u14 14),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2166 u122 122),Z3321⟩,⟨(R Z538 u15 15),Z1544,Z2332,Z3651⟩,⟨(R u114 Z922 114),Z1774,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z3931⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),Z2011,Z3186⟩,⟨Z373,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2205,Z3430⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1580,Z2366,Z3747⟩,⟨(R (R Z962 u17 17) u51 51),Z1825,Z2667,Z4018⟩⟩,⟨⟨Z150,Z1199,Z2048,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z446 65),(R u85 Z1481 85),Z2259,Z3501⟩,⟨(R u78 Z718 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2390,Z3817⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1869 u116 116),(R u115 Z2851 115),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨Z180,(R u57 Z1251 57),(R u121 Z2109 121),Z3303⟩,⟨Z505,(R u78 Z1529 78),(R u37 Z2284 37),Z3612⟩,⟨Z821,Z1749,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1130 21),(R u37 Z1973 37),(R u121 Z3138 121)⟩,⟨(R u78 Z287 78),Z1322,Z2170,Z3326⟩,⟨Z547,Z1554,Z2343,Z3666⟩,⟨Z926,(R u115 Z1797 115),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),Z2020,(R Z3205 u122 122)⟩,⟨Z402,(R (R Z1389 u92 92) u123 123),(R Z2220 u123 123),Z3470⟩,⟨(R Z612 u92 92),Z1588,(R u78 Z2370 78),Z3755⟩,⟨Z970,(R (R Z1842 u44 44) u164 164),(R u56 Z2769 56),Z4024⟩⟩,⟨⟨Z156,Z1203,(R Z2058 u120 120),Z3247⟩,⟨Z455,(R u85 Z1488 85),Z2263,Z3519⟩,⟨(R u78 Z722 78),Z1641,(R Z2406 u15 15),Z3822⟩,⟨Z1027,(R u37 Z1879 37),(R u56 Z2869 56),Z4054⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z184,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3312 u120 120)⟩,⟨Z516,(R u78 Z1536 78),(R u101 Z2311 101),Z3635⟩,⟨Z883,(R u114 Z1754 114),Z2465,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1141 21),(R u101 Z1986 101),(R Z3155 u117 117)⟩,⟨(R u78 Z293 78),(R Z1339 u122 122),Z2188,Z3357⟩,⟨(R Z559 u79 79),Z1562,(R Z2353 u14 14),Z3694⟩,⟨(R Z930 u81 81),(R u115 Z1808 115),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R u56 Z2028 56),(R Z3210 u122 122)⟩,⟨Z406,(R Z1393 u123 123),Z2251,Z3475⟩,⟨(R Z616 u92 92),(R Z1603 u79 79),(R u78 Z2374 78),Z3767⟩,⟨(R u115 Z981 115),Z1848,(R u114 Z2798 114),Z4033⟩⟩,⟨⟨Z160,Z1219,Z2064,(R Z3258 u123 123)⟩,⟨(R u78 Z491 78),Z1500,Z2267,Z3525⟩,⟨Z795,(R Z1654 u92 92),Z2413,Z3854⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1895 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4124,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1104 85),Z1958,(R u57 Z3106 57)⟩,⟨Z189,(R Z1282 u81 81),Z2144,Z3317⟩,⟨Z528,(R u78 Z1540 78),(R u101 Z2320 101),Z3642⟩,⟨(R (R Z906 u17 17) u50 50),(R Z1760 u97 97),Z2484,Z3925⟩⟩,⟨⟨(R u1 Z90 1),(R Z1154 u151 151),(R u101 Z1996 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z333,Z1353,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3424⟩,⟨Z570,(R Z1576 u15 15),(R u78 Z2359 78),Z3742⟩,⟨Z944,(R Z1813 u97 97),(R (R u115 (R Z2646 u113 113) 115) u123 123),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z139,(R u56 Z1192 56),Z2033,Z3231⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),Z2255,Z3495⟩,⟨(R (R Z670 u69 69) u79 79),Z1614,Z2383,Z3810⟩,⟨Z990,(R Z1865 u116 116),(R u56 Z2815 56),Z4039⟩⟩,⟨⟨Z172,(R Z1230 u120 120),(R u57 Z2076 57),(R Z3263 u123 123)⟩,⟨(R u78 Z497 78),Z1511,Z2271,Z3598⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1658 u92 92),Z2425,Z3871⟩,⟨(R u21 Z1046 21),(R u37 Z1907 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4103,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R Z1931 u166 166),(R u121 Z2940 121)⟩,⟨Z177,(R u57 Z1242 57),(R u121 Z2100 121),Z3297⟩,⟨(R u78 Z502 78),(R Z1524 u14 14),Z2276,Z3609⟩,⟨(R u78 Z818 78),(R (R Z1733 u33 33) u50 50),Z2439,Z3902⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R Z3129 u53 53)⟩,⟨(R u78 Z284 78),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2167 u122 122),Z3322⟩,⟨Z541,(R u78 Z1545 78),Z2335,Z3661⟩,⟨Z923,(R (R Z1788 u33 33) u51 51),(R u114 Z2586 114),Z3937⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1166 85),Z2016,Z3188⟩,⟨(R Z376 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2211,Z3447⟩,⟨Z595,Z1583,Z2367,Z3749⟩,⟨Z967,Z1831,Z2753,Z4019⟩⟩,⟨⟨Z151,(R u56 Z1200 56),Z2050,Z3239⟩,⟨(R u65 Z447 65),(R u85 Z1482 85),Z2260,Z3505⟩,⟨(R u78 Z719 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2394,Z3818⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1870 u116 116),(R (R Z2856 u117 117) u120 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),(R u101 Z1936 101),Z3052⟩,⟨Z181,(R Z1256 u17 17),(R Z2112 u97 97),Z3306⟩,⟨Z509,Z1530,(R u37 Z2287 37),Z3613⟩,⟨Z822,(R u114 Z1750 114),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R u37 Z1974 37),(R u121 Z3143 121)⟩,⟨(R u78 Z288 78),(R (R Z1336 u92 92) u122 122),Z2181,Z3327⟩,⟨Z548,Z1557,Z2346,Z3668⟩,⟨(R u114 Z927 114),(R u115 Z1799 115),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2022,(R Z3206 u122 122)⟩,⟨Z403,(R (R Z1390 u92 92) u123 123),(R Z2221 u123 123),Z3471⟩,⟨Z613,Z1592,(R u78 Z2371 78),Z3756⟩,⟨(R u115 Z971 115),(R (R Z1843 u44 44) u164 164),(R (R Z2778 u50 50) u53 53),Z4025⟩⟩,⟨⟨Z157,Z1213,(R Z2060 u120 120),Z3251⟩,⟨(R u78 Z486 78),(R u85 Z1490 85),Z2264,Z3521⟩,⟨(R u78 Z723 78),Z1642,(R Z2408 u15 15),Z3823⟩,⟨(R Z1036 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2871 56),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4121,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1084 21),(R u101 Z1940 101),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨Z185,(R u121 Z1274 121),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R Z3314 u120 120)⟩,⟨Z520,Z1537,(R u101 Z2313 101),Z3637⟩,⟨Z894,(R u114 Z1755 114),Z2474,Z3922⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),(R u101 Z1987 101),Z3158⟩,⟨(R Z296 u69 69),(R (R Z1340 u92 92) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3359⟩,⟨(R Z560 u79 79),Z1566,(R Z2354 u14 14),Z3697⟩,⟨Z936,Z1809,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1188,Z2029,Z3211⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),Z2252,Z3488⟩,⟨(R Z617 u92 92),Z1606,(R u78 Z2375 78),Z3769⟩,⟨(R u115 Z982 115),Z1849,(R (R Z2803 u117 117) u120 120),Z4034⟩⟩,⟨⟨Z161,Z1220,(R u57 Z2067 57),(R Z3259 u123 123)⟩,⟨(R u78 Z492 78),Z1501,Z2268,Z3545⟩,⟨Z796,(R Z1655 u92 92),Z2414,Z3866⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u56 Z2882 56) u184 184),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u57 Z3111 57)⟩,⟨Z190,Z1288,Z2152,Z3318⟩,⟨Z532,Z1541,Z2325,Z3644⟩,⟨(R (R Z908 u17 17) u50 50),Z1765,Z2485,Z3928⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),(R u101 Z1997 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z352 u69 69) u79 79),Z1355,Z2198,Z3425⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1577 u15 15),Z2361,Z3743⟩,⟨Z953,Z1818,(R u56 Z2664 56),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z141,Z1193,Z2042,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),(R u21 Z1461 21),Z2256,Z3496⟩,⟨(R u78 Z698 78),Z1620,Z2385,Z3811⟩,⟨Z992,Z1866,(R (R Z2832 u51 51) u53 53),Z4040⟩⟩,⟨⟨Z173,(R Z1231 u120 120),(R u57 Z2080 57),Z3291⟩,⟨(R u78 Z498 78),Z1513,Z2272,Z3602⟩,⟨(R u78 Z814 78),Z1712,(R Z2430 u79 79),Z3895⟩,⟨(R u21 Z1050 21),(R u37 Z1908 37),(R u57 Z2924 57),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨Z178,(R u57 Z1245 57),(R u121 Z2102 121),Z3300⟩,⟨(R u78 Z503 78),(R Z1525 u14 14),(R u37 Z2278 37),Z3610⟩,⟨(R u78 Z819 78),(R (R Z1735 u33 33) u50 50),Z2444,Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4165,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u37 Z1971 37),(R u121 Z3132 121)⟩,⟨Z285,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2168 u122 122),Z3323⟩,⟨Z542,(R u78 Z1546 78),Z2340,Z3663⟩,⟨(R u114 Z924 114),(R (R Z1791 u33 33) u51 51),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3938⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1167 85),(R u56 Z2017 56),Z3198⟩,⟨Z400,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2217 u123 123),Z3449⟩,⟨Z600,Z1584,(R u78 Z2368 78),Z3752⟩,⟨Z968,(R (R Z1839 u44 44) u164 164),(R u56 Z2767 56),Z4022⟩⟩,⟨⟨Z154,(R u56 Z1201 56),Z2052,Z3245⟩,⟨(R u65 Z449 65),(R u85 Z1484 85),Z2261,Z3506⟩,⟨(R u78 Z720 78),Z1634,Z2399,Z3820⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1873 37),(R u56 Z2862 56),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z182,(R u121 Z1265 121),Z2117,Z3309⟩,⟨Z512,(R u78 Z1532 78),(R u101 Z2304 101),Z3632⟩,⟨Z823,(R u114 Z1752 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),(R Z1983 u167 167),(R u121 Z3144 121)⟩,⟨Z289,(R (R Z1337 u92 92) u122 122),Z2183,Z3328⟩,⟨Z554,Z1558,(R Z2351 u14 14),Z3670⟩,⟨(R u114 Z928 114),Z1800,(R (R (R u114 Z2593 114) u116 116) u122 122),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1171 85),(R u56 Z2023 56),(R Z3207 u122 122)⟩,⟨Z404,(R (R Z1391 u92 92) u123 123),(R Z2222 u123 123),Z3472⟩,⟨(R Z614 u92 92),Z1597,Z2372,Z3757⟩,⟨(R u115 Z972 115),(R (R Z1844 u44 44) u164 164),(R u114 Z2796 114),Z4031⟩⟩,⟨⟨Z158,Z1214,(R Z2062 u120 120),Z3252⟩,⟨Z488,(R u85 Z1493 85),Z2265,Z3522⟩,⟨Z777,Z1647,Z2409,Z3824⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1889 101),(R u56 Z2875 56),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨Z186,(R u121 Z1277 121),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R Z3315 u120 120)⟩,⟨Z521,(R u78 Z1538 78),(R u101 Z2316 101),Z3639⟩,⟨Z895,(R u114 Z1757 114),Z2479,Z3923⟩⟩,⟨⟨Z87,(R u21 Z1143 21),(R u101 Z1988 101),Z3168⟩,⟨(R (R Z326 u5 5) u15 15),Z1341,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3372⟩,⟨(R Z564 u79 79),Z1571,Z2356,Z3701⟩,⟨Z941,(R u115 Z1810 115),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1189 56),(R u56 Z2030 56),Z3225⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),Z2253,Z3489⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1608,Z2376,Z3773⟩,⟨(R Z983 u81 81),Z1853,Z2806,Z4035⟩⟩,⟨⟨Z163,Z1222,(R u57 Z2070 57),(R Z3260 u123 123)⟩,⟨Z495,Z1504,Z2269,Z3547⟩,⟨Z797,Z1656,Z2416,Z3868⟩,⟨(R (R Z1041 u92 92) u116 116),Z1905,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4131,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u57 Z3112 57)⟩,⟨Z191,Z1293,Z2158,Z3319⟩,⟨(R Z533 u15 15),(R u78 Z1542 78),Z2329,Z3645⟩,⟨Z920,Z1770,Z2486,Z3929⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),(R u101 Z1998 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z353,Z1358,Z2200,Z3427⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1578 u15 15),(R u78 Z2362 78),Z3745⟩,⟨(R (R Z959 u17 17) u51 51),Z1819,(R u56 Z2665 56),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z148,(R u56 Z1195 56),Z2044,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z441 65),(R u21 Z1462 21),Z2257,Z3498⟩,⟨(R u78 Z700 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2387,Z3814⟩,⟨Z1001,(R Z1867 u116 116),(R u115 Z2849 115),Z4041⟩⟩,⟨⟨Z174,(R Z1232 u120 120),(R Z2086 u33 33),Z3293⟩,⟨Z499,Z1515,Z2273,Z3604⟩,⟨(R u78 Z815 78),Z1723,(R Z2432 u79 79),(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1910 37),(R u57 Z2925 57),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4105,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1076,(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨Z179,(R u57 Z1248 57),(R u121 Z2106 121),Z3302⟩,⟨(R u78 Z504 78),Z1527,(R u37 Z2281 37),Z3611⟩,⟨Z820,(R (R Z1737 u33 33) u50 50),Z2450,Z3906⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨Z286,Z1319,(R Z2169 u122 122),Z3325⟩,⟨Z546,Z1553,Z2341,Z3665⟩,⟨(R u114 Z925 114),Z1796,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3939⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R u56 Z2019 56),Z3199⟩,⟨Z401,Z1381,(R Z2219 u123 123),Z3469⟩,⟨Z606,Z1586,Z2369,Z3754⟩,⟨(R u115 Z969 115),(R Z1841 u164 164),(R u56 Z2768 56),Z4023⟩⟩,⟨⟨Z155,(R u56 Z1202 56),Z2055,Z3246⟩,⟨(R u65 Z450 65),(R u85 Z1487 85),Z2262,Z3517⟩,⟨(R u78 Z721 78),Z1640,(R Z2404 u15 15),Z3821⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),(R u56 Z2863 56),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4114,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨Z183,(R u121 Z1268 121),Z2122,(R Z3311 u120 120)⟩,⟨Z515,Z1533,(R u101 Z2310 101),Z3633⟩,⟨(R Z828 u79 79),Z1753,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3917⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨(R u78 Z291 78),(R (R Z1338 u92 92) u122 122),Z2185,Z3352⟩,⟨Z558,Z1560,(R Z2352 u14 14),Z3689⟩,⟨(R u114 Z929 114),(R u115 Z1801 115),(R u115 Z2639 115),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u56 Z2025 56),(R Z3209 u122 122)⟩,⟨Z405,(R (R Z1392 u92 92) u123 123),Z2250,Z3473⟩,⟨(R Z615 u92 92),(R Z1600 u79 79),(R u78 Z2373 78),Z3765⟩,⟨(R u115 Z980 115),Z1845,(R u114 Z2797 114),Z4032⟩⟩,⟨⟨Z159,Z1216,(R Z2063 u120 120),Z3257⟩,⟨Z489,Z1496,Z2266,Z3524⟩,⟨Z794,(R Z1653 u92 92),Z2411,Z3825⟩,⟨(R Z1038 u116 116),(R u101 Z1891 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),Z1957,Z3105⟩,⟨Z187,(R u121 Z1280 121),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3316 u120 120)⟩,⟨Z522,Z1539,(R u101 Z2317 101),Z3641⟩,⟨Z897,(R u114 Z1758 114),Z2483,Z3924⟩⟩,⟨⟨Z88,(R u21 Z1144 21),(R u101 Z1995 101),Z3178⟩,⟨Z332,Z1352,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3388⟩,⟨Z565,(R Z1574 u15 15),Z2358,Z3703⟩,⟨Z942,(R u115 Z1811 115),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1191 56),(R u56 Z2031 56),Z3227⟩,⟨(R (R Z429 u10 10) u137 137),(R u21 Z1456 21),Z2254,Z3491⟩,⟨(R u78 Z651 78),Z1609,Z2382,Z3774⟩,⟨Z989,Z1859,(R u56 Z2814 56),Z4038⟩⟩,⟨⟨Z164,Z1225,(R u57 Z2074 57),(R Z3262 u123 123)⟩,⟨(R u78 Z496 78),Z1507,Z2270,Z3560⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1657 u92 92),Z2420,Z3870⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4132,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨Z247,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2164 u122 122),Z3320⟩,⟨(R Z534 u15 15),(R u78 Z1543 78),Z2330,Z3649⟩,⟨Z921,Z1772,Z2487,Z3930⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1158 85),(R u101 Z2000 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z370,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2201,Z3428⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1579 u15 15),(R u78 Z2365 78),Z3746⟩,⟨(R (R Z960 u17 17) u51 51),Z1822,(R u56 Z2666 56),Z4017⟩⟩,⟨⟨Z149,(R u56 Z1197 56),Z2046,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2258,Z3500⟩,⟨(R u78 Z708 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2388,Z3816⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1868 u116 116),(R u115 Z2850 115),Z4047⟩⟩,⟨⟨Z175,Z1235,(R u121 Z2093 121),Z3294⟩,⟨Z500,Z1518,Z2274,Z3606⟩,⟨(R u78 Z816 78),Z1727,Z2435,Z3900⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),(R u57 Z2928 57),Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
