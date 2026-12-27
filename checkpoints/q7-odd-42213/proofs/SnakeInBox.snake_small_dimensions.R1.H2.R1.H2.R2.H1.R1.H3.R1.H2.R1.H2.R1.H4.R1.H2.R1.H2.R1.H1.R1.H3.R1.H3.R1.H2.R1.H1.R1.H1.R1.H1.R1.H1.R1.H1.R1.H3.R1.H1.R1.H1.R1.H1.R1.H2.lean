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
private def s2603198 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 6107619411) (lf 141304358772929)) (node (lf 7379454313395251101828) (lf 4094124083) (lf 9150593986187708924056) (lf 3326271)) (node (lf 18143619768329) (lf 1581121) (lf 53332689952801) (lf 105563317338136)) (node (lf 100617059377319) (lf 936859236700815496) (lf 1007699) (lf 100617059377319))) (node (node (lf 11074084997) (lf 12953460911) (lf 121510599237843) (lf 3252619)) (node (lf 1204243) (lf 35738221977645) (lf 53332555817045) (lf 3260747)) (node (lf 12684894363) (lf 46734412161093) (lf 1933476) (lf 2031736)) (node (lf 216195324652584968) (lf 7315497029) (lf 8389615707) (lf 216195324652584968))) (node (node (lf 9597689991) (lf 12282405043) (lf 51682885550102) (lf 3293473)) (node (lf 117110136283283) (lf 12953559213) (lf 123709890928845) (lf 3162467)) (node (lf 1297089473536073744) (lf 1468216364308684806) (lf 1941709) (lf 138550545711156)) (node (lf 1532077) (lf 7449731087) (lf 68727664902204) (lf 1532077))) (node (node (lf 22541666230281) (lf 846776247694688404) (lf 119311441666201) (lf 3309867)) (node (lf 47832447000599) (lf 11732696719620923932726) (lf 69825364451415) (lf 3309935)) (node (lf 99517413531813) (lf 40136939708425) (lf 17114718415) (lf 117661166649416)) (node (lf 8707709976289488437388) (lf 123709085573321) (lf 141304358756543) (lf 8707709976289488437388)))) (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 14698586323) (lf 17249050849)) (node (lf 11611021453) (lf 12819341499) (lf 8255152219) (lf 3227973)) (node (lf 2147688456) (lf 35738289143856) (lf 53332622835744) (lf 123155503644696)) (node (lf 12282306727) (lf 647245) (lf 67076786634802) (lf 12282306727))) (node (node (lf 13221601413) (lf 12953460909) (lf 119311307415701) (lf 3326211)) (node (lf 10134659219) (lf 11658630518499585720364) (lf 68725987057749) (lf 3211601)) (node (lf 990879889287708812) (lf 117111747322053) (lf 16040648871) (lf 100066832859176)) (node (lf 468400752277356552) (lf 14832738501) (lf 13946306041455445753914) (lf 468400752277356552))) (node (node (lf 11208351879) (lf 12282388627) (lf 999917878962176150) (lf 3227941)) (node (lf 99516071190661) (lf 139100905971885) (lf 15101305037) (lf 3342691)) (node (lf 12953329809) (lf 113812943986823) (lf 15906480301) (lf 116560447045686)) (node (lf 4094042157) (lf 16040714439) (lf 1153060609606910172) (lf 4094042157))) (node (node (lf 79791760533807327459983364) (lf 30239992635415) (lf 123709622493337) (lf 3326257)) (node (lf 10256777027746147745798) (lf 106115691405495) (lf 123710025195735) (lf 3219847)) (node (lf 12148088997) (lf 468418346611163204) (lf 16040960177) (lf 117661971955796)) (node (lf 7449485359) (lf 14027448465) (lf 1153061709118423230) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 35737416622097) (lf 14698569875) (lf 17249018049)) (node (lf 1187857) (lf 16845889723) (lf 16846135515) (lf 3162439)) (node (lf 972861642219094152) (lf 106115691323553) (lf 8302034753247350751392) (lf 1376296)) (node (lf 12282290311) (lf 1794253) (lf 16778936498) (lf 12282290311))) (node (node (lf 7231862348606289805445) (lf 12953460881) (lf 990909030104334484) (lf 3211543)) (node (lf 12013723795) (lf 12953559227) (lf 12839492374438441861196) (lf 3178845)) (node (lf 990895282853150860) (lf 13490495621) (lf 1622182) (lf 138549740404776)) (node (lf 792726454291169416) (lf 1695823) (lf 17114816731) (lf 792726454291169416))) (node (node (lf 1122313) (lf 32988906012708) (lf 123709622509781) (lf 3211559)) (node (lf 14295408773) (lf 35738356244535) (lf 16980353237) (lf 3178861)) (node (lf 123708011454617) (lf 14430101703) (lf 1957999) (lf 139650191573046)) (node (lf 7315365933) (lf 1712209) (lf 1153060608667254972) (lf 7315365933))) (node (node (lf 110512261111943) (lf 30239925518358) (lf 123709622395033) (lf 3244349)) (node (lf 118207768879251) (lf 140200686117039) (lf 140202833862863) (lf 1179664)) (node (lf 810742502202318980) (lf 468418346611146760) (lf 17248919729) (lf 123159664394326)) (node (lf 4228243471) (lf 15101206733) (lf 17249067261) (lf 4228243471)))) (node (node (node (lf 4630618117) (lf 11215841098488869093392) (lf 50583239802948) (lf 3187075)) (node (lf 7674638247921714299016) (lf 1548349) (lf 14967070875) (lf 3342663)) (node (lf 155037179789339) (lf 9445602264933595480224) (lf 9445746396616225063072) (lf 1638472)) (node (lf 22542605918217) (lf 5436448837) (lf 2040024) (lf 22542605918217))) (node (node (lf 4764803079) (lf 3557187603) (lf 52232641372183) (lf 3293467)) (node (lf 99516071190675) (lf 16980091067) (lf 15101305051) (lf 3293533)) (node (lf 53330676293657) (lf 954875284611965060) (lf 197919140020264) (lf 109963242962996)) (node (lf 385069) (lf 6375989319) (lf 2072701) (lf 385069))) (node (node (lf 40133315338245) (lf 103915996995749) (lf 123709622509769) (lf 3162411)) (node (lf 30238247673875) (lf 69823350956079) (lf 69825498701915) (lf 3342701)) (node (lf 29140078370853) (lf 963883583378350214) (lf 1958095) (lf 123158187999296)) (node (lf 12684992677) (lf 53331750395921) (lf 69827176546366) (lf 12684992677))) (node (node (lf 110512261111941) (lf 100617260679318) (lf 8265118743802991411352) (lf 3211583)) (node (lf 118209782145171) (lf 1144019871287689398) (lf 1144037465621479630) (lf 139647641436176)) (node (lf 30239321546759) (lf 119310502125705) (lf 130857723101360) (lf 139653010145376)) (node (lf 12819243183) (lf 1728595) (lf 141304358969569) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 16040452263) (lf 5839151123) (lf 17249050873)) (node (lf 7379454317793297612932) (lf 8254890043) (lf 1794139) (lf 3350935)) (node (lf 2147688470) (lf 35738356260897) (lf 53332555735073) (lf 109961363914776)) (node (lf 96218610196615) (lf 972888033719779464) (lf 1007667) (lf 96218610196615))) (node (node (lf 13221568645) (lf 106114751766697) (lf 119311307530437) (lf 3260675)) (node (lf 3422740499) (lf 68723839311925) (lf 68725987057755) (lf 3293515)) (node (lf 12684894357) (lf 46734143692805) (lf 1605796) (lf 2064508)) (node (lf 468400752277372964) (lf 7315628109) (lf 8389615675) (lf 468400752277372964))) (node (node (lf 10134560903) (lf 12550840499) (lf 119311441748167) (lf 3326241)) (node (lf 10268876933) (lf 139101174472877) (lf 139103322218709) (lf 3195235)) (node (lf 10805780625) (lf 1468220762757849094) (lf 1941677) (lf 139650057355316)) (node (lf 1532079) (lf 14027448519) (lf 68727664771132) (lf 1532079))) (node (node (lf 40133852274697) (lf 103366241058964) (lf 136903762043033) (lf 3326251)) (node (lf 47832446984211) (lf 11732696719620923932718) (lf 69825364418639) (lf 3342703)) (node (lf 95119098552453) (lf 44535120453641) (lf 17114718383) (lf 123158724870216)) (node (lf 1433647) (lf 14027448521) (lf 140204578824383) (lf 1433647)))) (node (node (node (lf 1204357) (lf 1450033) (lf 14295916691) (lf 17249050817)) (node (lf 13758505101) (lf 12685107355) (lf 6376087635) (lf 3260741)) (node (lf 720660063086346376) (lf 35738289143840) (lf 53332488618016) (lf 136349643374616)) (node (lf 11342766215) (lf 745551) (lf 2056403) (lf 11342766215))) (node (node (lf 11074183301) (lf 11879686289) (lf 990910679573217476) (lf 3350935)) (node (lf 12013707411) (lf 11658900736126696767532) (lf 68725987057741) (lf 3293521)) (node (lf 990895282853200020) (lf 13758963909) (lf 1949894) (lf 105564391079976)) (node (lf 97318121824421) (lf 15906480325) (lf 17114833147) (lf 97318121824421))) (node (node (lf 13355835527) (lf 12550824083) (lf 972895731106496662) (lf 3309861)) (node (lf 117108257235077) (lf 16980091061) (lf 16980386013) (lf 3178857)) (node (lf 15100813457) (lf 14430052551) (lf 16980484301) (lf 117659958689846)) (node (lf 7315267629) (lf 13893165199) (lf 1153060609606910140) (lf 7315267629))) (node (node (lf 110510650499207) (lf 34638307581975) (lf 136903762026697) (lf 3277107)) (node (lf 10256777044238889312262) (lf 140200686117051) (lf 140202833862875) (lf 3277179)) (node (lf 11342749829) (lf 360328107062231048) (lf 17248936113) (lf 123159530176596)) (node (lf 4228243495) (lf 123709085556937) (lf 1153061708313116862) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 35737416605737) (lf 981902380739747986) (lf 141303956119745)) (node (lf 2951695233922430500872) (lf 12550824091) (lf 14832853147) (lf 3211591)) (node (lf 972865490711134344) (lf 869299194305052832) (lf 9445746397716005191840) (lf 1474612)) (node (lf 819750800968704134) (lf 1794255) (lf 2039929) (lf 819750800968704134))) (node (node (lf 1105927) (lf 1466419) (lf 990910679573102740) (lf 3277079)) (node (lf 14161207443) (lf 139101174472891) (lf 12839492372788973043788) (lf 3195229)) (node (lf 1318945) (lf 14295867589) (lf 15973531814) (lf 139649252048936)) (node (lf 92919873962120) (lf 5436465223) (lf 17114816699) (lf 92919873962120))) (node (node (lf 22541666164743) (lf 4026966066) (lf 119311441764553) (lf 3227943)) (node (lf 14295670933) (lf 69823350956091) (lf 16980353229) (lf 3195245)) (node (lf 123708011454609) (lf 118211393151111) (lf 69826438094895) (lf 109964048269376)) (node (lf 11879686309) (lf 53331750412361) (lf 2089087) (lf 11879686309))) (node (node (lf 84122371432581) (lf 34088551759894) (lf 136904298930329) (lf 3277117)) (node (lf 100615582834823) (lf 140200551866551) (lf 140202699612375) (lf 105562780467216)) (node (lf 1368103) (lf 114912455614661) (lf 15906513073) (lf 138552827412566)) (node (lf 7449600047) (lf 14027432081) (lf 141304359002337) (lf 7449600047)))) (node (node (node (lf 4630814725) (lf 106114751783081) (lf 6174711890) (lf 3195139)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 16846119067) (lf 3162443)) (node (lf 14698111123) (lf 1153027620231053472) (lf 2900067) (lf 1736788)) (node (lf 57727112241189) (lf 6241787981) (lf 17181909208) (lf 57727112241189))) (node (node (lf 2617434119) (lf 3959873587) (lf 51682885648454) (lf 3326235)) (node (lf 117108257235091) (lf 106115557138605) (lf 139103053766869) (lf 3342685)) (node (lf 53330676293649) (lf 1630279) (lf 1941613) (lf 116560312827956)) (node (lf 483373) (lf 7449731143) (lf 68727731888189) (lf 483373))) (node (node (lf 22541666164741) (lf 103366241173668) (lf 136904298930391) (lf 3195179)) (node (lf 47830433718291) (lf 69823216705591) (lf 53332690001999) (lf 3211631)) (node (lf 29139809902597) (lf 1646665) (lf 1958063) (lf 136352327729216)) (node (lf 11611185293) (lf 53331750363153) (lf 69827176415294) (lf 11611185293))) (node (node (lf 92919001391241) (lf 104465886920854) (lf 9150593986187843240088) (lf 3244351)) (node (lf 118209782145159) (lf 1144019871287689390) (lf 1843297) (lf 1245208)) (node (lf 1324083581899038726) (lf 119311039013061) (lf 1153052362329948336) (lf 139654889193596)) (node (lf 11879702671) (lf 5839167571) (lf 141304358969537) (lf 11879702671))))) (node (node (node (node (lf 155655) (lf 16040583343) (lf 12470404365078758055954) (lf 141304224751841)) (node (lf 1207006484530044932) (lf 4228341811) (lf 6376104027) (lf 3178821)) (node (lf 1677901832) (lf 35738356162593) (lf 53332622934096) (lf 116558433779736)) (node (lf 11745435815) (lf 972891882211819656) (lf 811059) (lf 11745435815))) (node (node (lf 10000375941) (lf 11879686313) (lf 119311307530389) (lf 3293443)) (node (lf 5570224147) (lf 68723839311917) (lf 68725718605909) (lf 3342667)) (node (lf 12684796045) (lf 1459208065542299652) (lf 15839297700) (lf 2080894)) (node (lf 468396903785332744) (lf 14027432133) (lf 8523833435) (lf 468396903785332744))) (node (node (lf 11208302727) (lf 12148170899) (lf 119311441649815) (lf 3178789)) (node (lf 12147957909) (lf 16980123837) (lf 15101305045) (lf 3228003)) (node (lf 12953329817) (lf 118211393167559) (lf 16980484301) (lf 105565330604086)) (node (lf 12483674284) (lf 14966989007) (lf 68726725247036) (lf 12483674284))) (node (node (lf 40134926016521) (lf 1499191) (lf 123709622493385) (lf 3178801)) (node (lf 47832446984199) (lf 11732696719620923899950) (lf 12913153249393756520526) (lf 3252619)) (node (lf 11611218085) (lf 44535120437257) (lf 17248936173) (lf 138551887888456)) (node (lf 3288719399) (lf 15101206735) (lf 1153061709118554334) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 35737416622121) (lf 14698602707) (lf 141304224555201)) (node (lf 918828891648401540) (lf 16845873339) (lf 4501428942933745877018) (lf 3293509)) (node (lf 7969714099905612644488) (lf 35738289045536) (lf 123710025212065) (lf 138548666662936)) (node (lf 12282355879) (lf 181425459019852) (lf 2056371) (lf 12282355879))) (node (node (lf 13221666949) (lf 106114751733905) (lf 990910679573217428) (lf 3326217)) (node (lf 14161191059) (lf 11658900734477227950124) (lf 68725718556749) (lf 3227987)) (node (lf 990895282853200012) (lf 14295834821) (lf 1949862) (lf 109962437656616)) (node (lf 792726454291169416) (lf 13758931085) (lf 16980599003) (lf 792726454291169416))) (node (node (lf 13355901063) (lf 1482805) (lf 999917878962077846) (lf 3326245)) (node (lf 117110136316053) (lf 16980091053) (lf 139103053717709) (lf 3211625)) (node (lf 15101075617) (lf 118210990497927) (lf 16980484269) (lf 123157516910646)) (node (lf 4094009381) (lf 16040845519) (lf 1153060609606779068) (lf 4094009381))) (node (node (lf 92919001325703) (lf 34088551858214) (lf 119311307448473) (lf 3309875)) (node (lf 10256777044238822162438) (lf 106115691372719) (lf 123710025162959) (lf 3309947)) (node (lf 12148121765) (lf 468414498119122952) (lf 16040730801) (lf 138552693194836)) (node (lf 3154436111) (lf 14027432137) (lf 1148555359906676926) (lf 3154436111)))) (node (node (node (lf 4630585349) (lf 35737416572945) (lf 1744981) (lf 17248821441)) (node (lf 2951695242168969052168) (lf 16845856923) (lf 14967070931) (lf 3227975)) (node (lf 972865490711117960) (lf 1153027620231151792) (lf 9445746397716005126304) (lf 1490998)) (node (lf 1384489) (lf 14631420108) (lf 2097401) (lf 1384489))) (node (node (lf 1543577607) (lf 3691421747) (lf 1761367) (lf 3293463)) (node (lf 7748434236364146507923) (lf 12685107381) (lf 123709890978005) (lf 3244381)) (node (lf 35736342700049) (lf 13758931077) (lf 15973531814) (lf 100067638165556)) (node (lf 96768366002312) (lf 6376005711) (lf 16846119099) (lf 96768366002312))) (node (node (lf 40133852209159) (lf 3557179428) (lf 136903762043093) (lf 3309863)) (node (lf 117110136283269) (lf 35738356211759) (lf 1826911) (lf 3244397)) (node (lf 1008911880453030032) (lf 13893165191) (lf 201218077605934) (lf 116561118134336)) (node (lf 12685025453) (lf 53331750412305) (lf 69827243532351) (lf 12685025453))) (node (node (lf 92919001325701) (lf 104465887019174) (lf 136903761928345) (lf 3326269)) (node (lf 118207768879239) (lf 140200551833775) (lf 140202699579599) (lf 109960827043856)) (node (lf 30239724216359) (lf 119310502125765) (lf 140753462198480) (lf 139652339056726)) (node (lf 4058562945784431820814) (lf 15101206729) (lf 141304359002305) (lf 4058562945784431820814)))) (node (node (node (lf 9463472261) (lf 11879702697) (lf 5704925252) (lf 3219847)) (node (lf 7674638256168252850312) (lf 68723839311931) (lf 9224371956933029675162) (lf 3195211)) (node (lf 119859250946194) (lf 1153027620096835744) (lf 15906414757) (lf 1753174)) (node (lf 57727649128487) (lf 7315529805) (lf 2056315) (lf 57727649128487))) (node (node (lf 4764917767) (lf 3691405331) (lf 51682885648406) (lf 3178785)) (node (lf 12147925139) (lf 12953559221) (lf 14832853205) (lf 3211615)) (node (lf 1297071879269580816) (lf 47834058006599) (lf 200118431744044) (lf 117659824472116)) (node (lf 483375) (lf 7449862223) (lf 68726792364093) (lf 483375))) (node (node (lf 40133852209157) (lf 103366241173652) (lf 123709622509721) (lf 3244331)) (node (lf 30238247673863) (lf 69823216672815) (lf 69825498701911) (lf 3244399)) (node (lf 1315075283132653572) (lf 44535120453701) (lf 17114718415) (lf 138551351017536)) (node (lf 15906218149) (lf 12396576851988690042896) (lf 69826371108926) (lf 15906218149))) (node (node (lf 110511187435657) (lf 855784546461073558) (lf 9150562459341049888920) (lf 3277119)) (node (lf 963853893275631750) (lf 1144019871287656622) (lf 53332690051153) (lf 98966247473176)) (node (lf 1324087979945549830) (lf 972891882211819716) (lf 140753461969072) (lf 1324087979945549830)) (node (lf 16040468655) (lf 6107603027) (lf 17249067233) (lf 16040468655))))) (node (node (node (node (lf 141838207991812) (lf 16040452239) (lf 14430150867) (lf 141304224751809)) (node (lf 9731940485) (lf 4228341787) (lf 6241869907) (lf 3195205)) (node (lf 17593863946248) (lf 35738221944865) (lf 53332622934048) (lf 117657945423896)) (node (lf 100616656707719) (lf 972891882211803272) (lf 679987) (lf 100616656707719))) (node (node (lf 11074117765) (lf 106114751766673) (lf 121510599237829) (lf 3318163)) (node (lf 369322658980085779) (lf 68723570810925) (lf 53332555767885) (lf 3178833)) (node (lf 846764701211852940) (lf 1459212463857246212) (lf 15839297700) (lf 98967321215016)) (node (lf 468400752277372936) (lf 15906513101) (lf 8523833403) (lf 468400752277372936))) (node (node (lf 13355786375) (lf 12550856883) (lf 999917878962176198) (lf 3195173)) (node (lf 14295441557) (lf 12685058221) (lf 139103322218701) (lf 3309923)) (node (lf 15100813465) (lf 13893181639) (lf 16980484269) (lf 109963377180726)) (node (lf 3288703013) (lf 14966972615) (lf 141304224768237) (lf 3288703013))) (node (node (lf 40134926082057) (lf 34638307680279) (lf 136904298930389) (lf 3211569)) (node (lf 10256632912558071889926) (lf 11732696719070832541742) (lf 12913288357932669026382) (lf 3187075)) (node (lf 99517145063557) (lf 57729259970569) (lf 16040960209) (lf 139651399532616)) (node (lf 4228259887) (lf 123709085573265) (lf 1153061709118554302) (lf 4228259887)))) (node (node (node (lf 9798992004) (lf 26941189333009) (lf 14430134419) (lf 17249018081)) (node (lf 113261375774854) (lf 12819325083) (lf 14967087323) (lf 3342661)) (node (lf 972865490711134356) (lf 35738154827808) (lf 9445746397716005191888) (lf 139648178307096)) (node (lf 11745419399) (lf 1695949) (lf 1728691) (lf 11745419399))) (node (node (lf 13221798021) (lf 12953460905) (lf 972894631594852500) (lf 3178765)) (node (lf 10403111059) (lf 106115557187765) (lf 12839366271999406669900) (lf 3277139)) (node (lf 990895282450497676) (lf 117111478853765) (lf 15973531814) (lf 123156577386536)) (node (lf 96768366002340) (lf 15906480269) (lf 16980598971) (lf 96768366002340))) (node (node (lf 13356032135) (lf 33538661834789) (lf 999917328870719638) (lf 3162407)) (node (lf 12147925125) (lf 1564735) (lf 14832804045) (lf 3228009)) (node (lf 106113677861009) (lf 13490512007) (lf 15906480301) (lf 138550679928886)) (node (lf 7315234853) (lf 16040714383) (lf 1139548160517701820) (lf 7315234853))) (node (node (lf 110511187370119) (lf 34088551858198) (lf 136903762026649) (lf 3178813)) (node (lf 100615582834835) (lf 140200686117047) (lf 140202833862871) (lf 83572547584016)) (node (lf 12148056197) (lf 468418346611163144) (lf 17248919761) (lf 139652204838996)) (node (lf 7449468967) (lf 114912724066449) (lf 141304359002361) (lf 7449468967)))) (node (node (node (lf 2483134469) (lf 11215908654132681343016) (lf 51132995625029) (lf 3162371)) (node (lf 7674566190327676371080) (lf 9224227824150620029082) (lf 16846151899) (lf 3293511)) (node (lf 1269787) (lf 1153027620231151776) (lf 9445746397715736690848) (lf 1572928)) (node (lf 26940786663461) (lf 1679437) (lf 17181909208) (lf 26940786663461))) (node (node (lf 2617319431) (lf 3959857203) (lf 47834326425623) (lf 3326231)) (node (lf 10268876947) (lf 139100906021045) (lf 139103322218715) (lf 3277149)) (node (lf 53328528744465) (lf 14295801989) (lf 66527500509225) (lf 105565196386356)) (node (lf 96768365985928) (lf 7449747535) (lf 1144052860663316666) (lf 96768365985928))) (node (node (lf 40134925950983) (lf 4026966052) (lf 119311441764505) (lf 3326247)) (node (lf 1237015) (lf 69823350956087) (lf 53332690034775) (lf 3309933)) (node (lf 1351717) (lf 14430036103) (lf 2089199) (lf 117660629778496)) (node (lf 15906250925) (lf 53331750395977) (lf 69827176546398) (lf 15906250925))) (node (node (lf 110511187370117) (lf 104465887019158) (lf 9150593986187843240136) (lf 3162431)) (node (lf 118209782161559) (lf 864796144299327662) (lf 1008928926708973774) (lf 138548129792016)) (node (lf 25841275035655) (lf 119311039013063) (lf 140753462198448) (lf 138553498501216)) (node (lf 11879702695) (lf 14027399313) (lf 17249067257) (lf 11879702695)))) (node (node (node (lf 10000343173) (lf 106114751783057) (lf 6174711876) (lf 3227907)) (node (lf 7674638256168252833928) (lf 68723570860085) (lf 1810525) (lf 3244363)) (node (lf 10805797013) (lf 1613893) (lf 1933508) (lf 1835104)) (node (lf 26940786647049) (lf 6241755205) (lf 8523849851) (lf 26940786647049))) (node (node (lf 4765048839) (lf 11289668611578937106450) (lf 47834259308566) (lf 3211553)) (node (lf 14295408787) (lf 139101174472885) (lf 16980353243) (lf 3318163)) (node (lf 1297089471455625232) (lf 47833655336967) (lf 2072813) (lf 123157382692916)) (node (lf 163831125229612) (lf 6375989263) (lf 68727664902236) (lf 163831125229612))) (node (node (lf 40134925950981) (lf 99517749035156) (lf 136903762043081) (lf 3260715)) (node (lf 47830433718279) (lf 11732417495893935570990) (lf 69825498701903) (lf 3285391)) (node (lf 1315079681447600132) (lf 57729259987013) (lf 17114718383) (lf 139650862661696)) (node (lf 15906349229) (lf 12396644407632502292496) (lf 141304358887615) (lf 15906349229))) (node (node (lf 110512261243017) (lf 4228358203) (lf 9150593986187843141784) (lf 3309887)) (node (lf 1253401) (lf 1144019321196298414) (lf 53332690051105) (lf 100065759117336)) (node (lf 1324087980348203014) (lf 7969930299079227113608) (lf 140753327751344) (lf 1324087980348203014)) (node (lf 12819226791) (lf 5704933395) (lf 17249067201) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x98a3bec24104ed 0x176a0b3c0cf02ce 0xfec21e477f8b3e 0x7640ed81268f03) (w 0x16fc2c084188f07 0xbac17881c48f0b 0x1e1e2c085da85d7 0x1e260378077001d)) (q (w 0x9723c5c23504a5 0x13d4223478d857a 0xb740ba826c8f1f 0x191432e815d037e) (w 0x185c30f86190c42 0x3840814791800e 0x1e5629f85c88f27 0xa2c08e47978b5a))) (q (q (w 0x9ba094c1290262 0x161c21e428b8b06 0x1e6e05f800e8f33 0x17223cec23504dd) (w 0xfec20d479f8b56 0x2e4064800e8f43 0x13b41a2844c8f47 0x354197842e8f4b)) (q (w 0x1ea629f87408f4f 0x1eae2d585f50b99 0x1a723d6c0cd0859 0x54438f47af8dd2) (w 0x1ece2d585cc8f63 0x144a3dac2bf0f55 0xb242e647b78c02 0x179a3dcc5f30b56)))) (q (q (q (w 0x16ac17787bb8aae 0x1ef638a87230e4a 0x1efe3a9846d0ea9 0x112a3e0c1890a61) (w 0x16042eb47c38696 0x1c64238871e8f8b 0x1f2616b85da8f8f 0x1c5a3e5c5f30f65)) (q (w 0x18c407347cd828a 0x1f4606287128f9f 0x7123e9c63101d1 0xca421947d58446) (w 0x1f661fa85188faf 0x17423edc23504a9 0x189c31a47dd8a7e 0x198435f86a28c4f))) (q (q (w 0x71231ac1bf071a 0x61c13c47df8abe 0x1f8e122825c8fc3 0x3a3f2c0c1001d) (w 0xb3c13b47e7869a 0x1fae15f85cc8fd3 0x198e0df862b0cc5 0x17323f6c4070859)) (q (w 0x16bc0e247ef8596 0x1fce268842c8fe3 0x1fd625e84cf0729 0x1fde1c183a50709) (w 0x39c31bc62b0c6d 0x1fee0e981c48ff3 0x134c3fec5450ba1 0x133c05f84328fff))))) (q (q (q (q (w 0xb2c12e48018652 0xbce17981c49007 0xcb4130858f0861 0x12a4386480582d2) (w 0x1cfc0a88736900f 0x202e11781b69013 0x20360a381450eb1 0x1072407c1470e3d)) (q (w 0x51c086481187f6 0x20562d285da9027 0x15da40bc5ad0939 0x12fc1ca48198a7e) (w 0x206e2c3841c897f 0x1fba330c661037d 0xea41ca481d8996 0x145c28c83c7091e))) (q (q (w 0x104408d849c903f 0x88c0b081b69043 0x151c112857e9047 0x209e3c3843c904b) (w 0x20a607a80f1001d 0x20ae0a280c50229 0x3a401c2411005 0x6d2416c0f301de)) (q (w 0xb1418e482f845e 0x3543f24831828a 0x1f96199839481ab 0x10ba3ebc4cf0fad) (w 0x2ec0074833865a 0x1f408648358196 0x20de29d852080fb 0x15e241cc59f0b85)))) (q (q (q (w 0xc3241dc3d10a82 0xccc215483d85ae 0xb5c136483f872a 0x210e05b800e9083) (w 0xa8c41c48458186 0x21260618114908f 0xe52425c32d0a45 0x16d42c8484d8812)) (q (w 0x21462358598909f 0x1b6a429c58704a5 0x155442ac38d0f5e 0x1f2242cc2d910af) (w 0x1374420885b8b06 0x217e2d585e490bb 0x187a377c0650ddd 0x1c32e88618dca))) (q (q (w 0x219618f851e90c7 0x1a6c30c8685064d 0xb240e24867871a 0x218434f42c9856e) (w 0x1702430c38d000e 0x18743e748698a76 0x16da30ec0070c36 0x9242c882770522)) (q (w 0x21ae11a82508f9f 0x10ea436c24104bd 0x14ec28f486f89ba 0x21ce11a826c90e3) (w 0xae615c82cd0389 0x18a225fc4d3097d 0x15c40db44d38c56 0x16fa2b8c1690a42)))))) (q (q (q (q (q (w 0x91c2c84629906e 0x219643284188c57 0x21d630c86850649 0x1f8a43bc38d0d36) (w 0x16742ed40bd817a 0x91c0e247e3859e 0x21ee1fd843a90f3 0x21ca43ec59f0b7d)) (q (w 0x55c291487f85ae 0x220e43885be9103 0xc5a442c54b0729 0x4e4283488785d2) (w 0x222e16788729113 0x15dc1e185490729 0x75c2ba45498afa 0xa8c185488d8afa))) (q (q (w 0x22462a481c4911f 0x1c52449c5b30389 0x384220489581c2 0x226611a8270912f) (w 0x41a44bc4dd112d 0x14ec2df489b81ae 0x227e151878a913b 0x187e310861f000d)) (q (w 0x95c2c181570c51 0x12a4310c2a304a6 0x22862c3841a8c53 0x228e29d81570a4d) (w 0xc62450c8a104a9 0x2d2452c1ff03ee 0xc7c20f48a78936 0x22ae14c85c29153)))) (q (q (q (w 0xfec456c0e1087d 0x22c61d28338915f 0x5c2459c40d109d 0x198c37148b5805e) (w 0x22e606b8102916f 0x14f245dc3a10b7d 0x1a6c30c88bd8da2 0x21e413b48bf871a)) (q (w 0xe443e748c1831a 0x1484017800f0672 0x90412d47cf8a3e 0x91c14885909187) (w 0x23160c681c51182 0x59c463c245001d 0x6140e248c984ba 0x111422187ce9197))) (q (q (w 0xb3c2ec44438b32 0x12a42cf88828f9f 0xc7c254841e9107 0x218c0df48839106) (w 0x9740b788c690c7 0x5b446148c784c6 0x23361d583389187 0x15c429085230046)) (q (w 0x110c0c9457182d2 0xe442c885b70386 0x3c19c840f048a 0x13c28f8521005e) (w 0x110e29081690bee 0x1644467c59d0b7d 0x5bc007840f048a 0x142a468c53b009e))))) (q (q (q (q (w 0x26409c86f907b6 0x17dc2b7875f0ece 0x64c10081f70c22 0x8c016802910da) (w 0x234429183ab0672 0x16e402784430ae2 0x18a4308875e8133 0x160c12942018e86)) (q (w 0x2642fb82008757 0xd2c20a86fb1106 0x6fa04cc5950952 0x16042df42018cba) (w 0x1a7c1c644438836 0xabe15781c48ae3 0x197616382b50389 0x16042e1469f9192))) (q (q (w 0x1dea441c4190df3 0xce2464c5f70c06 0x206c12a48d1805e 0x2356033810891a7) (w 0x235246bc1d904b9 0x180c2ca48d98272 0x2376322815c91b7 0x237e00386170c32)) (q (w 0x1c5a470c6070b29 0x153429048e38272 0x239e2c185da91cb 0x186630c8617000d) (w 0x236c39148e981ba 0x185a04cc09911d7 0x21ea30bc00710ea 0x12a43d0487589ba)))) (q (q (q (w 0x23be26a850691db 0x1c72478c5fb0e2d 0x23ce04c872311da 0x219234fc69f0325) (w 0x17142e1853b0b02 0x23d606e810690cb 0xb7a303c6070e2d 0x17bc39248f78cf2)) (q (w 0xcec1fd886f11f3 0x217438a48fb8e3a 0x26447d88f291fb 0x23ce1fd843e8133) (w 0x165247dc5ab0bcd 0xb4c45b40998132 0x175c2ed81f30aaa 0x240604c871a91ff))) (q (q (w 0x240e26684bb0729 0x24160e285c70c55 0x1a7a483c40b001d 0x13c06a8189030a) (w 0x24260b7800e8d3f 0x148a485c5910816 0x243e007890d866e 0x244606a825f048a)) (q (w 0x13c48882591215 0x24462c3843e84b3 0x165412c85f70b6d 0xd641c981c311b6) (w 0x166212cc04f10a2 0x96612c891388aa 0x231a48ac02f001d 0x966027825901aa))))))) (q (q (q (q (q (q (w 0x7640e2828d1215 0x64c120886d04ba 0x13c06a869f04b2 0x240204cc0990e36) (w 0x137428242599226 0x8ae115809a8d3f 0x10ca485c6110e2d 0xcb42154917866e)) (q (w 0x82c43485789233 0x167c09c82a3061e 0x14a437d83c30e4a 0x1642434c5f711d6) (w 0x1c4a48dc40b0492 0x266485809910d2 0x21a63a281890e55 0xd6204cc0990b29))) (q (q (w 0x2144027809904b2 0x11bc2cc40999202 0x1d0a428c09904b3 0x1cf42f783fb10de) (w 0x214419d873b0e82 0x17be04c859908c6 0x2324308885d0eb9 0x104a39dc1730e9e)) (q (w 0xa343be859101de 0x9740ec81c50512 0x1cec120818d10da 0x17bc3d186030ee6) (w 0x118c23a83590726 0x214404c804f0b32 0x118c2cc45ef8b2a 0x69239dc0990c07)))) (q (q (q (w 0x104c482473d9102 0xbc005852111ca 0x104c2c848518672 0x7140b882470016) (w 0x147c29185c70a9a 0x634126872310a2 0x13c1ac8393071e 0x16542f781890e76)) (q (w 0x26423a85988727 0xe4e04c82590726 0x23f2209c8b50a3d 0x1cec1c9871d02e6) (w 0xe4c30385948727 0xe4c47c85948727 0x118c38e43938e46 0x22dc2aa44638b32))) (q (q (w 0xcec43a846288eb 0x96438d45c78132 0x171e2e385ef8132 0x1642303c4070891) (w 0x1c92149c2950526 0x1ebc35e45c78b8e 0xa8c43247af871a 0x452428c4a90eae)) (q (w 0x4ec378486580fe 0x21d6254841a90db 0x17ec42883fb0726 0xc3a1c9c3930b8e) (w 0x23c42e34851842a 0x180c1c985ee8b8f 0x1c921c9c7130132 0x220643d85ef89ba))))) (q (q (q (q (w 0x97a157c2bb055d 0x17dc3b748b782de 0x5cc0c6874910ba 0x1cec3b485c70cba) (w 0x96604c839304b2 0xcec2fb88810e39 0x1e8c39d88c704b2 0x165402783930132)) (q (w 0x966277871e8133 0x16621c9c15704ad 0x26438f45c788e6 0x17de2ca87250bf2) (w 0x15da2fcc407085d 0x69a39dc57d074e 0x119c2cb47a380ce 0x2206307859490bb))) (q (q (w 0x231e17482ed0389 0xc5c0ea82b10389 0x13a422348c98636 0x3e400748e5881a) (w 0xc740e9826291e3 0x19c03086f491f3 0xac416081c48deb 0x1a1e374868691fb)) (q (w 0x9e2480c14d0639 0xc6a482c04d009e 0xbb447e490b8442 0x221a48ec31b063a) (w 0x8a411081c511fa 0x167c2eb4887923a 0x247e1f28516923b 0x24861f284ed0a2d)))) (q (q (q (w 0x248e27484b90a25 0x154429ac33b0a69 0x249e06b8278924b 0x24a6089801f021d) (w 0x98a2cdc60f0b35 0x7dc18d460f818a 0xbb411481c49257 0x24b618b831d05d2)) (q (w 0x9d2497c33b0a61 0x1144303493185de 0x7c01082629267 0x24de2a8852a926b) (w 0x172a49cc53b0a49 0x7e43fd493b8a7e 0x24f602385308ff7 0x97413182430ff5))) (q (q (w 0x334217493f863a 0x7f42f34941880e 0x14620fec2eb0636 0x134c0034943874e) (w 0x2516032837089a7 0x9d24a3c221055d 0xaba495c2ed1256 0x252618e831b05da)) (q (w 0x9d2179c2f505e5 0x235c12f494b8406 0x25360fb827a91af 0x179a4a7c2f30ef9) (w 0xfd41c249519126 0x2556261842c92a7 0x255e16182b30389 0x179a49bc33b126d)))))) (q (q (q (q (q (w 0x253418d49598b1a 0x167c2ec494d85da 0x25761a7895292b7 0x17ac2f4855f1125) (w 0x25244a3892c92bf 0xaec114831c928f 0xafc49f83169293 0x1e9622c87a4927f)) (q (w 0x1e324a0c4571281 0x1894003478d818a 0x186e30d80068c4b 0x6fa003c623000d) (w 0x196c0df46238cb2 0x6fe32f81be8cb3 0x8fa32dc66b047d 0x1a6c1c6423f8cda))) (q (q (w 0x19ae34e838c8cbf 0xe32336c6a10719 0x1a941c6469b8d46 0x1a763568404871b) (w 0x146a202c6af0809 0x1b2428d46a18d8a 0x1a96361851a8d47 0x146a356c6c70a35)) (q (w 0x1bac2d4451b8d82 0x16a637685a88d5f 0x193a33bc6e70ced 0x1b9c348464f8dce) (w 0x188e37386228d23 0x146a32fc6e70cbd 0x1ba4323451b8dce 0x1ace37486b28c8f)))) (q (q (q (w 0x186a360c6e90da5 0x1ba432c461b8dd2 0x19ae374866a8cb3 0x1922352c6e90d49) (w 0x1b9432946498dca 0x1a2637286888ca7 0x1b3a34ac6e50d29 0x1b9434e46c38dca)) (q (w 0x1a8637286a08d3b 0x1a345c6df0d15 0x1b7c0df40078dbe 0x19b636f866c837f) (w 0x190231cc6bf0c71 0x1afc34646418d7e 0x1a5e35f86968d1b 0x1ae2355c6bf0d55))) (q (q (w 0x1afc31246b98d7e 0x1a6e35f869a8c4b 0x1932340c6830d01 0x1a0c31d464d8d06) (w 0x195e34186568c77 0x19d2316c6830c59 0x1a0c32146758d06 0x19a634186688c87)) (q (w 0x2572341c8c104f5 0x8dc43146bf80de 0x94c0ad86c58472 0xcc41c346c784ae) (w 0xfc42ba46c987ea 0x91412f46cf8a82 0xbcc13b46d382d2 0x1b962ab85768dbf))))) (q (q (q (q (w 0x1104201833f0c3d 0xf9428746e7887a 0x614449450f89e2 0x1b942f3852d0a86) (w 0x62429646e98aae 0xc6a376c5570dd7 0xbb418d486385e2 0x257618f84309183)) (q (w 0x96a4b0c5510bb1 0xff443049638056 0x206c129496587fe 0x17340eb87f09037) (w 0x16ac2f447f18ba2 0x89c10f81c492cf 0x25a606c861e844f 0x20524b5c2cf0625))) (q (q (w 0x1c319496d89b2 0xe8420f400781da 0x18ce11e826e81db 0x141a4b7c4a10831) (w 0xb924b8c4a109b2 0x1c920dec2e1037a 0x9ba170c71505de 0x6fc33942e58b0e)) (q (w 0x10b2156c2ad12e7 0x1e3a4bac4d101a6 0x160c136478f868a 0x25e60bc827092ef) (w 0x41a4b4c0dd12d1 0x524378497b80ce 0x25fe254850a92fb 0x19be311866f0551)))) (q (q (q (w 0x260617181bf0cf9 0x168c2e1498384fe 0x23c607d88f0930b 0x261e0f381e90bb1) (w 0x26260f381e90bb9 0x79c0f28977130d 0x262e311866492ef 0x111a353c65f0d4d)) (q (w 0x90412e498d8696 0x26462f8885e931f 0xbbc18a82bb12bd 0x19a41c649938bfe) (w 0x26560f3826c8cd3 0x26124cbc1c90b89 0x16c0844999853a 0x26761a585309337))) (q (q (w 0x1d124cfc5570af9 0x17324d0c74f0c16 0x176a4d1c2610b1a 0x269e16989a58b4e) (w 0x26a62f8860b0ebd 0x26a43ae85ff0ef5 0x26ae2ab85ea9353 0x155c4d6c34b0a55)) (q (w 0x26c62038430935f 0x175a4d9c06706dd 0x26d626f8509076e 0xdba4dbc2d30615) (w 0x14c47a49b987a6 0x265e0e5899691eb 0x1f0a4ddc5570bd9 0x9c24dec40708a6)))))))) (q (q (q (q (q (q (q (w 0x13543bf49bf8332 0x270e16785da9383 0x176a4e2c6dd0aa9 0x169c2ec49c789be) (w 0x272e268871a9393 0x1e124e6c5f10f65 0x22fa3c2c399073a 0x1b8c2aa49cf83a2)) (q (w 0x274e2d085c293a3 0x19824dbc29d136d 0xc324eac20d0426 0x63429649d785b2) (w 0x257a4edc55b13b3 0x17fc17789930452 0x277617683149327 0x113a4efc8f10891))) (q (q (w 0x269c31a49e1880e 0x27961fe841893c7 0x9ba4f3c5af0b9d 0xbac4af485b90b6) (w 0xbac4a849e98bfe 0x25462ff82290442 0x27ae15e80d3131d 0x1cea4f6c5ad0729)) (q (w 0x17fc2ab89510aae 0x114c203898c93df 0x27c62ac8394931b 0xe524f9c34b0709) (w 0x172a4fac3e307da 0x5dc0d349f78b5e 0x137c26c869a93f3 0x137c26c857093f7)))) (q (q (q (w 0x25be1fe896e93fb 0x17b24ffc5510bb9 0x12a42834a018792 0xf661ec850a9407) (w 0x281611482210389 0x281e06b833b089d 0x98a504c4a90e9d 0xd141ca4a0b857a)) (q (w 0x1e9e20387a6941b 0x1132507c2a5061d 0xb5c42d4a118696 0x14ac101819290b7) (w 0x8c1be42038a62 0x3042174a13870a 0x258e4b1825c942b 0x113250bc04306fd))) (q (q (w 0x3a50cc34d01f6 0x22c0984a1b881e 0x1514266879e943b 0x19a633482188f3f) (w 0x1b5a455c59d1155 0x287e29e83250d1a 0x111a510c0510361 0x17dc2964a2389e6)) (q (w 0x17022fbc5d30a56 0x2bc08e4a258546 0x28a631188bc944f 0x28ae09b83db0a11) (w 0x165a28bc3e10a2d 0x70c17e45978c0a 0xaec47c42f985f2 0x172217ec60105d6))))) (q (q (q (q (w 0x135421d48f98c12 0x28be2618432945b 0xacc4ab8a051181 0x2534464492d925a) (w 0x2542464c60105de 0x11449e49518aae 0x28c62a0857e927b 0x24b2519c0f70891)) (q (w 0x7f447e492d8c16 0xc7c49c41fd8582 0x25241758316946b 0x43c0218114946f) (w 0x28ee1dd83409473 0x148251ec4090861 0x10c251fc54302da 0x163c2e78a418a3a))) (q (q (w 0x14b2521c25d0b1a 0x42a04cc52b0132 0x21c2522c0c300e6 0x8144a54a47863e) (w 0x2926203844a9297 0x134a525c1910a61 0x1b9c526c0db01be 0x15c2527c571071a)) (q (w 0x101c2154a518c92 0x17a44a5889294a7 0x22da52ac2f30bd6 0x119448c40cf819e) (w 0x295e22887ec9233 0x230a52cc4c30ba1 0x135c28342c7858e 0x122c20d44d78946)))) (q (q (q (w 0x182c3ee4a5b890a 0xc5c14787fa94bb 0xb42164a5f863a 0x91448a4a618856) (w 0x40a531c26304ba 0x11a43d64a658272 0x34419784328f5b 0x29a61a3852a94cf)) (q (w 0x5a41314a6b8ac2 0x29be2ab85e494db 0x29c62ae84f10bd5 0x1742539c1dd02e1) (w 0x8bc4184a75858a 0x29e616285cc94ef 0x297c1314a7b8bea 0x29f61a5838294bf))) (q (q (w 0x57253fc4d10b9d 0x16ac40e4a818c92 0x4c400e810c903b 0xf1c225401d8186) (w 0xea42174a838892 0x8541864a85885a 0xa5414785e8950f 0xa562cf87c8851f)) (q (w 0x1452544c2350b11 0x13042194a8b829a 0x111c0268448951b 0xd4e1a9844c951f) (w 0x1482548c45b0b35 0x137414a4a938a7e 0x115c06387f2952b 0xf8c1c34a97880e)))))) (q (q (q (q (q (w 0x1fde1a687f69533 0x15fa4a1c9430ba1 0x103c05a4a9b845e 0x2a7607880b9048a) (w 0x27da54fc40b0859 0x3d41a949f78a7e 0x1dc364435389da 0x2a8620588328d93)) (q (w 0x1faa40bc4e9102d 0xb5c18447eb8c1a 0x13ac2d8849c9547 0x2a9e2c585c8954b) (w 0x8d4554c2d704dd 0x2ab62068a8e9557 0x27a557c40f0f85 0xb2c3ee4ab18116))) (q (q (w 0x16ac165893a9567 0x2ade1f1857c956b 0xdfa55cc32d0a3d 0x3d4226806f078a) (w 0x514062812a9577 0x33422b87ec957b 0x294e1968a528fdb 0x147a55fc40d0891)) (q (w 0xe1a539c52314e6 0x2ec5504ac187ea 0x3cc03781128177 0x2b0e30487dc9543) (w 0x16ac29f85f10b91 0x2b1e177827a958b 0x9e2564c4c30855 0x13542884acb8312)))) (q (q (q (w 0x5a405c825e959b 0x2b463cc8270959f 0x113422483571435 0x1f5610d87d49437) (w 0x18d2299c5570a65 0x22d2569c2db05ba 0x766290851f03b2 0x1bea45ac53f0fba)) (q (w 0x182c2e84ad58272 0xae44f34ad7858a 0x12a44414ad9838a 0x12dc206881695b7) (w 0xf841f58394902f 0x2b7617988fa87d7 0x17240ef82890389 0x1b141294adf8b9a))) (q (q (w 0x288e2068a228d8b 0x1872570c2a70b85 0x95c11a82390036 0x25e40ae4ae384a6) (w 0x804312864901ca 0x73c2e24ae58cc2 0x24aa573c2a704a2 0xc5c47e81fd0b1a)) (q (w 0x10fa0fec2ef0c02 0x24ae0728271007e 0x209a574c3b30681 0x15e2413c2d709ba) (w 0x3ec3f04aeb874a 0x1f8646b894e81f7 0x3f23d3c4530f4d 0x1b7207ec187015e))))) (q (q (q (q (w 0x1f1421e46dd8d2a 0x2bb603081088f8b 0x2bbe20384531065 0x1a247dc55711f5) (w 0xe841b440698c5a 0x2bc60a8831a8c5b 0x2bce2cf84dd0bad 0x113a57ac53d0b81)) (q (w 0xd742824af781ae 0x23be09988ee95f3 0x252415782eb1215 0x11b4419490b946e) (w 0x28de1e483589293 0xcb42184afb8a5a 0x2ade2ae8ab695fb 0x17da57fc0e115a1))) (q (q (w 0x11c43ec45f78aae 0x219623888648fb3 0x43c085807f08ed 0x2c0e2f8893a9603) (w 0xaac192868b0ce5 0x2c161e285188ce7 0x2222583c39b0965 0x1604437488989ba)) (q (w 0x1f12584c9b50766 0x2aba585c441124a 0xfc42bf4aaf81e2 0x131c4a14b0d8a8a) (w 0x101c22889549287 0x2c46262842c961f 0x294a47dc5f111f5 0x11b405d4a5388a6)))) (q (q (q (w 0x2abe2308aae8177 0x143a35fc4710d7d 0x11c4364450f8bfa 0x2ad62f88ab48d93) (w 0x1e5a55ec2bd1579 0x17fc48547978976 0x7f60a281fc9217 0x2b3a464c14d1191)) (q (w 0x12b43c24acf848a 0x1284253838c8f0b 0x2ace2658ab29627 0x17444d1858b1481) (w 0x34c16584d10b9a 0x1bd437787029347 0x1bd635185888ddf 0xcfc071826709a6))) (q (q (w 0x290621d843d0efe 0x1a8a58ac3fb0646 0x2c5420c4b178cc6 0x17cc42f4b1587f6) (w 0x2c6e07087809633 0x41258ec6ab0dad 0x2c860708b1f80ce 0x11f21d4c3a911a1)) (q (w 0x11f6289851507ea 0x2c8e13f828104d9 0x10ec1b483f912b9 0x2c96070810492bb) (w 0x6ca593c69b0d59 0x139a594c06d030e 0x10b2273c66b0d7a 0xdd606a843106ea))))))) (q (q (q (q (q (q (w 0x1af6071823d04e1 0x2cae25688bb0831 0xcf443d83b506dd 0x2cbe0e3815e965b) (w 0x3a2f7c5ef0e39 0x2c142894acf959e 0xfc42648514960b 0x101624584049663)) (q (w 0x9bc136803b01d1 0x10c023844c81d3 0x122e1a588e48087 0x23962d284e10bad) (w 0xd02145c28b0bb1 0x8dc1294b338d32 0x14241cd8506966b 0x2ce61e98634966f))) (q (q (w 0x2c1c59dc66d0d6d 0x2cfe24784f8967b 0x17725a0c84b0ec1 0x116c2cb4b4389c6) (w 0x1abc26e85dc8b2f 0xfb42ba46af8b12 0xb444ea45758a8a 0xda25a2c30b061e)) (q (w 0x24025a3c3d3067a 0x3e4224490191fa 0x173c3864b49881e 0x14625a5c49f0952) (w 0x4325a6c15108ba 0x181a5a7c0f50086 0x1ac42574b5181ee 0x7bc4394b538cbe)))) (q (q (q (w 0x1294569863512b6 0x2d56153829f095a 0x2d5e271833d0875 0x155203ec46100f9) (w 0x60443c4b5983d2 0x17b236fc27b0dbe 0xc84430487985e6 0x2d76236843296b7)) (q (w 0x2d7e11a80e104dd 0xd625b0c5ef0efd 0x13c2954b63808e 0x1a541a04b658a5a) (w 0x3dc13c4b678ae2 0x167c26e8b1496d3 0x2cce2698b32962b 0x2dae13885871159))) (q (q (w 0x1622209c4130a41 0x1a842c44b6d8806 0x2dc6071843c96df 0x216e26e80e110b5) (w 0x22b25b9c8e704d9 0x2982172c0e105ca 0x1962530c4c3080e 0x198a5bac651039a)) (q (w 0xc325bbc29b0542 0x186c3e94b798272 0x2dee0ad81a88fa7 0x2df62d084a50b7d) (w 0x43a5bfc59f0b81 0xfe420d4b81818e 0x2e164b482009707 0x9425c3c02b02e1))))) (q (q (q (q (w 0x12944f24b89846e 0x2e2e11c800693cb 0x2cd2353c6a707bd 0x19c1b84b8d853e) (w 0x2e460f581a6971f 0x2e4e10081790c3d 0x2e562d1829f0b81 0x20425cbc04d06b1)) (q (w 0x4e44474b99863e 0x2e6e253850a911f 0x38401c803716d5 0xa1e1438118973b) (w 0xc2a5cfc6590ca1 0xee41b44ba1859e 0x2e7c0bd4ba3876a 0xb641698660973f))) (q (q (w 0x2e9e1fd8b2a974b 0x29d630684cb14e9 0x9ca068c0d1122d 0x1941b7491782e6) (w 0xf6625583d89753 0x942540ca810401 0x65e1848873032e 0x2a1a5c0c1451701)) (q (w 0x37c0824a878276 0x6c0d44bab80a6 0x1a345d28b42975b 0x16225d7c32510ee) (w 0xeec48e4bb18912 0x2ed6271843b1767 0x2ede33686b70961 0x293452d86bb0961)))) (q (q (q (w 0x10741cf843f0876 0x12c25dcc3fb0836 0x12944e94bbb8716 0x27364e6875e93a7) (w 0xb843d5877d0ea1 0x2e424e6c2cb139a 0xb7c0808b919312 0x175c2ee85090b4e)) (q (w 0x127c06b84b1139a 0xa1411f49cd8b72 0x6a40f2817e850b 0x13241ca4bbd834a) (w 0xee432f4bbf8972 0x296c2588bb90d62 0xfec20d841d073e 0x40c5268b129773))) (q (q (w 0xfec20d84ff09b6 0x134c02981049783 0xb3c4ad4053949a 0x2f1601f81a49787) (w 0x16240af81bb047d 0x19443258489177a 0x1a8c033833d149e 0x293430b861b0c4a)) (q (w 0x10ec06f80db01c2 0x16742eb423f873e 0x182455945cf8b9e 0x1c7a5e3c7791567) (w 0x1d425e3cbc70f96 0x2eec1a04bc9956a 0x2f362d18af49797 0x12c45e7c5a30b81)))))) (q (q (q (q (q (w 0x14f41a086590716 0x84c35986c10d2e 0xc1c0f286510caa 0x6945de81a90272) (w 0xc8c00a801b1336 0x10741cf8717047e 0xfec21d824d0836 0x2f463c080df01c2)) (q (w 0x57c0d381b902fd 0x1c7a5e9cbbd165e 0x2f1e1658bc70996 0x1894328864b17a5) (w 0xeec4e64bd58c36 0x19ec1a08ae90716 0x195432986b30d2e 0x5400d8bbd0ca2))) (q (q (w 0x384126823f0646 0xc0421d878101be 0xfec20d841d073e 0xb8415e83128cf7) (w 0x2736391891d0d67 0x2ba61c686571779 0x1c8c25289cd0776 0x266c0d481330416)) (q (w 0x19ec11f80150036 0x93420d841d073e 0x10ec3c080df01c2 0x18043a6467b87f6) (w 0x19ee33d8bd0939b 0x185c4d983b50719 0x2f4621c80db149a 0x19645e78bc70e45)))) (q (q (q (w 0x1c5c18382130a7a 0x1944360866b09c6 0x266c27f80e1177a 0x6c0d481a503ca) (w 0x106c1cf8bd1002a 0x107433d8a5b1756 0x138c5744bc787f6 0x6a410581330d66)) (q (w 0x5400d899b178e 0x19ec52d80e117a2 0x106c20e839f1756 0x16c43b46b387f6) (w 0x10fc08283b900ce 0x107452d839f0d66 0x19ee33d83fb0836 0x2cca359c29d1799))) (q (q (w 0xb5c2ec4ae98772 0x16a62d485889667 0x1d425e3c4e10719 0x69a5e6c74f0f6a) (w 0x6a2597c1a5165e 0xd8430b4bd7839a 0xd8443b4bd9802a 0x10fc08283b9002a)) (q (w 0x13fc00a810897b7 0xfec20e841b1782 0x19ee33d87109783 0xc225eec5bd04ad) (w 0x1c5c4ea87a303d6 0x162411b824f0cc2 0x14c35d84b10912 0x2ef40ac86250d5a))))) (q (q (q (q (w 0x2f6430d86510c2e 0xe7c21d80df01b6 0x107420d823f01c2 0x293a029c3fb0f02) (w 0x185c19e8053094a 0x10ec3c080df01b6 0xfec20d841d073e 0x25ce4b982aa80a7)) (q (w 0x95c3894bdf8392 0x266c0d48717060e 0x107402980150036 0x24a029c67b07f6) (w 0x198410781a703da 0x5042448589046e 0x2ef40ac84b1010a 0x185c084835d0d5a))) (q (q (w 0xc04070823f17b2 0x18fc52686bb0c4a 0x1864317861b0ca2 0x1e0406f843b01b6) (w 0xfec20d841d073e 0x185c19e8a4e810b 0x10741cf8085094a 0x1e0406f80db0836)) (q (w 0x2f7a042c3fb0876 0x1c4c12a8257046e 0xeec31a41ed8602 0xb84189423f923a) (w 0x8dc14c82a7047e 0x1294389825504ae 0x6a410581e503da 0x4cc1cf801b034a)))) (q (q (q (w 0x16c4cd841b083a 0x10ec0708053010a 0x14e33d83fb0f02 0x296c5d58bd117b5) (w 0xfec20d841d073e 0x2e9c1c6405380a6 0x21627084e30b3e 0x2ef20f6c67b0e25)) (q (w 0x7941aec6590ca2 0x724317c1a50352 0x95412b8a4f846e 0x6c0d481ed17a3) (w 0x402d841d164a 0xe32029c3fb00a6 0x36c5268617067a 0x7944b941ed81be))) (q (q (w 0x6940d482370392 0x7b400d825504ae 0x12a45ec81090272 0x106c20e84a1094e) (w 0x10ec06d80df0e26 0x14c5e083fb0f02 0x7cc11f40538cf6 0x1c420f6c91d0efe)) (q (w 0x18243ec423f80a6 0x1f662f9881c8cf7 0x1c9240ec3f506f9 0x11c440e47d98fb2) (w 0x64405c800e97b7 0x2f6e5ed871897bf 0x263c13c896317bd 0x1ad45e549638482))))))))) (q (q (q (q (q (q (q (q (w 0xc9434286890d22 0x1a4621d803d073e 0x15c4322865317a5 0x38c5e94bcb8cbe) (w 0xe34326865709a6 0xe525efc33d06c2 0x29045e94be189d6 0x19342cf887706c2)) (q (w 0x2d9a520c38d0cae 0x24741dd8a410646 0x200a5f1c4a51483 0x9a45974803818a) (w 0x195c5e94be58b12 0x2f9e28d86a30c8a 0x1a4405183610b12 0x10ec01e87c90c3a))) (q (q (w 0x12245ef869097d3 0x10ec01e839f17d2 0x1a461fd87810e2e 0x2f7e0b9824104f1) (w 0x1d1413589ff0a5d 0xcec06b873717be 0x27fe0b983fb0876 0x2f7e32c865102fd)) (q (w 0x2f7c16b8a3b0bb9 0x269c10989d50d2e 0x6a40d281e513fe 0x1a4419180150036) (w 0x1e041fd843b007a 0x10ec01e839f17c6 0x1f2a348c78107f6 0x27fe24f87250596)))) (q (q (q (w 0x1c7c39187d90e25 0x16242448bca8fb3 0x28ee5ea80a317ce 0x1a8c325848917c9) (w 0x2f5631380e69797 0xd042c486970d59 0x1de25f1c38b0912 0x1a443ec45338a66)) (q (w 0x31412087e08fb3 0x1f8639b875f0e8a 0x6e40f5815f0345 0x16ec4ea830905ce) (w 0x146c32685890b46 0x1a14347868d0cee 0xe7c30b83250146 0xa745e74677807a))) (q (q (w 0x1b043598658979f 0x7941098bbd0ca2 0x5400d81a9034a 0xd8451d46b3873e) (w 0x1f843598677067a 0xf41cf80d707f6 0xc8c19e88608cef 0x5cc5ed85328d83)) (q (w 0x1b0430b801b034a 0x129433b80e317b2 0xe7c18f86910fb2 0xf419d841b083a) (w 0x1bec3c083fb0876 0x25343a74533847e 0x185418e82bf055e 0xafc52e467782a2))))) (q (q (q (q (w 0x19ea33bc6770eee 0x1cfc39c87411012 0x19345e946778cee 0xc94342868f0c9e) (w 0x6a410586768cf7 0x19de180867b0036 0x19dc191833d1475 0xe7c24f80d707f6)) (q (w 0x258c3a64677807a 0x1c4c39187eb057e 0x1a1428d85890b3a 0xd845ec83250146) (w 0x127c06b8677002a 0xfec21d803d073e 0xeec5a146778f02 0x9ac1348be316ce))) (q (q (w 0x2f6430b801b034a 0x1a461cf803d01c6 0x1b0426986251795 0x38c5ec83fb0646) (w 0x1a443ecc39f007a 0x1e041fd843b0cee 0x1ed44ff87788cef 0x19dc24f87230e26)) (q (w 0x10ec01e8a408cef 0x1d42348c78107f6 0xaf452f898f139a 0xc0440680c5157a) (w 0x1d0c46487348f6b 0x10ea3dac7b50e7e 0x6940b983fb125e 0x38c3ec86170036)))) (q (q (q (w 0x127c06b86910f6a 0xfec21d803d073e 0x1a4633b84a50f02 0x38c1dd891d0f69) (w 0x541b08bd910ee 0x14cc33b84a50d22 0x127c06b823f0df6 0xf420d841d073e)) (q (w 0x14ce3c083fb0876 0x2d2c3f7856f06f9 0x12a438682cb093e 0x1d7440187448cef) (w 0x14241828b428d23 0x83431a83b30776 0x16223dac213134e 0xc07347e18506))) (q (q (w 0x39e58988770c6e 0x16742eb87c90776 0xe7c18f87030cee 0x1c04250803d0676) (w 0xd843ec8a3a8cef 0xe7c1fd8323067a 0x11ec33b4703807a 0x13ec20a8593086a)) (q (w 0x11ec55a870e88f7 0x1c0c25486fd0e1a 0x11ee3c083fb0876 0xeec0d2826b1685) (w 0x2f6430b8b670036 0x39a33bc03d01c6 0x1a3a073c4a1073e 0x1a6192867b00d2)))))) (q (q (q (q (q (w 0x1a433dc0151759 0x39c1d985090276 0x1c0c33b803d0f6a 0xfec21d839f0942) (w 0x1a4439b40698f02 0x12841cf867700d2 0xfec21d87030952 0x2f22034c47b0f02)) (q (w 0x19de25487231006 0x694348c1730a61 0x38c5ec86170036 0xf419d839f0cee) (w 0x19dc3d4851e8cef 0x8fc381847b00d2 0x1e041fd843b063e 0xeec5b340698952))) (q (q (w 0x19de177827688f7 0x4cc167860b062d 0xeec39185091686 0x1ea621d88770766) (w 0x17723dac1450625 0x82c3da82cf08f6 0x1ea400a801b0352 0x10ec01e86fb057a)) (q (w 0x9043c6447b8e26 0xc723eccbcd0f53 0x82c28481331352 0x2d9c00d83b30352) (w 0x1f640718bd90c2e 0xf41cf849f057a 0x12843c083fb0876 0x29ea3ecc3010952)))) (q (q (q (w 0x1d043a187eb8b56 0x1c0c23d86fb0fb2 0x10ec3c0823f00d2 0x12841cf849f07f6) (w 0x106c20e85330952 0x2f544ea406987f6 0x14ce2f887ee88f7 0xf430e47038b56)) (q (w 0x1e041fd843b0fb3 0x202611f86fa8fdf 0x20360ac82a104ad 0x23260ac81c904ad) (w 0xeec4a6c5a50719 0x6a24b1c5dd0bb6 0xeec5db49cd8396 0x27fe2ed85dd0b4a))) (q (q (w 0x1e4436082db1029 0x38c3ed81590c2e 0x1e0421d803d046a 0xfec20d841d073e) (w 0x95c52781a88f23 0x56c3c8481584aa 0xa6456147918fb6 0x127c3f7823904a6)) (q (w 0x205251dc3fb0836 0x28ec40ac15b002a 0x10743c0843b007a 0x2ef251dc79107f6) (w 0xb6c4d24a4186c2 0x1a411f8a3a934b 0xa7c0f64a3b8e3e 0x8e41298723094a))))) (q (q (q (q (w 0x106c20e839f0876 0x23241ae41ed87f6 0xf440a41e583ca 0xfec20e87810876) (w 0x9540ac81ec86bb 0x1e441ae87ef0472 0x7b611f8a3b00d2 0x20562d3827f0bb5)) (q (w 0x69c5d281ef0bb9 0x19d41b089890556 0x2c4c5b3869b0c6a 0x205425484a70942) (w 0xcf45d786729193 0x94c40a88c90776 0x56c0ac87ef0472 0x10743c0843b007a))) (q (q (w 0x106c25484a70942 0xd743f7467387f6 0x1e4433982550472 0x7b60f6823f00d2) (w 0xc7c1aec53f0a49 0x1e462ab852a8ce7 0x18723f7ca410c2d 0x6a2464c03d02b6)) (q (w 0x8dc3ec801508f6 0x11ee01e88c904aa 0x1dec3a786770eb9 0x12942c482330ce6) (w 0x185c36086ad0912 0xfec0ab815b0c4a 0x19443f74677873e 0x106c20e839f0c36)))) (q (q (q (w 0x1e041fd843b007a 0x6940f281a88ca3 0x95411b8651002a 0x107406b847b0cee) (w 0xfec21d803d0836 0x19cc39141e58f02 0xc92328c2a302ae 0x1adc32f868b067a)) (q (w 0x19ce1cf84b10d62 0x2c9a33bcb170b11 0x146c34246b7867a 0x162435b87ef864a) (w 0x23261cf86730b76 0x1c8c38b87ab0e49 0x127c1fd88c9094a 0x1a6c2d447ab8532))) (q (q (w 0x16222d4c33d0d6e 0x19443d54a3b8d5a 0xc11c825504a6 0x10ec20d841d03ca) (w 0x7b411f806907f6 0x1946162874483cb 0x1eae25684a50ae1 0x2eea520c29f1711)) (q (w 0x195c0bf43898712 0x2ec2527c33d071a 0x10741cf86c10d5a 0x29761fd82350836) (w 0x106c20e839f0c2d 0x29ee265872294bf 0x297a55ac15b0fb5 0x2ad431283fb14ba))))))) (q (q (q (q (q (q (w 0x16fa52ec0e301ca 0x29740344abd8b06 0xfec0f287810876 0x2be657c841883cb) (w 0x8e42d487e104a5 0x10741fd86b70d82 0x2be41fd84a1094e 0xfec3c0843b007a)) (q (w 0x16a42548af88b53 0x1aba2d4c3fb0876 0x1a2c14d83030a36 0xc9412985090d0a) (w 0xc11c83b30776 0x10ec01e847b01ce 0x129c250878107f6 0xfec21d878114ba))) (q (q (w 0x2f645bd40e78b52 0xa0c51d447b8c2e 0x1a340ac86750556 0xc9412982550d1e) (w 0x2f4228dc0030472 0x2f6423d815b156a 0xf4073851b0c2e 0x16a43c083fb0876)) (q (w 0x106c1fd841d094e 0x8fc0f681e507f6 0x1a40f283fb10ea 0xa641c9852480d3) (w 0x79629f8ac301cf 0x39e29f80e70fb9 0x1b020f6c49f1589 0x147a23dc321067e)))) (q (q (q (w 0x106428dc31f0a7e 0x1c8c0f6c3fb03da 0x23e41f289ec8b53 0x18240a38b310a2a) (w 0x17bc3bc46858996 0x1c3c3bd853f0d0a 0x135411f84350b52 0xe45e245a980d2)) (q (w 0xec01a81a48d0b 0x2eda342c685087e 0x106c20e868b873e 0x1a426e84e109c6) (w 0x2b5a2d4c3fb0b52 0x187421f468f8a7e 0x1f8607180a68d5f 0x22f237ac5d50de9))) (q (q (w 0x95c0ad880d0c32 0x27e245ec2530472 0x1a6c31a805713aa 0x83431148f990ee) (w 0xec29e81a70da2 0x23e41dc843f006a 0x160c11b85c1117a 0x203412b825302b6)) (q (w 0x1b0435748bd8546 0x1abe1fd82390c2e 0x1b060cf819903e9 0x1b043f7c36f0fdd) (w 0x1a8c3408663037a 0xed41df83bd09c6 0x16ec4648589164e 0x9541298159053e))))) (q (q (q (q (w 0x12b445e84a90d5e 0xfec20e8a5b0836 0x69c10783de837b 0x15c354817706de) (w 0x21dc3358635067e 0x1a3436b8af4841f 0x10fc01a836f064a 0x93c10783b9076a)) (q (w 0x1a140ac8583046e 0xed401a87ee849f 0x23241078589087e 0x93c129829f0b76) (w 0x12a40de868502b2 0x107452d841b095a 0xa9c31741bd87f6 0x5412a8257046e))) (q (q (w 0x10740de800102b6 0x155c29641bd87f6 0xcfc02b836c841f 0x4fc173830a849f) (w 0x19840df86410cfa 0x14f435086d487bf 0x6f2317c5890b82 0x6f62d48069047e)) (q (w 0x10fc07184d30d45 0x12a42dd88c90b12 0x106c20e8a5b04a6 0xfec11a892b156a) (w 0x6f60de85a900d2 0x28c21f836117a5 0x192a2d4c32509a6 0x2cbc33ec3250d1a)))) (q (q (q (w 0x10fc01a803b06de 0x1a1600083b9076a 0x15c597803b087d 0x1a6c43b864b067e) (w 0x1622342c0010d0a 0x158c58c46a98baa 0x18ce07186328d5f 0x10fa354c23d0d52)) (q (w 0x540d2834104d2 0x1624269801b0646 0x138c1fd86ad0d52 0xfec28d841c8d53) (w 0xc5a360c7230a37 0x2cba17ec15105fa 0x3940bc843f0072 0x5c2323c6470c36))) (q (q (w 0x6f438947ef8a9a 0x23260b9820e917b 0x20b247cc23b0b11 0x168c47c40cf819e) (w 0x27b63d4871491f3 0x1f1a354c6950d51 0x42c087805106de 0x10fc06b80c5028a)) (q (w 0x296c27383b9076a 0x106c47684ad00d2 0x1f1e38b819507f6 0x1c3c300814d08f9) (w 0x10d420a87c70e12 0x1a426a80530b26 0x127c4768717032a 0x22f223ec3fb0836)))))) (q (q (q (q (q (w 0x146c391847d032a 0x1c4c4f686fa88fb 0x1a6c34286a88e13 0x6f41fd80850f56) (w 0x65403484e309c2 0x1c24354c4ad0b3e 0x14c1fd87a1083a 0x65423e8717037a)) (q (w 0x16ec33b447d8d82 0x19044ea4709853a 0x18bc18585a3027e 0x9a6134826b0e12) (w 0x1940f5813f0619 0x1a340af83250346 0x1ab4106864d0c86 0xa945f387090d46))) (q (q (w 0x187405185bb0b12 0x1a1427383b9087e 0x83410a83de84d7 0x4fc032832487bf) (w 0x57c32586410d1a 0x2f7a2ddc1a3034e 0xc2418785bb03d6 0xf7e31785a307be)) (q (w 0x19041928ba9027d 0xb9c33c867f0d0e 0x6e41098309061e 0x187405183df0376) (w 0x139c1dc83b5087e 0x14c0de826b0d0a 0x23b40348a5b083a 0x11f41fd841b095a)))) (q (q (q (w 0x1a14359426b832a 0x296c20d84ad083a 0x65403481bd08fa 0x2c9c2c442e787f6) (w 0x195c34485a907bf 0x167c04285710c9a 0x1a14173826b09c6 0x1a452d841d037a)) (q (w 0x6541fd841b095a 0xa9416a8660810b 0x4fc4ea8b45061a 0x18fc356806511f2) (w 0x297c3238625165a 0x10fc07181bd0d0a 0x107435484e70772 0x106c25688ed14b6))) (q (q (w 0x65423e806900a6 0x9a209fc08507f6 0x6941068213042a 0x4fc00d80150352) (w 0x1aa427383b9087e 0x12b44768a5b083a 0x11f404283fb0836 0x1b040ca805300d2)) (q (w 0x7bc0f5895a80a7 0x17cc3dc8a5480d3 0x86c47e40858482 0xbbc300831b062e) (w 0x6f611a892a827f 0xbaa134c07f1581 0x88c175426b8a86 0x1482173c317063a))))) (q (q (q (q (w 0x16a60b2847d8a86 0x257a2ddc0530e21 0x1f5418d462f85e6 0xba43ea431b85d6) (w 0x2302323c31d062e 0x191c15989570faa 0x90c3ef85ec8c8f 0x3f413a46798b1a)) (q (w 0x1b7c0e28247052e 0xc6043803081fb 0x148a342c2a30b89 0x1aa618f868982d2) (w 0x1982359c58304a1 0x1f02384c29b0542 0x1acc2e147b98676 0x11c403f89528f8f))) (q (q (w 0x22f619f843e8fab 0x22f2134c47104d1 0x50c37848bd81ca 0x23e615c87b29183) (w 0x23e2495c2a10c69 0x259c17a85b914f6 0x29b438842f58be6 0x1c0c5e0870c92a7)) (q (w 0x1c0e3d084a9093e 0x1c8c16580c512a5 0x1e8425480530e06 0x1bec45787148e07) (w 0x12b424284e70772 0x14ca4a9c7230f42 0x254c2d587a1093e 0xe7c20e45338e06)))) (q (q (q (w 0x12141fd895389ce 0x1cba4afc7030f42 0x2cb438c49679602 0x16ec432810b00a2) (w 0x10d420a80c512ce 0x35c40780530b26 0x1c0c4af83b911e6 0x1c0c38f45338a66)) (q (w 0xb1c067894e90cb 0x2b2a067c2411012 0x139c1dc88f301ae 0x33c3d084ad090a) (w 0x33e29987030482 0x219406780850e45 0x1e8424f84d50a66 0x12a425684e6810b))) (q (q (w 0x22bc1dc87a1090a 0x2160428712819f 0xb9c15882c10635 0x17cc47c42b18c02) (w 0x1e84254871e85cf 0x87411281c48637 0x18cc14387e08a67 0x95420e801b0c3e)) (q (w 0x18ec1fd81bd046a 0xc6c5628722850f 0x254a18dc7a1093e 0xa1c35a4703890a) (w 0x121438183890d76 0x53438b428787f6 0x4fe09f87168d6b 0x1c54404831b0d6a)))))))) (q (q (q (q (q (q (q (w 0x18640e788dc8fc3 0x95c2c1801b0b82 0x37c06d881b04a6 0xa8c47986fb00a6) (w 0x121427383b90fc2 0x12b418d84fb010a 0x72415547e18f42 0x190c0a082370126)) (q (w 0x42412a82570cea 0x5400d80190d76 0x10741da83bf0712 0x1e841fd8bb90e06) (w 0x6618d84fb010a 0x193c311817d03e9 0x8dc18383030542 0x95c1df83bd0d62))) (q (q (w 0x2edc258810904aa 0xe7c00a801b0002 0x1bec20e80191772 0x121402983fb0fc2) (w 0xc6c27d80850f42 0x1ca415887448033 0x4fc0fe872a82fb 0x14c27d880f02fa)) (q (w 0x170200cc31b0032 0xc7c2c181571272 0xfec20e825304ae 0x64042813f8546) (w 0x5f65d187028033 0x643a786af05cd 0x1e8418d849f09aa 0x7f61198aca83eb)))) (q (q (q (w 0x7d400c82f50e45 0x185a00cc31b09aa 0xd6c3ed841d0036 0x186415388dc83eb) (w 0x5f41918ae30fb6 0x10fc07181f50e32 0x121402984e70772 0x12b41fd81bd09f6)) (q (w 0x1e840428019019e 0x13ec3d082870636 0x1c9404280190636 0x86c11180fc8033) (w 0x17d416282ef062a 0x2c6c37d40858b56 0x3f617986de819f 0x1c9a0bec01b14bd))) (q (q (w 0x1c8a0fac7291006 0xb9e3d082878952 0xb1c07e41ed83da 0x1e0406b88090e2a) (w 0x123207ec7130032 0x33c07e42f58b42 0x1d456740fd8032 0x31406b810b00da)) (q (w 0x1c4c3c0880f0b76 0x3f607e801903da 0x8e400d847b14bd 0xfec1298257083a) (w 0x7b601e82a313a6 0x5f620e817d04a9 0x10ec19d87c11011 0x33c00c871507f6))))) (q (q (q (q (w 0x924565448d8032 0x51c15887168963 0x123418d80530e22 0x14c40c282b88563) (w 0x15da246c4cb0f96 0x1c8a273c557044a 0x7b4388833b091a 0xc6c1fd843b00a6)) (q (w 0x3f400c82b10f02 0x7ac0bd40198e4a 0xac635e863301fb 0xc6e25286b70b11) (w 0x1c52246c18904e9 0xb740bd45f58f26 0x2a8230bc26f04e2 0xc8c20e463388e2))) (q (q (w 0x1abe1918b5a8c87 0x1aa61fd86a90839 0x1abc20e45bb8b76 0xe6c1b846b787f6) (w 0xfec2cf831a8dbf 0x16ee2dd87128637 0x942381c7b9087d 0x2d641844727839e)) (q (w 0xf9428a47e18bb2 0x22be30a888690cb 0x35c35681fd0b11 0x642cf83fb0e06) (w 0x138c270839f0d36 0x261c18441fd8032 0xe7c0fe8bb68e07 0x6427184e109ba)))) (q (q (q (w 0xc6a0fec7a11022 0x1c5218dc47b0472 0x6c19241fd83fa 0x14c0fe871091bb) (w 0xa8411c867683fb 0xb642d28ae30c3a 0xe7c1fd89ff0ce6 0x19de19189a7007a)) (q (w 0xb6452689d111c9 0xe7c4ff86770ce6 0x10ec00c8b570646 0x16ec0fe878107f6) (w 0x19de1c483408ce7 0x7f41fd87b90875 0x23de32c88f68f73 0xa8411c815d04a9))) (q (q (w 0x2c4c571861d0c9a 0xf42dd80530ce6 0x645ab83230f02 0x18760fe83fb0876) (w 0x1f72339c60b14ed 0xc0c57148f992ae 0xecc1dd85090bba 0x1ee438a493996ce)) (q (w 0x12841cf89388f73 0x187420e4939807a 0x10ec11f85bb03da 0x7f43dc878107f6) (w 0x1074252831a8c3b 0xc6e1fd859f174e 0x54418d892d0e61 0x16ec00c861d0e56)))))) (q (q (q (q (q (w 0xfec21d87291012 0xc6e0fe80530f72 0x2e9434b86b90ced 0xe7c4ff8ae30542) (w 0x16ec00c81ed083a 0xfec21d803d047e 0xc6c27d81fd0f02 0x24a442141ed8f72)) (q (w 0x1cac0a88633021e 0xc6c396847103da 0x1e0406b87291012 0x106c0fe80530f72) (w 0x7340ae41ed87f6 0x187612a82530637 0x11ec58982390c9a 0x12841fd8b570646))) (q (q (w 0x1cac0a2892c88f7 0x2044398847b1272 0x202411f80190952 0x7f43c0843b0e52) (w 0x16ec1fd81ed0e5e 0xfec20d80530f72 0x9bc32b86f483db 0x8d41fd84390c2e)) (q (w 0x8fe1cd836883fb 0x38c26986af071a 0x14c0fe843f0c86 0x16ec0f683fb037a) (w 0x7f600c84e309c2 0x185c32a86970681 0x21821cdc4e30872 0x107412a839f0036)))) (q (q (q (w 0x7f41cd843f01c6 0x8d402984e109c6 0x16ec00c83fb037a 0xb744b1405383da) (w 0x734269861f0402 0x2b8c12a88150036 0x1e04071841d073e 0x8d407f805310f6)) (q (w 0x16ec00c83fb037a 0x14c067401983da 0xfec20d81ed0032 0x14e57d85308033) (w 0x7cc067c1d10cdd 0x7f65b181b483db 0x14b21cdc4dd0f01 0xb2c307447b8ab6))) (q (q (w 0x183e2a681c48b77 0x2c5230bc1490625 0x233429046338952 0x31432e82628c87) (w 0x19362a8852c818b 0xb446646558bb2 0x71233bc5230a42 0x13743bf46f583c6)) (q (w 0x1cae0708a648e53 0x1cda1cdc0e10735 0x7bc2ec472d858a 0x150419585268e5f) (w 0xf2429981fc8e63 0x2b2c3e082470a5a 0xb6438141fd8312 0xa8c1d58a248e07))))) (q (q (q (q (w 0x1ee602a81048f03 0x14a404c56106b1 0x2aac38a40538312 0x21ee0ab852090c3) (w 0x211a466c01b1035 0x241400748478952 0x253e14c896a9273 0x9c44a9c1eb1305)) (q (w 0x1f5440f826892bf 0xfc428c481f87ea 0x1f041bc81b492cf 0x17dc392496b8312) (w 0x954150815c93a3 0xfc41ca49d384a6 0x25ca4fcc3e513db 0x28ee13f89ff839a))) (q (q (w 0x1fc20bdcb7502f5 0x7e618e831703f2 0x1c4a4a2c3db1289 0x28dc1014a55857e) (w 0x297609b8aec946f 0x14ba536c33b0d21 0x1fbc2914a778ab2 0x5bc29147ef8a3e)) (q (w 0xf8c2bf4aa18662 0x16b4502832b072a 0x14fc49d89f70a3e 0x20662ad88189583) (w 0x2062567c9f71409 0xace1598957140a 0x1c6240cc5630a59 0x8e452f4ad79582)))) (q (q (q (w 0xace1598ad694bf 0x2b5e3ed831b0f15 0x255a159c60b0565 0x29da571c5770ab6) (w 0x151c2734a77868e 0x714465881889cf 0x2bb62ad81c49197 0x16bc4ed860f0ba1)) (q (w 0x7542bb4af58b9a 0x156453441d58a8e 0xb342af8adc8aef 0x74c2bf42cd8572) (w 0x147c209852106f6 0x104c0e9852086f7 0x24960b9892483a7 0x16bc534c9db0389))) (q (q (w 0x2b742b182b895f3 0xf561ea850895bb 0x4d603081350211 0x183a57dc6250e11) (w 0x15c357460f8b5e 0x2c5611b86349603 0xae42e6860f0ba1 0x27662b189d88c1f)) (q (w 0x47258bc15904a1 0x15c0d34b198932 0x122e22c848a965b 0x2982597c45716a1) (w 0x18245864a6188a2 0x22be0a688ae961b 0xb3240fc471103d 0x180417e42cd8be2))))))) (q (q (q (q (q (q (w 0x1600282b085fb 0x290a158c33f149d 0xb2c069826309a2 0x1816302885c8c03) (w 0x292a42ec03917b1 0xcac1ca4a43920a 0x2d0e1a48380949f 0x9f25a2c0630211)) (q (w 0xf245cb4b4b8b1a 0x7f637587c103fa 0x95236ec6dd0aa9 0x1441c04b5182b6) (w 0x7fc1074b5b820e 0x151c0ea85ca96c7 0x17c447d855705e6 0xc0c1d541d58b56))) (q (q (w 0x17725bac5d70bba 0x13744378b73124a 0xdce1b988b096e7 0x762458c2d716e5) (w 0x139c1794b7b8a7e 0x232a273c5f111f6 0x21ba299c5330a92 0x1f6421e4549925e)) (q (w 0x1f6626e88b110de 0x21ba465cac50e49 0x36c253810910ba 0x4e440881030a0e) (w 0x94a497c4dd07f6 0x26d442c4b898536 0x95242cc7870bae 0x146c38d4b978472)))) (q (q (q (w 0x1fbc0158a2e9747 0x1fbe196884b08ca 0x28be29f81d91585 0x1fce05f840b0fe5) (w 0x255c5d4c55b0af9 0xc6410f87f0975b 0x27c442f8724843f 0x135438d84bb099a)) (q (w 0x146c24f88890a0e 0xc3c0cf8256899b 0x2ebc14c8af4975f 0x13363898109099a) (w 0xb6426887b30ea1 0xa6c4ea8709061a 0x2ebc06d86250532 0x2eac084810300b6))) (q (q (w 0x146c26687350e92 0x13743de44cd8e22 0x1ece38b85b90a0e 0x2bd23dec5b90f79) (w 0xf443788231175a 0x29743de84dd0a12 0x1fae3f587248f7b 0x1ecc24f87bd0e2d)) (q (w 0x133638a8711099a 0x17323d9c51b1395 0x1374162821f0fc6 0x238c3d987eb0de2) (w 0x133626681370266 0xc345d285f10e49 0x18945d78709041a 0x36c38b8713101a))))) (q (q (q (q (w 0x2eac084810300b6 0x14223d9c711099a 0x182c3d947bd9612 0x8cc13e47b3899a) (w 0x133430588e28fc7 0x6343f144cd8f66 0xb0c4ab8253118e 0x133437d42c38532)) (q (w 0x9e42a688c4899b 0x29623d9c58b0b1a 0x1ecc2e647eb8a9a 0x1b123d9c4c314b2) (w 0x9dc1678309041a 0x94c12b823302b6 0x203438f87b30532 0x1c7a362c71b0e2e))) (q (q (w 0x56c5de47b38c12 0x13343d986c4918b 0x1c4c06b851b1756 0x1c7c3f787188d8b) (w 0x2ba421f47b380ce 0x272e2c382390f32 0x41426687b31745 0x28ba362c7110d8a)) (q (w 0x1b143a4874d0986 0x2d2a362c51b099a 0xc642e687f1031a 0x1fc6266871e8f67) (w 0x7123d9c2c30f65 0xbb417489570fd6 0x183426180d70f66 0x1834261821e85d3)))) (q (q (q (w 0x1bbe3f786ee843f 0x1bbc10f854d118d 0x272c129829914b2 0xba4082806700b6) (w 0x1c443898bab0c1a 0x1c4403086f0843f 0x4cc0a980618212 0x1b145d187f1043e)) (q (w 0xba61808650843f 0xba40fc81330be9 0x1d243a684c30c1a 0x133428d86c5043e) (w 0x7740d741f98df6 0x163418888c70b96 0x191c0c48acb04f6 0x26d416c892a83bb))) (q (q (w 0x1604200878704a6 0x15244d38b370b0e 0x134457a421f89ba 0x82c51042e99746) (w 0x1c7a188c30f0212 0x95c0ab83110272 0x2be43ca44cd8312 0x142424f83d1104a)) (q (w 0x1d0c09c84dd1112 0x133627384cd0e7e 0x1d643af88530a91 0xba414c84cd0e6e) (w 0x1c92174c18909ce 0x87e0c48139043e 0x1c7a188c3930621 0x216210fc5f1043e)))))) (q (q (q (q (q (w 0x2cdc2a485810802 0x1cfc3a1813909ba 0xba40c485f1043e 0x19342eb421f83f2) (w 0xba626e85490b02 0xbea10fc21f0e2d 0x16bc5a5852d040a 0xe4e26581890b9a)) (q (w 0x35c18882990c12 0x1452188c1890206 0x14c26a851306ee 0x1f0419d804d0882) (w 0x132c21a839301ae 0x14542b6852e8727 0x14426a833b0362 0x161c0828799087e))) (q (q (w 0xbec10286ea8363 0x6c406b827d0512 0x94c12b823302ae 0x62426583930532) (w 0x6c618881330c12 0x17cc2e481df15b9 0x132c0d887cb0b56 0x87c0fc87170e26)) (q (w 0x35c16181dc8363 0x77632381330206 0x7720efc60d0e26 0xba43a141dd8c16) (w 0x77c0c481dd0e7e 0x7e421a81b1010a 0xba2042c6fb0e2a 0x14d421d41b18312)))) (q (q (q (w 0x17743c381dd8aa2 0x154429a82e483bf 0x38448b80e10516 0x73413f8b9e83f3) (w 0x2c943c581eb173a 0x8d43ed8b5f04e2 0x24943e2421f81c2 0xb0e44b8ad10517)) (q (w 0x130c48c858b14f1 0x1f6c4df821e85cb 0x2c9438980e1046a 0x71c1874085810a) (w 0xb0a17dc2a104ae 0x1bea161c4dd01c2 0x1e1c5b94085810a 0xfc220431189ba))) (q (q (w 0x187a1c9c0e504e2 0x167432a443f80be 0x139e1e18394899b 0x271229ac1390615) (w 0x11043e286e70776 0x6c60d887148a93 0xc422b6c2d703f1 0x56457245c985ae)) (q (w 0x17d6525800e8be7 0xc3c18582d313a9 0x17ce11a85f28c8f 0x1ffa326c8210729) (w 0xe4427b4651859a 0x100421e438f871e 0x100c5b8439189c2 0xb740ba887289ef))))) (q (q (q (q (w 0x1b1603a800e8cab 0x1442258c0ef0961 0x3944bc46e7901e 0x2c143cb89ec8ddf) (w 0x182423484c30a32 0x1a0a39bc085028e 0x1cdc38f4683918e 0x1cfe29f8ab88e6f)) (q (w 0x1e5e37883db0e31 0x29ba3d9c58710dd 0x33412e47cb89d6 0x22145538ac88fd7) (w 0xbca3f7c4c30fca 0x54440f42f3911a 0x1ffe16d86608fe3 0x23fa407c20d0619))) (q (q (w 0x1b741a0481f8b4a 0x9b443781ef0776 0x3943c385dd11ce 0x39626e882705ae) (w 0x22d236ec2d9101d 0x1cb2407c4d11346 0x934042472d8596 0x2c2440f869a904b)) (q (w 0xc2c2848b37174a 0x207e26e830f0426 0x209e2d282a111fd 0x1ef242ccb3b0965) (w 0x209c40f488589ba 0x207e26e8139110a 0x74c2e785510af1 0x1c5a2e7c53f16f6)))) (q (q (q (w 0x221640788278c16 0x22262eb81f30aa9 0x2d9a45ac5810f0e 0x239e21d843d007a) (w 0x1c4a48bc0c70865 0xc7c45140cd819a 0x17c21b85489147 0x175c0f9837112ba)) (q (w 0x10c418f87870b02 0x134448b443787f2 0x1d9c2a4c32d08da 0x245e2f8880e8f0f) (w 0x1f242e7824d03e9 0x2f5c18741f58e66 0x7d439288ff0426 0x1004244843b06c6))) (q (q (w 0x146c2dc83d3167a 0x2214283849f166e 0x173a0fac50907a2 0x1e1c07287471006) (w 0x142424f83d103ea 0x17bc44289170a0e 0x3962a48435122e 0x7d619d843916b5)) (q (w 0x2ef221cc1910a5d 0x384526815700b6 0x1104196835d01be 0xecc327870f0ece) (w 0x1ac435d87bd07a6 0x146c2dc8b0710b2 0x3a02dcb370a12 0x3442a886ff0872)))))))))) (q (q (q (q (w 0x1c3c47287c90fe6 0x25d42c58a7e86bb 0x207c39c83b38596 0x11fc1ae88d90ece) (w 0x127c27d8593086a 0x10ec19d84890a7e 0x2ae4283805b0802 0x203c38885f10a7e)) (q (w 0x1d9a02dc88501ca 0x2ae426e870f11aa 0x16c38885f10a7e 0x186202dc80f01ca) (w 0xdbc00a840300ae 0xcf45a386b10876 0x1c92072c8590966 0xd7606385f1086e))) (q (q (w 0x1c5448a819105d1 0x1f64458851f0142 0x17c1ae87250a42 0x1414072839f06e2) (w 0x16c09c851b0b72 0x17c429f8711110a 0x21ec0d4405f901e 0xd8c39289a713aa)) (q (w 0x10fc1b640e58a7e 0x100c218831f049e 0x31c072843b07f2 0xf4c1eb869b0ae2) (w 0x17c4388888500be 0x21ec0d1405f901e 0x1554371865702fe 0x175c3e482d9060a)))) (q (q (w 0xf41c5853f0bb6 0x1694200843b087a 0x221402d805f0e4a 0x134440785f10e22) (w 0x2d7202fc73f0e32 0x17c56a40e5865a 0x17ba02dc88500b6 0x203c02d84350be2)) (q (w 0x17e29b871880b7 0x134406380e50e22 0xecc042405b80b6 0x2ae42c9843508fe) (w 0x16e02d84fb0a7e 0xe58ce6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324106122894049299),(3,3173083187703512612868),(12,66527433515093),(14,66498889919009148279898245),(24,7231862348606625349765),(33,999917878961578119),(41,963880283702370438),(45,9335011860384760733783),(47,109959283810345),(48,92368640671769),(52,69827377356839),(62,64987179116064012466552977),(66,139100301754455),(76,16712056929),(93,117111478493331),(94,12617949331),(98,99517480599705),(102,117108257234996),(103,4021678471983831351342),(104,120960776315013),(106,117110136283270),(114,76472417272879544412151895),(115,1153060607593316405),(116,84023517582450822507331602),(118,59929558425677),(125,968374537145360519),(126,1324092927747874822),(148,8117549265121833009292),(154,35736879570961),(159,562997787881906229),(179,103366241099909),(189,18438258778623220931403782),(190,25692699257127271913373702),(203,19647332235249081842548777),(216,761178162524250166),(222,391858251249393671),(223,220455974060076),(233,129754453123240),(234,17114833079),(236,129755057127592),(238,747658567347789906),(239,747667363440812094),(242,1139534415548416053),(246,33551713172779043142451252),(250,515043812096705396166329892889),(252,572004985593061401),(254,117661167444137),(256,217707194990636),(257,108863866339462),(263,2089126),(271,391843407708094489),(275,106115355779217),(277,7674624745369370738828),(287,3837341644433029382212),(300,140202699579488),(308,1013420430231675033),(309,140203638923455),(322,14905252968024146075666),(323,138544975421525),(325,4685896380920719794198),(327,1153061707239088283),(329,14094393499),(330,572025878461554743),(342,4575067281746565644332),(343,106115557138606),(344,222855504012178968679329153063),(345,16980123720),(348,16980091054),(353,572010484828921881),(355,12282405037),(356,139100905971886),(358,140204712632503),(368,106115690905654),(370,9445872500154369122497),(371,138544975372373),(372,91267988725847),(373,140200686117036),(377,9445881514500113817783),(378,4612109407376003186714),(380,139650863194294),(381,35737685041184),(382,77077322904563873509220500),(392,572010484828979255),(397,1315084628981489668),(425,8302007728900203028615),(441,954878033323925636),(442,66498779337646440900370566),(445,9445795934561851834536),(452,1567320846489067599),(454,224306412503116),(455,123160269340877),(456,69825095983126),(457,423386197420032007),(461,4685909891720541560857),(468,995412079304810661),(469,8254881845),(490,436900846203306001),(492,563003284902903825),(495,4501410923036805791794),(501,123709689569481),(514,14757823148216879308818),(521,129754453082280),(545,68726725247061),(561,16711360598),(570,499942443484299308),(573,1433766),(574,1417380),(581,123709756727497),(582,104465887019177),(600,100616656593043),(607,16980353230),(614,137999850397758),(617,224851335888900),(619,563003285842878496),(627,119860794851527),(635,51682885427219),(647,1148541614803321039),(651,77379554490087314904653984),(653,16979255381),(665,77380661366790430490312873),(666,436884902144081945),(694,572004985794387993),(696,217709342736460),(698,1153060608801349833),(699,1695945),(715,139104932864215),(717,16711950552),(724,1417385),(733,139100368961689),(739,16711950489),(740,572010484829003831),(759,139652338819167),(761,1764713253186938012756388855562244),(762,108863933268100),(763,2089209),(764,972895731307806868),(768,16980287669),(769,16711868569),(770,139104932864213),(771,999917878962200726),(775,140754468700334),(779,869299194305052817),(780,213856219611140),(781,216055242866692),(782,1315080231606091780),(783,218254266122244),(784,68725651284021),(785,213858904293420),(786,222652312633348),(787,3318039),(788,563003285440045109),(789,137453047865527),(790,4021858626415561875526),(791,1153061707239055532),(793,38388006895679902000422967),(794,3320765255823988736044),(795,3350807),(796,3318043),(797,3350811),(800,3318049),(801,954873085387112580),(803,14905541204448148529184),(804,3252517),(806,9224371956932157210771),(807,3186983),(808,1153061709319610551),(809,3252519),(810,571987392802971689),(812,216057927548972),(813,14757656497436332810258),(814,12685058222),(815,213861052039244),(816,222105241501740),(817,224854020571180),(820,222852783928976735628062687248),(821,216060075294796),(822,220458121805900),(823,2361457992901419450412),(826,3350845),(827,116561655660693),(828,9408839381174900383916),(829,468412297619251205),(830,1319596477093814276),(832,3350847),(833,106115154411670),(834,563009333223759925),(835,3219781),(836,13154820265),(837,4575224926977527496773),(838,3318085),(839,16980345025),(840,1622055),(842,3252551),(843,3318087),(845,222657145061452),(846,14647120165776485146642),(847,572010485164728400),(848,3252323),(849,3342435),(850,3219555),(851,3542180230654153293840),(852,99517144424533),(853,3318097),(854,3309667),(855,27203967239142594794635270),(857,67623992074276),(858,15100813376),(859,27204041057646836071940102),(860,3318109),(862,47832447107091),(863,123708548259975),(864,8322211925),(865,3252585),(866,761192459464155270),(867,2213848004917117394950),(868,123708548259973),(871,140753462108365),(873,99517144924307),(878,571992889958408224),(879,3837341644433029365768),(882,140754603049136),(883,68010268698602297355346016),(884,1153061705091514537),(885,15973408937),(886,17114259625),(887,391843407506776071),(890,12483657775),(892,68725651431484),(897,572024227247915055),(900,1819489987679658030),(915,490925348289396781),(916,572025878663061566),(917,436896996973273113),(918,139100905013300),(919,572024227046481959),(920,13758963876),(923,1139527815793475671),(925,140753461944496),(926,882762704321036296),(927,16980287689),(958,104465887043734),(959,69827377741886),(960,68726725025845),(961,779213455983067284),(962,68725181653069),(964,110511187443849),(965,4026982453),(966,106115020243097),(967,9408812373322977894601),(968,2089158),(969,47832447057945),(970,140754468946140),(971,109960827248721),(972,51682885394454),(973,117107988676740),(974,34088551882774),(975,1153061709319676109),(976,6174728277),(977,3837251556495415623705),(978,1013428127551529110),(979,968391031363379333),(980,106115154485401),(981,1783494178157273166),(982,8302025742199402438809),(983,192970331111500),(984,106113677860960),(985,572010484829044787),(986,869299194305052825),(987,77077323035185857238147232),(988,40133852315655),(989,140754603163838),(991,8006751703236677795904),(992,13289054377),(993,972895731106521238),(994,572017632124526614),(995,563000534983155748),(997,1153061709118447835),(998,10805780544),(999,105011884277870),(1000,10268876852),(1001,3172948079714691497988),(1002,1013420430365892761),(1003,972894631259349140),(1005,3691421732),(1006,140754468700348),(1007,140203773083820),(1008,110621398517215331566993468),(1009,855784545655636019),(1010,119861063303365),(1011,968384434159108228),(1012,100617260548159),(1013,959370086871089305),(1014,990910129817165977),(1015,77380587521267341637361870),(1016,9445746386169320775833),(1018,14832804046),(1019,7969961826475842797703),(1020,15089679859869974413318),(1021,105015844151461),(1022,1153060607593390268),(1023,14905541203348301398060),(1024,972894631259349139),(1026,66498779297106896220397716),(1027,9297843613625530097688),(1028,9408915955563980447878),(1029,106114214822024),(1030,35737685041193),(1032,5839167556),(1033,8302007694811517321352),(1034,69825297096763),(1035,1139534415481462938),(1036,17114194086),(1037,46733808074805),(1038,1013428676904665284),(1040,1126021967399051411),(1041,869294245496037512),(1042,139098422173749),(1043,17249050688),(1044,118207768879236),(1045,972883634532065416),(1046,100615582834820),(1047,106114214838408),(1048,1153060605781213337),(1049,972894631594893460),(1050,117108257235078),(1051,1343597),(1052,69827377725500),(1053,130855642464337),(1054,571992890495336480),(1055,8117549295912521187534),(1056,571992890495352870),(1057,84122639843460),(1058,10268876934),(1059,4686035998007666155573),(1060,972865490711019653),(1061,14295834788),(1062,117112150016204),(1063,120410617634994),(1064,292766963879641105),(1065,5570527285),(1066,201766424133708),(1067,499949041896489006),(1069,4685909891719199383577),(1070,342312608973602825),(1071,1153061709319880926),(1072,819724955532304406),(1073,9445881489758954578080),(1074,9445746397716005118112),(1075,3320792278522472734724),(1076,864782941971464232),(1077,32989040255012),(1078,79171347292193),(1079,572010484829143110),(1080,1605741),(1081,34088551882790),(1082,68725986992210),(1083,3320765255824928448516),(1084,9408965508355497320620),(1086,69827377856604),(1087,571992890495377446),(1088,2040033),(1089,563000536661000252),(1091,140750441865376),(1092,13503588686184586002495),(1093,105007051874342),(1094,140753461969069),(1095,4612122903329531928601),(1096,77380034087409485585186990),(1097,140204578291884),(1098,100061396803607),(1099,4685909891719534927897),(1100,30240126844950),(1101,83015275585544),(1102,130300517498972),(1103,68723839262773),(1104,50583239565348),(1105,7315431461),(1106,9445602263833211363488),(1107,75868175800576053846638739),(1108,13221199957),(1109,138001393885276),(1110,391858252256043033),(1111,15101075639),(1113,120410953179314),(1114,1648387288914878542),(1115,99517748904069),(1116,10133700633),(1117,563017029805252677),(1118,391858252457369607),(1119,490941842641748012),(1120,10805780496),(1121,103366375415981),(1122,727940177163600655280634904581),(1123,106115691372716),(1124,2088999),(1125,16980344958),(1126,382838957232398341),(1127,137997098778716),(1128,954875284611965093),(1129,46733808017444),(1130,40134926139417),(1131,99517749108884),(1132,436889300391763993),(1133,2072825),(1134,1459208065542299685),(1135,1623493642813708484612),(1136,16980582593),(1137,105559626096665),(1138,69826371084375),(1139,28413077566735306117972040),(1140,14351814601070975533060),(1141,2039932),(1142,68725987008597),(1143,122606351818844),(1144,118209782145156),(1145,47834460635158),(1146,247720521641435143),(1147,2361467000100808409132),(1148,1153060607593291950),(1149,17114833086),(1150,12953559214),(1151,4686022485559046840364),(1152,1153045212618424494),(1153,139103053717710),(1154,109413689344135),(1155,117112149426308),(1156,99516876472454),(1157,140200686035104),(1158,14295531653),(1159,117108995408006),(1160,47833453846550),(1161,16711868629),(1162,108312969494662),(1164,1013430876733325513),(1165,137453249159315),(1166,69827377872990),(1167,9445746397715736682656),(1168,9445746394417134690464),(1169,9445746396066469306528),(1171,100617260679191),(1172,972865490711134341),(1174,139101174423712),(1175,4685909891720541642777),(1176,1148524020133937318),(1177,1013431976379195542),(1178,103366240837765),(1179,909383),(1180,896316943107244164),(1181,140754468946108),(1182,1122439),(1183,9445872482560035258516),(1184,968391031027835033),(1185,77380587521266241387331744),(1186,3837359656632179826705),(1187,1153027619761332384),(1188,959382182840967316),(1189,131403921899695),(1190,1837538475210555468),(1191,869291495843684413),(1192,17114341553),(1193,4648867771589668995111),(1194,9335065929974743187604),(1195,139101174472878),(1196,1153061708312854707),(1197,69827377872958),(1198,4462657519994195737160312458649670),(1199,311980235037594166445973274646),(1200,131400163344446),(1201,15053115172981817532478),(1202,3136320334185749331972),(1203,9445746396616225038496),(1204,1787959290313760772),(1205,977391632340353193),(1206,69825498669118),(1207,53332421550148),(1208,572010485097603104),(1209,4575080794195117850668),(1211,69822679752751),(1213,328785314934104086),(1214,12953329680),(1215,563003285440167968),(1216,4648867771589467684908),(1217,4648867771589669011500),(1218,68725651243067),(1219,69827176046639),(1220,69825296998447),(1221,167679415926828),(1222,122060220833993),(1223,103366375415956),(1224,140204713033950),(1225,1148539963723669685),(1226,247725470584791078),(1227,68725651152941),(1228,68725651284027),(1229,22542136057861),(1230,14430052518),(1231,140754602819760),(1232,1157525168114368566),(1234,69825297080375),(1235,69825297129531),(1236,141295700901952),(1237,140754602934462),(1238,15973671113),(1239,17114521801),(1240,990910129817288852),(1241,3837283095438648746009),(1242,572024229395554336),(1243,572025876515348512),(1244,3837359659931050491912),(1245,140204511576254),(1246,118211795820694),(1248,122604070346814),(1249,105011884277854),(1251,572024229395554366),(1252,69826370846779),(1254,4021858607171692167176),(1255,490941842641748029),(1256,2039934),(1257,10773191302162571132932),(1258,1819489987478298665),(1259,571992890025566240),(1260,17114259631),(1261,1499311),(1262,9445602263833748308143),(1263,8191327264458147291268),(1264,999917329072046230),(1265,314465183056012789434441646124),(1266,68725584339012),(1267,1139540462862303419),(1268,140202632290476),(1269,117110941868213),(1270,123709689569486),(1271,17114439873),(1272,16040804556),(1273,972895730972303496),(1274,14631444681),(1275,140754468438203),(1276,15101280465),(1277,1824027674583752780),(1278,1783495277937418316),(1279,4575080794195117850661),(1280,9408965499558397796542),(1281,563003286044188704),(1282,12953534641),(1283,999917328869679127),(1284,9297978721614351212598),(1285,106115020128404),(1286,981902929958609095),(1287,562985690770808864),(1288,999917878962102422),(1289,972891882211819653),(1290,7969952822025031950483),(1291,65289669010057028514799751),(1292,8191327264457543311495),(1293,999917878961684612),(1294,8117490733720645304465),(1295,4021732521227411881988),(1297,1148538315999994054),(1298,563017030878896181),(1299,119859250946199),(1300,490934144717930540),(1301,436900845800595473),(1302,122601385640006),(1304,140751448678576),(1305,8191327264458147291289),(1306,11006746693),(1307,8818507547516800925830),(1308,972865490711117959),(1309,4575080795294830805029),(1310,990912328840544404),(1311,1482925),(1312,68723436593188),(1313,12282380423),(1314,720660063086321797),(1315,892997),(1316,972895731307823254),(1317,13289054343),(1319,119860593500357),(1320,161084493905996),(1321,120960709206217),(1322,139101174472756),(1323,1013430876867567764),(1324,9445872506202488479932),(1325,6376087637),(1326,53329065615377),(1327,25692699257127271980384260),(1328,1139534415213011077),(1329,887312492832915590),(1330,53330676228118),(1331,990910679573143685),(1332,12483748012),(1333,17114456265),(1334,581671),(1335,140754603163870),(1336,1153061707440578750),(1337,107764220493956),(1338,139104060448961),(1339,13893181606),(1340,1153060609606779073),(1341,15101304956),(1342,972895730502500488),(1344,2140029502325107499012),(1345,972895731106570390),(1346,972894631594926228),(1347,436884902143926289),(1348,549493036112338997),(1349,9445746397716005126337),(1350,8302007727800557535380),(1351,999917878962176135),(1352,16711950551),(1353,2072740),(1354,4686035998007800373303),(1355,139102651064473),(1356,972891332455989384),(1357,1153051260939149481),(1358,968373436022988947),(1359,990910679572709523),(1360,13490364549),(1361,571992890830938160),(1362,9408852908469007302810),(1364,571992890495352854),(1365,571992890495377430),(1366,999919528296767623),(1367,118210990121107),(1368,7674768869354546274440),(1369,16980385973),(1370,30240126869509),(1371,1153061706232570032),(1372,15839437001),(1373,534855084371945943980223701127),(1374,68726725247027),(1375,999919528296767638),(1376,1153060606318223548),(1377,139103322210492),(1378,17114833116),(1379,1148524020133838998),(1382,8302025743848535490655),(1383,1153060605781311665),(1384,423386197419933718),(1385,38386715538020300621275180),(1386,83569393803297),(1387,1315081331319046148),(1388,1139540462862188716),(1389,563003285440069692),(1391,9445872513898734149806),(1392,563017029805056045),(1393,9445872506200340799664),(1395,563000534513369133),(1397,1071986467445186736),(1398,16040542380),(1399,118211795820692),(1400,9445746381771072995481),(1401,572025879535558743),(1403,999917328870719511),(1405,19647295310230786880356356),(1406,990909030104375444),(1407,423386197419933721),(1408,222854899623056136559195734025),(1409,140204713132220),(1410,9445746396616225054880),(1411,12839492372788973043793),(1413,747667363440812054),(1414,139103322087600),(1415,1139534415213011092),(1416,1013428677710069908),(1417,1837521980522930254),(1418,27203708975707367282163756),(1419,270245118056177705),(1420,122608030015634),(1421,423386199433338905),(1422,2990417),(1423,40134926082070),(1424,391853303446970393),(1425,33539064520742),(1426,47832447000584),(1427,54431866011724),(1428,824251651548455047),(1429,563017029335531597),(1430,3837251556495415623687),(1431,999917329071923353),(1432,1153045214564819104),(1433,572024230267854903),(1434,4027015221),(1435,53332622811168),(1436,240187571441019956135555612716),(1439,1144037465621504206),(1440,963887429252202568),(1441,7674777890300112208007),(1442,40134322102289),(1444,999917878961954963),(1446,77379554481079565961142425),(1447,67103352950413652806238343),(1448,29140413915141),(1449,3542193746401240399948),(1450,314474552341826793549437788213),(1451,572004986935435337),(1452,201218077605937),(1455,391847256133115929),(1456,9371909829592087273534),(1457,17114325167),(1458,1949831),(1459,3320765255824928464902),(1460,968374537145335961),(1461,3210048751038498021398),(1462,549493036447842323),(1463,218261246066738),(1466,4685968442362645880865),(1467,1842007985816510510),(1468,436884902143983641),(1470,68726725238869),(1471,69827377856572),(1472,972894630453649558),(1473,14160724053),(1474,17531453733450004876681220),(1475,810742502202318997),(1476,35738087759922),(1477,25993897608793307228454916),(1478,8389091381),(1479,3837283095438514528281),(1480,38387232118904810627211272),(1481,143617668984422448746939432964),(1482,68726724976693),(1483,3557064723),(1484,13221158997),(1485,436895898468458528),(1487,2140029502325107515398),(1488,105007723020320),(1490,1819524072808636460),(1491,563017029469773901),(1492,140751448441007),(1493,47831507476487),(1496,441403896880578610),(1497,572025878461669447),(1498,572025877991931983),(1503,15101305038),(1505,105011884302446),(1507,15053115173532311601228),(1511,68726725025851),(1518,563009883046584356),(1520,1148541615004565708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2603198,get4 s2603198 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2603198 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5a0bfc60b1535 0x134446540e581ca 0x39607285c9049f 0x39402d81b1049d) (w 0x396236838680b7 0xe020d8c6010e25 0x16c042424f865a 0xd7638f805b8c02)) (q (w 0x9f21d9c0c70859 0x8dc5c44403808a 0x10de0b48712846f 0x1cda16cc2d90611) (w 0x130c56182cb00b6 0x262c10c405b86ba 0x276c448852a8597 0x25442f385b10b66))) (q (q (w 0xd7617785ff0aae 0x14aa21cc0d70209 0x1854545443f8ab2 0x1226509800e88ff) (w 0x2e4a259c8530835 0x14ec512454982ea 0x173e1d0853c8aab 0xd62300c13b0a11)) (q (w 0x9e42ac8445120a 0x64a222c52d0a62 0x195e296852b009e 0x48640b81210b99) (w 0x484339c51b0e39 0x48625b85130b5a 0x10244aa811f0939 0x144c38d84b70b5a)))) (q (q (q (w 0xdba08fc121096e 0x2e2a083c107140e 0x94c01a805d046a 0x1c6a090c1030212) (w 0x12dc53c449d80b6 0x1c8225bc60d0b5a 0x1814390446788ce 0x1fba302c71b00b6)) (q (w 0x114453089df09da 0x183425b871d080e 0xe52302c6050e36 0x18121d3c3c3074e) (w 0x76c20946058ce6 0x261c0d344138a42 0x28645a484888d63 0x13b422c83e1068a))) (q (q (w 0x152c25b839487c3 0x94046448994ea 0x113c513812d0256 0x13b428a83e70786) (w 0x15342c585af0912 0x29d40a685cd0a96 0x181425b860d058a 0x13b428b40258996)) (q (w 0x2c144f6412d88b2 0x117428984e9169a 0x12de265860d02a2 0x47e1ca84e9023d) (w 0x1134225849509f1 0x15841a8852a892b 0x7760ee891c8a2f 0x83a2b0c213141d))))) (q (q (q (q (w 0x2c5a2d7c791009e 0x128c1c64605854e 0xd400a89648e67 0x40c084841f0836) (w 0x1ce60698a568e6f 0x103c12480f90169 0x1d2c28d8748816b 0x1ef615183088f0f)) (q (w 0x55c2c185550a4d 0x1556151825704a6 0x6240d98b290d89 0xa8c12846c58962) (w 0x8fe1cf823e8f93 0x2c0a272c7af09c9 0xffc20d47af8b56 0x1fbe30885948fb3))) (q (q (w 0x294a3f9c2db1391 0x10ca401c507093e 0x13bc499480f898a 0x13a425a8512902f) (w 0x207e29d887c8a27 0xc7239cc4c50e71 0x10c2429c3170ff6 0x164206ac49f01aa)) (q (w 0x11a440744318482 0x1ede0a887b6901f 0x16c42d985330a55 0x14ce2fe8a6f0aae) (w 0x214242cc3fb0831 0x12a43bd48518276 0xf5c255850a90f7 0x22461a8843e910b)))) (q (q (q (w 0x1f92458c5410a3d 0x286c225848f078e 0xf3422348cb880e 0x19c08349058a56) (w 0x245e2608966820f 0x248448b85130729 0x7440e5830e8a27 0x476249811c924b)) (q (w 0x1522249c40b1429 0x8d43e4492b853e 0x141c1da83dc9267 0x119428849558a16) (w 0x257e4af826e92cf 0x2afa4bac0c71621 0x8bc0d7497989d2 0x20761a5881c9317))) (q (q (w 0x203a4d1c4bd0859 0x13144b3480f818e 0x10b4011890692cf 0x13144078a39022a) (w 0x17f44cf4907828e 0x12a43c2850a937f 0x2716078844a8f0b 0x2a324e4c0a915dd)) (q (w 0x81c04743338666 0xbfe14482fe840f 0x272e2ee84ff0619 0x144a0a5c14b0a31) (w 0x23f418c451388a2 0x277e11d85488a33 0x27b616d82dd0cdd 0xa4c2c8849b0b6d)))))) (q (q (q (q (q (w 0x247449b843a8937 0x24de1f68a308b6f 0x8861108957159d 0x2ac22484970b21) (w 0x2c42c840ab8152 0x10b421784911196 0x2ae00584070156 0x81a058c7e5085d)) (q (w 0x15430f4207879e 0x115c22343cf80ba 0x16bc1ac442f880e 0xb5c4f644918f22) (w 0x232e2a1851e892f 0x2642110c60b0441 0x176a4abc55d09ea 0xeec1b448899112))) (q (q (w 0x175e26f83d30bae 0xda41b880390685 0x137c1e985048687 0x16fc0f6891c9323) (w 0x167c3bf883904fe 0x27b61ab844a83db 0x281e12480f904f1 0x283e20580bf15f9)) (q (w 0x93e0388349049d 0x28560a78231013d 0xe52409c0c71025 0x4e40f64a218982) (w 0xa9416f41ed8a0e 0x24740f988150c6a 0x1a6c33f859f0bb6 0x28be2ff89aa944f)))) (q (q (q (w 0x1e7a005c00b0251 0x81442f479f8be2 0x17c42d585e915be 0x16ae032813c840b) (w 0x26f242fc2d7150d 0xce2197c32f11e2 0x1f6a014c029075a 0x28021d6c1090026)) (q (w 0x292a478c359078e 0x10444274a01869e 0xa26144898e8823 0x2b414480b30ef9) (w 0x263c054877c815b 0x2b42c8828d0522 0xb1c0e240ad8482 0x9e2059c0ad031a))) (q (q (w 0xa2605982410152 0xa2446b894b0389 0x90405680b30a5a 0x2a8433b88b6815b) (w 0x24e42fa40b382de 0x2ce05682410166 0xb433b8a01001d 0x9040b688d70a46)) (q (w 0x22c41ca402d815a 0x164420487e50513 0xd64026827d0522 0x28fc0e282410a52) (w 0xa462ac80b313b6 0x644163c909121d 0x2b414885310a53 0x14a429642918166))))) (q (q (q (q (w 0x3a059c0b3015a 0x2cc1488a011542 0x2b416340b3815a 0x19c29b836c8523) (w 0xdb61ab8a4a858f 0x14a6007833513e1 0x22cc29489090a45 0x14ac0c6802d038a)) (q (w 0xa4405682410a62 0x29a2294c0b306da 0x148c19a83951166 0x904016800f02de) (w 0xd441b68291015a 0x3a016c0b30a52 0x6438e40ad940e 0x231c15788c28167))) (q (q (w 0x1c1428d87068523 0xcd6339871a855f 0x147a294c6d90b9d 0x153e2a785f58fca) (w 0x4a2427c0190e35 0x129417a412982aa 0x6240ee415587fa 0x121442b42f587f6)) (q (w 0x176c2ec81e9077a 0x167c51283a30612 0x1fea45bc2a31072 0xcb446548c3848e) (w 0x170c13f80ce9197 0x147c1d48a92819f 0xe8c42a43a98a7e 0x167c41c85c10fc2)))) (q (q (q (w 0xef42cf85c3090a 0x1c4a42ac95b0efe 0x128c59c47398e72 0x235e59b85070a12) (w 0x3f613780fd04e1 0xa9418481cb0b81 0x21f41ce862c9213 0x7cc48e423f847e)) (q (w 0x1fc2487c77f0c5b 0x103c4e247f18c2a 0x207622c881c9273 0xa42409c4691025) (w 0x182c560429185da 0x23e630588f885db 0x23a482c3511209 0x25e04f809703f6))) (q (q (w 0x23ca0fdc3f5137d 0x106c1cf810510ba 0x217644a881107f6 0x9c43ed819b043d) (w 0x22560708019046a 0x1c8a4a5ca6b17c1 0x106421d84e30f56 0x1f54134833b063e)) (q (w 0x2a223eac3fb0a36 0x1c3437f86fd0b3e 0x1bf61fd851b0faa 0x120c4c7c4e30cd5) (w 0x167c1ca82f5174e 0x1b143e0870d068e 0x1a94361851b0dfa 0x1aa40ca85390d9a))))))) (q (q (q (q (q (q (w 0x1b16398801906b6 0x1c3c299c94b0a65 0x252c5cc82689297 0x1d7a134c7310d8a) (w 0x1d0c3bd87511266 0x146c3f884b10faa 0xbd45d3898e8963 0x1c34387859f0dfa)) (q (w 0x1afc00746c58a36 0x3c50086fc8fab 0xbd23eac7d50e1e 0x1c3c36286fd09c2) (w 0x146c3ea84b10e1a 0x26fc0d5820e85eb 0x55c0b582f50357 0x1a9436183f504d2))) (q (q (w 0x640ca85390d9a 0x1d42134c6a906b6 0x263a17ac743112a 0x167c58d8ba709c2) (w 0x12c628d87410e6a 0x62442e80a1001d 0x1b160b582690316 0x22843d584e303b9)) (q (w 0x146c25887db0e9e 0x160c3e746fd87f6 0x35c06f817d04fa 0x12320bec3fb11e6) (w 0x5f4389448d918e 0x3c2a882470142 0x1bac50081c50676 0x1b3437e89db0f82)))) (q (q (q (w 0x640ca85390d86 0x91c24640a186b6 0x4fc4ed875f038a 0x2843a1877b05ea) (w 0x5940b581ab0d8a 0x1aa41fa851b02ae 0x262c3af40a184d2 0x6243a1877b027e)) (q (w 0xbd20bec51b0dda 0x9a4354817d0a66 0x2402050c0a10e62 0x4fc3a28615045e) (w 0x12c40c2851b0e9e 0x1b3413480a10d52 0xd6c00c81950a72 0x1aa405084b1043e))) (q (q (w 0x640ca85390d9a 0x237209fc26906b6 0x1d3c2cf8811174e 0x12c409f86fd043e) (w 0x1b3434386c30a36 0xd6c00c81950a72 0x4fe05082690d52 0xb3c06b87e30b11)) (q (w 0xfec2cf895b11e6 0xcec2a886c102fb 0x4fc3e081890dd6 0x14e436686a50142) (w 0x2861ad8019032a 0x167c0be8ba7164d 0xfec21d84e311ca 0xcec09fc51b0e46))))) (q (q (q (q (w 0x6ae29685510a62 0x2d6406b87e912b5 0x2d9c0d0823311e6 0x6c00a85390b12) (w 0x1b2c35086db0002 0x197c2b8866b10ee 0x167c5d383fb0032 0x16dc27084e31022)) (q (w 0xfec0d581730d82 0x21c45be41ab86b6 0x9a61fd8bb511ce 0x138443b801114e5) (w 0xd6c408831f04d2 0x2ed42cf8ba70142 0x127c23f401187f6 0x9a61fd84d50836))) (q (q (w 0x4628d80110e45 0x80a17ac32b1161 0x22b419d8b670066 0xd6c37d848307f6) (w 0xfec5da859f174e 0xc43b88108407 0xa1414087e08657 0x1b6c2c4832b0cb6)) (q (w 0x19b4335869b0d42 0x120c10187450ae2 0xd6c2cf8ba7176a 0x11c4373420387f6) (w 0x239c26a82690406 0x13ec241841b093e 0x167c5d383f506b6 0xe52101c3fb176a)))) (q (q (q (w 0x1b0410182698aee 0x6ac008824d05ea 0x129420d40118142 0x7dc32b40a187f6) (w 0x9a20d5c5790a5a 0x16c43e5420385ea 0x80c39282698bfa 0x7dc29640118022)) (q (w 0x27e444642039126 0xa162fe855704d2 0x4421a84f10921 0x17ac5b188928657) (w 0xcac2fe855714de 0x5a43214285850a 0x15440be432b8d12 0x5f63e086eb0676))) (q (q (w 0x13840be86b70e8d 0x16141fd81dd176a 0x62c01986c10472 0x10d40fe875082fb) (w 0xcec2a8813e83fb 0x1a6a09fc7c10dd6 0x2d5c0ee847189c2 0x167c5d385890d5a)) (q (w 0x5f409f87470e9e 0x62c1fd851b03fa 0x7745da8470827f 0x167c5d385890d5a) (w 0x8d40c586c107f6 0x1c940088285027e 0x10541958713050a 0x6209fc0090022)))))) (q (q (q (q (q (w 0x4fc388801100be 0x1b8c5e38888827f 0xf7c05186ae82fb 0x106c1af84a511e6) (w 0x645d383fb1022 0x10d4029871483bb 0x14dc388813f0022 0x1c641fd88bd0032)) (q (w 0x167c0ee40538022 0x14e02983fb176a 0x1c6402982850e49 0x25340be40118022) (w 0x146c008872280a7 0x2dfc0e7886a8023 0x12a42e1413f854e 0x22442458a4e82fb))) (q (q (w 0x12142e141dd903a 0xf3c08441fd8b42 0xf5c5cd428593fa 0xd7e4ca81a28657) (w 0x3a238c3310a45 0x9fc137447f81ea 0xd5421f42818502 0x29621aac8b1072a)) (q (w 0x2fc54f44858c12 0x5a41b981aa817f 0x147c290852b02de 0xdce52d84e48357) (w 0x12361f384ed0a21 0x2472258c3b91765 0x7121dbc3b7076a 0x2462299c2470b52)))) (q (q (q (w 0x284229cc409096a 0x25ac222457188c2 0x9ac37444458312 0x9ae11785ff0dca) (w 0x1c4a2c2c5570131 0x12c10445a1805a 0x267a025c18f0a5e 0xdd45c342098bfe)) (q (w 0x12d43d6437595fa 0xffc35745a98812 0x16de20f841b07fa 0x1a9a321c3bb06dd) (w 0x243a32dc4a5095a 0x4e44bf465f89ba 0x1a1e19e89b88cdb 0x212a352c91104dd))) (q (q (w 0x2162353ca730042 0x198c29446a98952 0x1ab61e985088a53 0x1b641c6853d16f9) (w 0x1b0e4928b7e8d6f 0x33e2cf80cf10f9 0x17b2115c0890455 0x1b162c583f9145a)) (q (w 0x9a42fe86cf0729 0x224c31546cb8aae 0x153c1ca462b838a 0x255c481454f8b62) (w 0xe742df4205840a 0x188a366c4ab0a0a 0x3743dc46cf85aa 0x1b662a88bc281bb))))) (q (q (q (q (w 0xa5a372c9650839 0x2e412e42978b6a 0xe9c1c145b5848a 0x5d41af43a78a3e) (w 0x1b9e278891e86bf 0x2192374c90b0e25 0x155c32b46ed89e2 0x12d427587b68caf)) (q (w 0x1bf61cf88ba89d7 0xc3a398c05b0e45 0xcbc1c147358272 0x1d0e07a89ec8e83) (w 0x239a11ec23d13bd 0xc723d5c4dd176a 0x1c8a3d6c2bf0442 0x181451447b78ce6))) (q (q (w 0x74e2b481d28f73 0x1c8a2b4c5b10729 0x55c3ed47cb91c2 0x13cc41087e68f9f) (w 0xa7c4c247d58b62 0xa040f589fe8fc3 0x287a0f5c27104de 0x6c50f42818742)) (q (w 0xe863ed8443083e 0x3a3f1c34906f9 0x1fc649487e9955e 0x107c0ad86fd143d) (w 0x160457385bf1142 0x204643a84a90b0e 0xdfa40ec23916d9 0x284a027c04f008a)))) (q (q (q (w 0x4438d48218696 0x1dd4008876e90b3 0x219642c871c90bb 0xe52438c9470e25) (w 0x264c389487792f2 0x49c08e8130912b 0x154c48e411d8582 0x73c12b42c189be)) (q (w 0x22f61538b7f1177 0x1df407c8167001d 0x14f23bec24101f6 0xf761ce83dd163a) (w 0x4cc18982310de1 0x29740e883dd0a16 0x170c14c829110fa 0xa4626f859f0e22))) (q (q (w 0x3e44118379089d 0x3c4638b49081e 0x3ec15e81670efa 0xa4426a82410bde) (w 0x1c4c0f685d30e32 0x12a44f5871a81f7 0x3ee391871301f6 0x20e20b3c78d0e25)) (q (w 0x1bea0f6c77f129e 0x1c7c07d87130f52 0x254418a40fb915e 0xaf439282ef0bfe) (w 0xbb207dc71301f6 0x1c6438980fb057e 0x90600f800e81f7 0x224a148c31f15b5)))))))) (q (q (q (q (q (q (q (w 0x1c2432342bf8a9e 0x14cc22243798dba 0xf764ed85950ad6 0xb438982330f91) (w 0x109c097444582ae 0x2be05480af0e36 0x2bc13b82cf111d 0xbc2228a43001e)) (q (w 0x147c29081d90826 0x18a404c83dd0aca 0x246a097c02d0e26 0xe542148423114e) (w 0x24541d280af0672 0x15fc0ec8413005e 0x74c2ac852106f6 0xbe04c802d07ba))) (q (q (w 0x11e2057c4110729 0xcdc19883951166 0x15040e280af001e 0x276c27d802f0a86) (w 0x18a407f80990ab2 0x9f2017c02d0e26 0x644525804d1742 0x1c4c09c82a3005e)) (q (w 0x2892017c12f005a 0x147c29d87250b3e 0xb438985f7005e 0x4be579871c805f) (w 0x148448a872506da 0x91c0e285430a3e 0x17dc2a8802f0492 0x1bea017c09913b6)))) (q (q (q (w 0x147a0c8c71b08de 0x2642ca85650522 0x64401687130546 0xb62cc8723005e) (w 0x1c72017c9d90c55 0x236c0164085810a 0xb63f787170e2a 0x6462ca86130e3d)) (q (w 0x74e2cc845b0e3d 0xb40ecc8810e3d 0x299c05f800e805b 0xa46152866284ef) (w 0x52a173c51b05cd 0x304130414b8996 0x1594290437b848a 0x1c4c0698a0a874b))) (q (q (w 0x104654a89d087bb 0x9ca209c69110fd 0x65a11ec26f047a 0x11fc50d4197846a) (w 0x1bec2e3871e84df 0x109e153892a8847 0x9be13780f11435 0x1c92214c7cb0e2d)) (q (w 0x16542a885fb15e6 0x1c5c21184630132 0x268a214c6fb0852 0x97438944458812) (w 0x108c208842884bb 0x1bec301871d005a 0xbd41ca441191d6 0x10a61f58a128847))))) (q (q (q (q (w 0xd562ac87e506a9 0x25ec06c82850bb9 0x1c5c388813905ae 0x1d5428d8756850b) (w 0x90c149829688b7 0xd5432e81c50812 0x28fc04c8a370ab6 0x1c4c016826508aa)) (q (w 0xa12149c1d90b32 0xb43f78395072e 0x90c45985511122 0x104407f829308f2) (w 0x7141ad84fb0b32 0x2642ad8713147e 0x1614392428583b2 0x262142c1d9050a))) (q (q (w 0x16540ec8169074a 0xbe20b4c2850e26 0x9942ca80990bbe 0x5a43f781d9005a) (w 0x1c942cf8b3282d3 0xb404c85f70aa2 0x2660ec88db0e46 0x1d5c142c2c313a1)) (q (w 0x1fbc04c875308be 0x7642cc8411005a 0x22a428f409982d2 0x160443a41698a76) (w 0x12a40ec81690b7e 0x216126808482d3 0x1e72057c24b015d 0x1c6a0eccad312d2)))) (q (q (q (w 0x74c47581691226 0xa1401641698e3a 0x1c5a0b4c1690822 0x5a40c881d3913e) (w 0x236c3918099005a 0xa9c39385c0805b 0x5a626280be8133 0x1c4a0c8c2d10d9d)) (q (w 0xcdc2fc4285857a 0x15ec2ce889c8527 0x8c455842978bca 0x1e2c38941498292) (w 0x1c4a15ec299057a 0x31c4a440d581aa 0x1dfc5698a2685f3 0xe961a28aba86ab))) (q (q (w 0x21f2208c48b0851 0x12a411f817d139e 0x8fe26f84d90b3e 0x1c4a214c6c31749) (w 0x136c35640d381a6 0x916122871288ab 0x79c17d8b1504a5 0x141a22fc30b061e)) (q (w 0x161c04c44638946 0x8e408c80a68133 0x28940e386b288df 0x11e61508925061e) (w 0x1c4a0b0c1610e25 0x97c389425b84b6 0xaee15d871284bf 0x1c4a130c2610e25)))))) (q (q (q (q (q (w 0x2e4389426384c6 0x30606087128173 0x1c4a064c0c90e25 0xad438942438486) (w 0xade15b8712856b 0x1c4a0b6c16d0e25 0x9340b8416f82de 0x11fe415871282e3)) (q (w 0x1c4a26dc8050e25 0x25043894533926a 0xb2616487128a9f 0x1c4a2acc93f0e25) (w 0x298c38945658da6 0x15fe54e87128ad7 0x1c4a2c2c24d14e5 0x1fb438945958f4e))) (q (q (w 0x171e55987128b33 0x1c4a17ec2fd0e25 0x1a2438945df8cf2 0x31606287128bef) (w 0x1c4a2ddc5bb0e25 0x2a8438940bd817a 0x17ee3f587128bf3 0x1c4a218c4310e25)) (q (w 0x16a438944938926 0x6ae0d587128b53 0x1c4a126c24d0d4d 0xdec38946038f5a) (w 0x16d62da871286f7 0x234a309ca3f0e25 0x1392323c0150026 0x167c2ec877f077a)))) (q (q (q (w 0xedc258836e8bb3 0x19e64b481048cbb 0xc2344c8cd04ad 0x2b8445f40318186) (w 0x19545c2469190fa 0x21cc16d823504e2 0x1642353c15b02b2 0x27ca356c5b30486)) (q (w 0xad413046b388b2 0x101c41f42b58486 0x11a448346c388a2 0xa4614e82908d9f) (w 0x1e3a369ca670f35 0x2922389c40708a6 0x27243d24727942e 0x294c26084b5072a))) (q (q (w 0xdfc02182408efb 0x13b4203832d1066 0x11641ca83eb141a 0x1df452984c1096a) (w 0x2b4414584408483 0xdfe0a786e88517 0x11062d884f30bc9 0xa9c0d181cb16fd)) (q (w 0x14fc24244b582b2 0x107c37e83a0890b 0xe82260c59f0952 0x4721d0c44301da) (w 0x5644e6411d8382 0x9e013808c8dd3 0x28943bec3a30a79 0x18d23c6c2a30b86))))) (q (q (q (q (w 0x27d41c3478f936a 0x7bc0f98872870f 0x6ec3be8b9483e7 0x2ec3c480e48efb) (w 0xcb41d340e5865a 0x2ec3c4840908da 0x93205dc2f901ca 0xe52072c32d00f2)) (q (w 0x3c17a80711532 0x34405f84090b0a 0x93a05fc32d0856 0xe542c2800f07c6) (w 0x1f8a068c32d0816 0x20ca126c39507c6 0x12f412680d10f36 0x34619680bf099e))) (q (q (w 0x12f406880e5070d 0x3a05fc32d017e 0x1f5c222824d0bf2 0xcb405f849301a6) (w 0x1bec09b86f0817f 0x1bea068c3f70176 0x2ec1fb80d100c2 0xac0b880d280c3)) (q (w 0x346285849f15fa 0xa6418e87db10d1 0x55c2cf8b7f144a 0xb0c3a740e59096) (w 0x1d2a126c7730e1a 0x4cc28484dd0fb6 0x15bc297824d01ca 0x14ec29f85730ace)))) (q (q (q (w 0x147c3e081570e4a 0xcb42fb884b0f22 0xddc1e884530176 0x1860308195017e) (w 0x1c7a072c32d0aa9 0x18605f846500c2 0x93605f84650e3d 0x93e00780711685)) (q (w 0xbe611785ff126d 0x149a1bbc5b10845 0x11ea1d3c54302da 0x63e0e2800f031e) (w 0x225c3e284b110ad 0x21f416e84ab0946 0xfde07084dd0e52 0x102629f853b0e46))) (q (q (w 0xfe457e825501a5 0xa2c3d5815704ce 0x12ac251877f1096 0x1024386887d093e) (w 0x14ec126835b09ba 0x34a133c0bb0a7e 0xec44268afd0fb6 0xd6c5a0885702ae)) (q (w 0xb74145c0bf08a6 0x2132204c91d0efe 0x2d0406884238aee 0x150c2a0824d06b6) (w 0x13f427f80bf08a6 0x127c25584a30812 0x114c133877310fa 0x150429d824d017e))))))) (q (q (q (q (q (q (w 0x34c26d40d18a7e 0x13fc1d681d884cf 0xa2a0ecc4df13fa 0x7641aa891d0582) (w 0x2dfc14c8267027e 0x21f424f84ab0946 0x114c05d87070ee6 0x150429d824d017e)) (q (w 0x1bea068c0d10a7e 0x34429d80bb07ee 0xb0c38641d9849a 0x2ec29f80d103b2) (w 0x346196851f049a 0x2af445684ff03e9 0x38457f82710b0e 0x123c2ef859083b3))) (q (q (w 0x1c041ca87c90b3a 0x8240ec8abd0b7e 0x5cc0fb81ff093e 0x195c107884d06ea) (w 0x14ec53585af0f22 0x232c39181570e4a 0xcb442582f50a3e 0x994068824d00c2)) (q (w 0x114c38e805b0176 0x1f6c21b40d1817e 0x346068884b02ae 0x14ec2bc8551025d) (w 0x1c94391822f10fa 0x93403080bf08a6 0x76625e8394825f 0x4bc2ff82f9156e)))) (q (q (q (w 0x5fa097c22f093e 0x4be030812f0a7e 0x5fe3a780e50e89 0x7d62ce85bf0e45) (w 0x93c0ec41f7893e 0x3440bf81f71236 0x2ae429d854102d6 0xcb403084d1025e)) (q (w 0xd1c1c0412f9096 0x18419681710042 0x232c3fa884b025e 0x5fe02d871c825f) (w 0x108424f81f50861 0x14ec39f812f017e 0x34438a832d0a3e 0x3460688714825f))) (q (q (w 0x109406888cb005d 0x1ecc12a402f817e 0x212c015879a83b3 0x394417875683eb) (w 0xe0419d81d90ee6 0x5c40fa818700e2 0xac392853f0a86 0xcb4425851f02ae)) (q (w 0xbc068824d00c2 0x108a015c0bf08a6 0x4bc0158afd05ea 0x1ac04681288057) (w 0x213400783490702 0x28f417a85f90816 0x18423280bb15fa 0x3ec19683a7025e))))) (q (q (q (q (w 0x2fc068802b06b6 0x11ac390802b01a6 0x304007402b817e 0xc2a017caef0b2a) (w 0x101c4ba40618852 0x2362fe8a7080d7 0x1a0421e80e105bd 0x14e42b80530802)) (q (w 0x1e3a05fc3db0c01 0x12ac25181cb136e 0x289409c8703061e 0x3062cf82a31072) (w 0x25b2068c4d908c5 0x22fc31189fb0c5a 0x14f44c886d10dae 0x1b3413f81d10b7a))) (q (q (w 0x1dfc0be84a910fa 0x224436540e58b3e 0x4a60e3886a81f7 0x2282097c3b50d6d) (w 0x55c469417197ba 0x72e28f8521063e 0x16da0ecc03d1131 0x3e422741f58066)) (q (w 0xc8452840f9881e 0x107c00d815d07fa 0x1e720fbc8a10836 0x1cda104c8730076) (w 0x2cb2126c41f0732 0x131c3fe424f8a6e 0x1c74339849c84cf 0x162c286844684e3)))) (q (q (q (w 0x47a145c5cb0ba2 0x4b208fc60d08b2 0x18342a5811f029a 0xa643c58a548583) (w 0xd14096828b0587 0x4b616084590c1a 0x47c26382c30ba1 0xcd430682c1025a)) (q (w 0x2c1208fc60d05ca 0x4b630684c3029a 0x4b4228817f08ce 0x1bec25b8270825b) (w 0xabc2cb870a82ff 0xcd20bfc17f025a 0x5fe096817f096e 0x1c6a145c02d0e41))) (q (q (w 0x162c57b412d825a 0xa6403185cd020a 0xf9c1e182530de2 0x16e453d84ed0a2a) (w 0x19cc306817f046a 0x2d143784063825a 0x5fc031813302a6 0x18e244811f0e32)) (q (w 0x18c52a84cb1585 0xb74397887280c7 0x4b631986c0823f 0x54e4cd862506f1) (w 0x110a0bfc6eb0e21 0xb5c45b42af8952 0xb0e06c88e88583 0x2264082803701f9)))))) (q (q (q (q (q (w 0x2b5c322864f0586 0xb7409f87fe81fb 0xb96504874885bf 0xbe63b7851b0ee9) (w 0xd1629688090a61 0xd1e3b786290ebd 0x3f21a4c33114f9 0x10dc38840fd846a)) (q (w 0xdd64b0857a86ab 0x184148898713ad 0xf64068869b071a 0x15aa030c59f0276) (w 0x346066854f050a 0x115c1c0c0f51701 0x6dc388439981a2 0x4541428532836f))) (q (q (w 0x32438f815108ba 0x159438840c98e3a 0xf9e3058558874f 0x3241fbc5b5001d) (w 0x224424a40c9850a 0x55c12d43fd86ae 0x1f4449e810a8813 0x1c7406487b101ea)) (q (w 0x102e03787e88193 0x108605c824504bd 0x150401180d10671 0x34649e85210a46) (w 0x1dc0378421001d 0x8420540d181a2 0x126c2bf433981a2 0x3c1bf8245081e)))) (q (q (q (w 0x8419c893d0102 0x3462dc871d01a2 0x34438e846108fd 0xdfe1cc871a8673) (w 0xa644418a350b89 0x3c254816f04c6 0xdfc08580f101ea 0x53c3cb850a8733)) (q (w 0xdfc25483990266 0x1c7406883390fa2 0x5141f340c98192 0x32606487230fa2) (w 0x322068c60b0c05 0x53e06484371016 0x1b400780b90ac9 0x2e6064814f00ea))) (q (q (w 0xc7418b82430ff5 0x53e35486c08193 0x1c6218bc58d04b9 0x89c01343398176) (w 0x2c6418981270f06 0x9e42985e1071e 0x17b417581db0239 0x2e421a8145004e)) (q (w 0x90c13182fd062e 0x1f7a013c25d048a 0x5b4013825d0486 0x10d45b0402784c6) (w 0x281418982cf0e3e 0x11dc2fd87250486 0x1c8c0138435023b 0xfda0edc0b901a2))))) (q (q (q (q (w 0x98c01081db1472 0x97430880c883b7 0x76c08e81148193 0x10d406887230192) (w 0x51401382630172 0x1c8c305893a8193 0x4760998a0281a3 0x59e502824302cd)) (q (w 0x4740b389c30625 0x2ec38d411d8b3e 0x32438f85ef023a 0x1c9405c8435004e) (w 0x9e18b80d1004e 0x1854429824304b9 0xa14131802702a2 0x138c1db895c804f))) (q (q (w 0x9e3e880268173 0x2d32036c06d0e21 0x1b3a064c4c907e2 0x6cc38840d1818e) (w 0x25441e1857c823b 0x17fc3c885570922 0x224439d839482cf 0x6ce2ff85570882)) (q (w 0x9ac32b41db92a2 0xdda113c2f105de 0x179c0ed816714d6 0x89e2ff8557044e) (w 0x14b419d817316d5 0x198a122c0e10a56 0xc2c18782d30426 0x782109c6dd16ee)))) (q (q (q (w 0xef423a41e18452 0x176212ecb330453 0x1c7a135c4a5095a 0x21b438f42eb95aa) (w 0xbf618f89e485e3 0x1c6205cc33d0171 0x182413343178056 0x1d2c02d878684cf)) (q (w 0xdde10485b6867b 0x1bea0fec1fd08c5 0x50c522437f804e 0xe662fe86ec871f) (w 0x5221d2c4610749 0x1cc018414987e6 0x1ce5d386c08063 0xe1a025c55b0095))) (q (q (w 0x28436043878662 0xf9e254865a8143 0x17ca1fbc59f0e05 0x88c388442382b6) (w 0x89611287108447 0x1c420b1c1630e21 0x86c388416182c2 0x8b611687108437)) (q (w 0x1c42117c22f0e21 0x1ec388421d843a 0x1fe03f871080f7 0x1c4203ac0750e21) (w 0x604388407180e2 0x60e0c187108303 0x1c420c2c1850e21 0x624388418b8316))))))))) (q (q (q (q (q (q (q (q (w 0x5960b287108313 0x1c420b5c16b0e21 0x61c388407980f2 0x6be0d78710830f) (w 0x1c420d6c1ad0e21 0x6540c941b5836a 0x2060ca80808327 0x2dfa041c1950105)) (q (w 0xdf20cac2a70dd2 0x2af2212c45907d6 0xd5429144298a76 0x10c611781b48857) (w 0xe0a21bc1890a61 0x1d52221c46100fe 0x9d2228c7530176 0xeac2e0427592b2))) (q (q (w 0x55c292853b0757 0x7fc0c9446784ae 0x11ae45e88f683ff 0x14a165c9870595) (w 0x225c36689a50776 0x2a54394865f15e6 0x2b2029c59f09ba 0x1d405640218042)) (q (w 0x11b62c38a5e815b 0xe7e20e839f0649 0x189223bc2c303d5 0x8740e2447f8fb2) (w 0x12a43424225844a 0x124e2f886508913 0x25a24dc1891261 0x10404d40978106)))) (q (q (q (w 0x7c0414041813e 0x454011882c803f 0x54440780c71702 0xb3c0ef402388d2) (w 0x62458580d704f6 0x27e5c686588107 0x41208ac1630359 0x10ca01cc039007a)) (q (w 0xe54007848f0152 0xfb41f1807100f2 0x299a03cc37d0706 0x12f43ea40a98fea) (w 0x58e38980a91446 0x77e1a7818b0a5d 0x2b1a1bec3370a9d 0x24321c1c0f3030e))) (q (q (w 0xd2c3a0416b82d6 0xfb659f842c87c7 0x2da40da82470449 0x10ce0f78b9e848f) (w 0x2112056c1890159 0x1276087811300da 0x9ec13c88c30369 0x129616b885484f7)) (q (w 0x4520dac1890369 0x18ac007822300ea 0xe0c0c4858f0492 0x6c3ed41158936) (w 0x1e2c14f84228447 0x62440c43838fb6 0x224c43c4115822a 0x83c0b9873c8847))))) (q (q (q (q (w 0x47613d811c8937 0x76e3bc81db0eb1 0x2b1213dc22f1061 0x237a25bc957097e) (w 0x155c0ef44bd8646 0x7140b081b683bf 0x9d2022c183008a 0x6b20b0c55f0302)) (q (w 0xbb41d441818f9e 0x88429f8ae30fba 0x9d601587668307 0x172a23dc18508f5) (w 0x2c3446844c394aa 0xa34112851f1526 0xa3629f87dd0f2a 0x1d5403180250e91))) (q (q (w 0xa6418f881a804b 0x6aa073c7dd01ce 0x149a263c53f0b42 0x13263f2854106aa) (w 0x26fc26dc88d0405 0x54418e44e38aae 0x2342b485e88a1b 0x14660a685188a2b)) (q (w 0xe52022c045035d 0x11a40a8891709d6 0x248c064839489d7 0x11f2064c1511242) (w 0x594290447d82ca 0x1d400745238a9a 0x924036c06d00eb 0x149631487228493)))) (q (q (q (w 0x1912293c3550359 0x2ec223bcad708ee 0x1d40db4487890e 0x31415a821d008a) (w 0x1161aa84210fa2 0x228415788a3083d 0x316008871c80eb 0x2a942af828f05ed)) (q (w 0x17f420684b90882 0x12dc391421d89de 0x5860b088fc851f 0x1f6c3c5823508ed) (w 0x11de0a2884885ef 0xe8225cc939001d 0x18ba1d0c23515ce 0xe542e884f30a8e))) (q (q (w 0xb342f88957097e 0x19f44e942cd8926 0x1f6420e84a70927 0xd4003823907fe) (w 0x6c249452b8c8e 0x124e20d841d094e 0xb0c322823513a5 0xb0e09c83ad0206)) (q (w 0x151e5c68a290f01 0x27c333821907b2 0x11e439a830b03ce 0x1c8a10cc2a30272) (w 0xa6415183d98f5e 0x12a437c88748a97 0x1d3c17280748a9b 0x8b6116861680eb)))))) (q (q (q (q (q (w 0x4722aac6290f6d 0xdb40c480f7015a 0x24f4026811c815b 0x1360c48531068a) (w 0x1fa21a2c89f0e45 0x62c1a584430662 0x155438f418b933a 0x110e1d48ac48663)) (q (w 0x110c39186290e3d 0x5fa298c9af0e2e 0x14c419845558aae 0x2b9c26986b68663) (w 0x23cc191832101c6 0xec411a81bd0832 0x83c248833b10d2 0x1d5c1fd87530f22))) (q (q (w 0xcc4434820e837b 0x12a40de835b0742 0xcc43ac845b0eba 0x3ec06241bd8a62) (w 0xb9c38e41bd837a 0x110428b83948663 0x6f2220c5570bfe 0x168438a41bd844e)) (q (w 0x19dc15a81c4844f 0xad6309835508f6 0x3a28bc3350e45 0x11ec53581c5015e) (w 0x184c1aa82f508e2 0x9143a641df83be 0x8bc0d944718b42 0x6f40ef82b48367)))) (q (q (q (w 0x1430f41bd8e36 0x2e0c22740058ca6 0x14c60a18a1c83bf 0x5f22acc1990fb5) (w 0x8022afc29f0b46 0x15963ec861f0fc2 0x7122b3c1d30e29 0x9c38b456b8d5a)) (q (w 0x15ce12188b28adf 0x1c8a192c3250839 0xb3438a457791f6 0x1c72166c71d0e46) (w 0x15ee360828f851e 0x4cc178807d0e31 0x1c7c314857a80fb 0x16164d787468aff))) (q (q (w 0x16742df853b0355 0x15fc11345959376 0x1eec45583188aff 0x26bc3a9459792a2) (w 0x23bc43845a386ba 0x1c5a2dac5ff112a 0x15fc38a85bd86ba 0x1c542da87168aff)) (q (w 0x172e16785768b6b 0x122456d86050a51 0x1712244c2a3046a 0x14a62548adb0b9e) (w 0x1e14283812f0a15 0x198c36885290606 0x12a416a82d10322 0x64646481a2825f))))) (q (q (q (q (w 0x172c09782a50a99 0x19c1d0412f8afe 0x1f6455a80350fa6 0x69c29b83a085a3) (w 0x18142a4889905a2 0x2ad411a855f0fb2 0x19c415442d18952 0x254c0d1815f0c92)) (q (w 0x107a0afc54d04fe 0xb440af42a98cf6 0x19fa0afc4a90552 0x68c0bc82e308fe) (w 0x12a415485c5039e 0xaba0dcc1b90376 0x57c0dc81cf83a2 0xabc140841e82bf))) (q (q (w 0x57e0af85370952 0x107c00d80150341 0x9fc0af866f02ea 0x5616884a90a9a) (w 0x10d400a81cf0a99 0x4bc2bf81bd0ba6 0x5638f83310af6 0x155c3dd84db03f5)) (q (w 0x26aa097c3f50bfa 0x17f4008871d09de 0x1d8200ac2cf002a 0x6f429b80fb025e) (w 0x686151822682bf 0x6400a8309059a 0x73e51781b98e2e 0x4cc2ff88870e29)))) (q (q (q (w 0x1c7c26a84a90a0e 0x6e62bd81cf0372 0x26ec2c684090321 0xc242bb82a30532) (w 0xaba0c8c015037a 0x1f40aa83d3117e 0x8f409380d7022e 0xaa428287d10116)) (q (w 0xa8c14c81330952 0xc3417582f10612 0x13cc1ca871f072e 0x15dc0c884d509ea) (w 0x1f60dc81bd002a 0x21cc2af87d90a91 0x155c2ca41178952 0x76c25482a9022e))) (q (q (w 0x15dc0de82650ba6 0x49e00a81b900fa 0x4cc38b85ff0b2d 0x1c7c26a84a90a0e) (w 0x1f603e8577024e 0x5418482990f5d 0xbbc3ae41278e46 0x1f409384b70e9e)) (q (w 0x6460d0830882ab 0x6442e982e10e2d 0x55603e801502aa 0x64610785af03fd) (w 0x1f40de81a184ca 0x1f600c871d02aa 0xc2414c82a507b1 0x1f1a0aac07d002a))))))) (q (q (q (q (q (q (w 0x5642bd84a9054e 0x12a42da41b9837a 0x55438f857b0372 0x64147415580fa) (w 0x73e11a86048373 0x7462e181d10b7d 0x7442c188c904d9 0x1f400a81b90952)) (q (w 0x145203ec71f02aa 0x96a0aac4ef0bfa 0x16342d982970ff6 0x15741cc85e5093e) (w 0x55410e839507ca 0x4cc2d082991662 0xc042fe830d0612 0x1f409387bd09de))) (q (q (w 0x26aa059c0b3002a 0x6438e84ef0bfa 0x1c5a0aac07d024f 0x5542e982e10166) (w 0x6f40d081268167 0x1d9203ec07d0166 0x6f429b89af0886 0x542a583088167)) (q (w 0x168c2c24127844e 0x15a20aac1bd0a6e 0x27bc3c887bb078e 0x6863a285ff145e) (w 0x6841ae88ed0eb1 0x16f40c841a18d82 0x1c740de81a10373 0x1f4093815582aa)))) (q (q (q (w 0x2af45958a28824f 0x9b40f185830b0e 0x83c2d781730326 0x2c8c25482a504ca) (w 0x83c3d781730e46 0x1c7c00a83090532 0x21ca0d0c127037a 0x76e09380151192)) (q (w 0x6ac3a985410881 0x6f429b8557135e 0x147c214826c83f7 0x12a418f820f02e6) (w 0x7ec38e86c1029e 0x99438f81a103b6 0x5603e8015024e 0x6443b083eb05e5))) (q (q (w 0x14dc2ab80fb04d2 0x440af85fd037a 0x1ada00ac01500fa 0x1e14285895507a6) (w 0x1aac3688529060e 0x266433086230cc6 0x364532407d8952 0x12244c040d98c4a)) (q (w 0x2ad42af811703ce 0x1f208bc4a9132e 0x12a44cb8215041a 0x49e0ea872280fb) (w 0xa220a7c1910aed 0x20ec1ca415f8b62 0x68626a84f30a0a 0x57c1ca854315d5))))) (q (q (q (q (w 0x27644dd85b11126 0x12a444881a10e2a 0x6e400a820b0aae 0x542bd807d0e3a) (w 0x26ea0afc019037a 0x6ac0d0853b119e 0x155c10588910322 0x45c38e82650952)) (q (w 0x542bd815f0ba6 0x45e38f8019037a 0x1d2a0afc6790401 0x53a059c0b3024e) (w 0x45c36080b304ca 0x18a411340b3837a 0x49e08b81550166 0x53e43981e71305))) (q (q (w 0x15340a781fb0661 0x49c132899700fa 0x6742e980b30952 0x1c7c0de8015022e) (w 0x5406280fb002b 0x6442f540158e36 0x278203ec5570bfe 0x2ce19d83631136)) (q (w 0x3160368477001d 0x5422b816b04dd 0x49e44f8752822f 0x59429081d7035d) (w 0x3c2c8824b038a 0x14b41ab85630bc6 0x21cc06b8173089e 0x540b584070f3a)))) (q (q (q (w 0x2004506414f859e 0x114c05481630fce 0x227c38040a98e26 0x58e4b4889882ab) (w 0x1c8a0b2c02b0029 0x1bfa0cec015040a 0x6cc08b821902aa 0xafc4dd4117833a)) (q (w 0x83c448814f030a 0x540d981170e8a 0x6142b541178e3e 0x101c08b820f0c26) (w 0x3ee07d8555002a 0x9bc065c0cb0525 0x1bec08bc01508ae 0x3c4065800e829f))) (q (q (w 0x227c03e87008197 0x67407d81170dfe 0xf4c43382c6822f 0x41c059888503fa) (w 0x105415181391336 0x3ec29b8015080e 0x49c3a340b38e2e 0x1f407d41078166)) (q (w 0xac0ce8117020e 0x2cc37d407d802a 0x5403e8b2f033a 0xbbc51740b38e32) (w 0x54015807d0166 0x236407d407d8e3e 0x114c547802e8167 0x2ce0598716805f)))))) (q (q (q (q (q (w 0x1fd2083c8d501f5 0x54217859906a2 0x1bc208bc6fb00fa 0x78408381370112) (w 0x27a415d816d0a86 0x1c6403e81170166 0x2cc203802e8167 0xbe38f807d002a)) (q (w 0x35c07d8b1f029d 0x1c640178015102e 0xbe00a802f0482 0x13cc1ca879f0e45) (w 0x1f600a802f09ea 0x1f2059c7e51361 0x20d454240fb8ace 0x5420384570702))) (q (q (w 0xbc27a84f3072a 0x23a083c0fb0df6 0x23e020809b10c6 0x23a04dc259005d) (w 0x17fc117897d0116 0x41c51586f107e6 0xe5426a80fb0136 0x23e01784f509e6)) (q (w 0x101c37d84570765 0x13d42798395099e 0x19a204dc015005e 0x142423181e707a6) (w 0xbac29a830f08f2 0xe5c27787170546 0x1f427a84f3072a 0xbc26a8a2b01fe)))) (q (q (q (w 0xbc277871f0136 0x17fc0b0831480fb 0x23c03e82ef045e 0x115c0668a8480fb) (w 0x13241ca408f880e 0x5401784f509e6 0x7c005407d80fa 0x22c2678041012e)) (q (w 0x1bc41f982310292 0x3fc1ca813311c6 0x5404d8a2b11aa 0xbc27984f509aa) (w 0x1dda005c07d06b6 0x1c7a00fc2a3152e 0x2e01784ef0016 0x135440140418e32))) (q (q (w 0x10600a802f0082 0x1f5c36983ef0e4d 0x114c19484cf0152 0xe5409b87190de2) (w 0x26c02084f509e6 0x1c7c005802f002a 0x1c94005c02f09de 0xdbc19d80f8805f)) (q (w 0x2e5a020c05100da 0x27f432483cf0636 0xd94372407d8c8e 0x482045c50907a6) (w 0x26a413d407d80fa 0xb2a04bc77b0ebe 0xc3410889d30b06 0x2e9414d87090646))))) (q (q (q (q (w 0x25c417d845f0686 0x182c13d409b8656 0x1c5c07dc7230153 0x192434a809b020f) (w 0xcac21a89fd13f6 0x26e28584a909be 0x45e17d815d1141 0xdda090c0f70215)) (q (w 0x192408b412785ae 0xcac4fe85b70002 0x604d84fd09be 0x106c2c0869101f5) (w 0x25c4000871709be 0x1bec04d84fd0656 0x26241864001805e 0x26e34d89e3174a))) (q (q (w 0x71c12885831111 0x1b8404d82a1061e 0x25c428483d30d36 0x27fc3c5409b8656) (w 0x6044d040fb8fb6 0x8b418e8049118e 0x42c05b8125001e 0x27404380891052)) (q (w 0x2a437b807b142a 0x1c5c024c22f028a 0x1c32043c50907a2 0x21c044c7010d1e) (w 0xf4c24f83e70136 0x4284850707b6 0x1841654001805e 0x438d4061936e)))) (q (q (q (w 0xcac21a807c8003 0x154017808b0212 0x1c6c195810900ba 0x1a42000c7190002) (w 0x15626c84df0b3e 0x48202ec1f51089 0x1f603d838f1086 0x17740f9817b0f15)) (q (w 0x1f6c43f82d70076 0x21e4d382351552 0x3dc03e8187048d 0x21c378871500f6) (w 0x1ee09d813309fe 0x1c5407b81f500f9 0x4ec09981270de2 0x13ec175807b1322))) (q (q (w 0x177203dc001005e 0x1f607d82dd03e6 0x21e03d84a9020d 0x140438a80410241) (w 0x122020c13309aa 0xf6c38b822f03da 0x174020850507a2 0x10601789910266)) (q (w 0xb7c19086970685 0xddc083899100aa 0x1764c884350a02 0x1c5c32082df0091) (w 0xf441ed8377027a 0xbc4c8805d0a0a 0x1ec00080870082 0x186a020c7190df6)))))))) (q (q (q (q (q (q (q (w 0x3a4318841f0446 0x1263ec82350412 0x7da02ec8151669 0x2684073407b839a) (w 0x24b439140878e9e 0x4e424f84a9010e 0x21e00081330082 0x2644450807b0965)) (q (w 0x2c39288e3010e 0xbda03dc0410002 0x7ac08083710646 0x8d409c85030952) (w 0x107a043c7db0f16 0x21c045c7d9097a 0x1e2c3ed80dd039a 0x6020800100f6))) (q (q (w 0x13fc25489a500f9 0x1c6c00087188083 0x1bec05687148003 0x8601081ae80f7) (w 0x14fc291847b15b1 0x21e3a7807d8752 0x27629f852315b1 0x2e5c20e83670925)) (q (w 0x191c00383ff0146 0x4e40818109006a 0x603d84350002 0x1d604385b900e9) (w 0x8bc218836d0041 0x2c3af80218312 0x1440c4811c810f 0x28e081810901ae)))) (q (q (q (w 0x12a4570899103ed 0x24b439187190b3e 0x21c05181330e2e 0x603d800100ea) (w 0x2c314807d0ef5 0xc3427f8b7480eb 0xa6c5cf897703de 0x1243ed878b039a)) (q (w 0x1d416b887f0412 0x41618001086a 0xc4c167804880eb 0x8bc254847b11fa) (w 0x1d7c3878145012e 0x27203dc00b086a 0x1d438b407d897e 0x1c343058182810f))) (q (q (w 0x1ed437d4097820e 0x20e40248299059e 0x21c11780970952 0x1d4000843500f6) (w 0x2a4c43d808a80f7 0x7340ab876701ba 0x21e3c5823504aa 0x16044d2811f12e5)) (q (w 0x107c20e84ff0952 0x9540e68223075a 0x21c07e878b046a 0x4005807500f6) (w 0x2c7c37d40018e36 0x7c431a407581ae 0xa841b78a5b0772 0x2fc19580950536))))) (q (q (q (q (w 0x2144543806507b6 0x2c4a03dc13b042a 0x21e26f84ff0426 0xf5c28082130719) (w 0x2c041b7409589b2 0x2114098409786d2 0x276c1b680290572 0x1bc2014c5450a3e)) (q (w 0x147a03dc00100f6 0x2a4c29f802911a2 0x29a04ec49f0053 0x160c12786af01d6) (w 0x22d41a1863503de 0x4644068b751112 0x18dc37089d50d26 0x2c4c34d866b0c76))) (q (q (w 0x140c4d384a70942 0x11ba051c0870136 0x189c31c861f01d6 0x804191841700ae) (w 0x154c1b4836f0cc2 0x28c4068b750776 0x21c04d89a70a06 0x55c01840a38942)) (q (w 0xcc01f800f034a 0x106418f86af06c2 0xcec22780f907f2 0x135426c8095012e) (w 0xea4014403181ee 0x6a40ac89e28053 0x16dc127805702ee 0xfe4d3869b13aa)))) (q (q (q (w 0xc141b281590351 0x16944b6896f11fe 0x26c28283d7007e 0x28c3ec89910062) (w 0xbc21a800100f6 0x1bda018c71501fe 0xaaa01fc6f3125a 0x51401f405782b2)) (q (w 0x274391403f8de6 0x95203dc4a90f9a 0x1c5202bc25300ae 0x77a03dc03100f6) (w 0x13544c880970676 0xa4391409589b2 0x1f3404a83d700aa 0xc438a80f7005e))) (q (q (w 0x156000807b0fb2 0x150c11582070af1 0x1d74118868306da 0xf6c099803f0052) (w 0x394282850707a2 0x3dc018807b00aa 0x28a014c715005e 0x2e444b1403191b2)) (q (w 0x15c129867513fe 0xc8c0038239172e 0x26cc5c7805d0072 0x2c7c46a850309fe) (w 0x129c018808900ce 0x1bea003c49f0952 0x2e0c224403191b2 0x27fa01cc4d500ea)))))) (q (q (q (q (q (w 0x16dc01d85810d62 0x228402e841b0966 0x39437d8067163e 0x1c4c880310072) (w 0x164c01780290902 0x1c6421a800109f6 0x215c2818642800f 0x1f6c2ee81990136)) (q (w 0x195416b887f010e 0x12840038001005e 0x25941ef4029894e 0x169c16d89b50412) (w 0x2ad411a80fb0082 0x195425384a10952 0xa40038001005e 0xbc4c881268053))) (q (q (w 0x16dc0bc8b228063 0x76201cc78b01f6 0x39411f8565084e 0xe201dc839027e) (w 0xec01786551322 0xbc32a87d9156a 0x1c00080290062 0x65c1048afa800f)) (q (w 0x1c62014c65505ae 0x28ec12a4007800e 0xc9c2eb403184a6 0x1b5c0ad88bf0d1a) (w 0x6ec5ca877d1482 0xe625184ab0b3e 0x72a01dc1e908e9 0x48c289403f8a7e)))) (q (q (q (w 0x10658784850c12 0xa3202ac80d0f19 0x55c54940578c12 0x1d64254875c80bb) (w 0x1ee403870480eb 0x2772043c87b0edd 0x13b436140898436 0x1854064409589d2)) (q (w 0xa9c100409788ba 0x1e9443b409b853e 0x10402b409d88b2 0xd2c20840418996) (w 0x1afc410800e80af 0x29e22e83528147 0x252035c45d00d5 0x2a0a04ac4ed1442))) (q (q (w 0x1c7a054c00f01ea 0x214437840c98482 0x2ea428c40e78546 0x22430740e98c2a) (w 0x472044c2c509a2 0x3ae0c482790492 0x1bea036c0ef00d9 0xb9c3bc40ef81a2)) (q (w 0xb4c51440f98ede 0x3f61fb86c681f7 0x236046855d05e5 0x2dfa02ac59f00a9) (w 0x2e7c0b14101906e 0x8245cf41078402 0x21fc41e89770217 0x1c6a08bc13905ae))))) (q (q (q (q (w 0xa9c0834007800e 0x57a08cc78b01ba 0x8d45a8811d971a 0x96012876c8243) (w 0x48e59a8a8104ad 0x49632988c50c3d 0x1c52093c8250e45 0x1954090413b843e)) (q (w 0x1dfc114895a8293 0x49436a414f91ee 0x4141d1853d01b6 0x2eac310880d0f02) (w 0x2c84033828b0a6e 0x1dac000876881b7 0xbc14541258516 0x1c720acc71d02ab))) (q (q (w 0x2c3a8415d805e 0x8438b415f8e96 0x224423d807c82c3 0xa3203ec71d0e46) (w 0x1dca0b1c6090752 0xba20bbc77b0016 0x49c03e41798312 0x69453682c680fb)) (q (w 0x2a4c28f8157063e 0xa2c03385370a7e 0x22d203ec72300fa 0x5ee34e84050716) (w 0x16240bd80030231 0xa7c04d81bf0d42 0x8d404f86db0f16 0x10542cf811f027e)))) (q (q (q (w 0x12a406e808a813f 0xd6c04f81250fb6 0x1c5403e871f027e 0x3040b0871c8117) (w 0x22e03e808b0e3e 0x14dc03381950291 0x22c03e87150516 0x261c03481a6813f)) (q (w 0x157c01c40698b3e 0x654060814f0fc2 0xa2c29b806700d2 0x4965c6814e8233) (w 0x14dc0338069032a 0x46438f41498516 0x22c04f807d04ca 0xc645cf888a8117))) (q (q (w 0x8bc15e8b8d01ba 0x167c08f813f0c2a 0x22c16086b50e2e 0x1b64074409f80fa) (w 0x1c5206ec6150afa 0x22bc38b409f813e 0x22e04f808b01d3 0x8e413e83cf0871)) (q (w 0x22f412982010466 0x62445b82cf05a6 0x28a208cc2a307ee 0x28941d183f7117a) (w 0x53e15188390b3e 0x1f404f81190115 0x65409081248117 0xa2c29b807d00d2))))))) (q (q (q (q (q (q (w 0x3ea04fc08b00ce 0x289445b88390746 0x6542cf809f0546 0x22c29b806700d2) (w 0x4ec034c28b00fa 0x1a40bc871e8117 0x22e04580e90116 0x1f40458b210291)) (q (w 0x30438f406980d2 0x22dc169814e8117 0x1d5a034c07d00d2 0x1dd204fc75f0016) (w 0x562074c35d0042 0x2c3bc40fb80d2 0x1a439241198ee2 0x4962ab82448243))) (q (q (w 0x155c092817f0e29 0x1c5a090c0fb0242 0x10d41ad872502ce 0x48406d806901f6) (w 0x222034c07d01f6 0x1f639187150c16 0x22615388bb0755 0x36e3c581cd0fb5)) (q (w 0x23e2034c0690df5 0x14fc23d85f50976 0x3ee30581831122 0x48615081291545) (w 0x2662cf809910dd 0xa2c29b80390fc1 0x1a1c31f85aa8073 0xe446b84750cb2)))) (q (q (q (w 0x6432f84dd15e6 0x64201cc28b0a6e 0x12441f28a71011a 0x10dc38a408d8bfa) (w 0x96012876a824b 0x42e16b810b10fd 0x4a60b58a0f001d 0x4ee3a980210e8d)) (q (w 0x1d3203ec07d0e2d 0xf52010c7590042 0x526384863513f6 0xae20a7c8b91379) (w 0x182413385750ab6 0x4961a5812482b3 0x5863a980fb0ec9 0x8d43ce82dd0061))) (q (q (w 0xc64de80d700fa 0x1f607d803f0ea9 0x1a40b087230062 0x45c14d878a8063) (w 0x40c295810881f7 0x1c640a7871b0272 0x1a4018813901f6 0x1d9402087628063)) (q (w 0x104064807c8083 0x41406b87c280fb 0x1acc20e805107f2 0x9421283eb063e) (w 0x1ddc22c82410916 0x96020834b00fa 0x114c3a6832f00f1 0xd2c4de8241131a))))) (q (q (q (q (w 0xf840ac839480f3 0xfc3b587490916 0x94209872300f2 0x1a401880410696) (w 0x9638e828b02ba 0x92018ca010251 0x29ac3fa4025824e 0x1a438c40318062)) (q (w 0x9606d8024807f 0x41402883e30e29 0x1064de80d708a6 0x2140128125007d) (w 0xd2c20940258e46 0x1c5c03482b280f3 0x141c1928b0680fb 0x16942ea8509166e))) (q (q (w 0x67c3518b790b12 0x54c11c8b97014a 0x266c0818109006a 0xde435c868d0426) (w 0x9403e80690272 0xfac304814a8193 0x1c7c37884590916 0xfc03e80c9026a)) (q (w 0x2143918155004a 0x156459240258e46 0x187201fc0e11132 0x2941cf407d88da) (w 0x192c30c868d08fe 0x191c01a807d0c8a 0x1c6a01ac1030212 0xdc44c407d8482)))) (q (q (q (w 0x2e34083811d12d2 0x2dba01bc78b0136 0x1b6c01b800302f6 0x2e3404d8659037e) (w 0x47c3c58235117a 0x1a445e84c10b3e 0x10438e4085804a 0x1a438c80850083)) (q (w 0x107c00d8280810b 0x1c6c25482af02e2 0x9403488bd010a 0x1dfc5c6846a8037) (w 0x87c042c4dd0cbe 0x9406080250036 0x1d8400587668037 0xa2c00d815c814b))) (q (q (w 0x1c9401887148183 0x6c060821f0e32 0x543b7403180d2 0x30417380310193) (w 0x1cca00dc28b0036 0x47c01b40318956 0x306044859f006f 0x10603480410e31)) (q (w 0x2242cf83ad006d 0x10401a871a806f 0x1a40ae8025006e 0x4ec3b040358516) (w 0xefc1e0891c806f 0xe845aa83b70126 0x16240a0821702f6 0x1b8c35186410cca)))))) (q (q (q (w 0x6fc0018013002e 0x198c33082010c46 0x1e2c3ed811f0182 0x2e34044859f046a) (w 0x372001c28b02ba 0x841fa8717045e 0xd438e8003006e 0x1a400d815d004a)) (q (w 0x1f438e40038516 0x1c5c45787148027 0x6c10f871f002f 0x37c1a040038006) (w 0x138420083910876 0x1a6435d84af0716 0x4411b80890cc6 0x20e45bf83a307ee))) (w 0x86045828b0546 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,64987585124560023427915816),(1,684582331289501721),(2,14647106637932219383812),(3,64987585124560023898038325),(5,17114521721),(8,123703179010133),(9,123708547711060),(10,17114497145),(11,15100018742),(12,66527433515093),(13,684600473231360025),(14,66498889919009148279898245),(15,554662125221656728397125492789),(16,314474552452516261892683374617),(17,1013427027100229785),(18,83571205644313),(19,12953264180),(20,38385793097221177853755396),(21,1745097),(22,249),(23,14429438073),(24,1837537373954220110),(28,21104029974472660392604216281098690584),(29,499942443484323884),(31,391843407708102681),(33,999917878961578119),(34,10268082216),(36,27808467073957205939494936),(37,104465417232519),(38,1148535566146920488),(39,7969930299079092658311),(41,4686035998007800291353),(42,13429801711537068875817),(43,1013428677844213893),(45,139102516093015),(46,2072613),(47,109959283810345),(48,21104030036372684855894208736691290144),(49,139103321989175),(52,10201145397),(53,123709488275609),(54,824242854582886440),(56,110510113611816),(57,67076048461901),(58,9298167925025503092800),(60,7933005245043559555125),(61,9298113859840010592280),(63,110511187370024),(64,7379346223155702169641),(65,824228557106110504),(66,38388006895679900590981173),(67,9372081013107238641757),(68,8389042221),(70,1148541614400536617),(71,968391031631585332),(74,1013432526336352469),(75,123709488111769),(76,38388006895679900993626157),(77,1783494176009527342),(78,1013428127350202518),(79,864760405808562240),(80,6107619413),(81,68010047315151016187601042),(82,900789202827526216),(83,1013428127551135879),(84,65289927305011402011459716),(85,986407080080089235),(86,118209782161448),(87,113263389401235),(88,8043753310768959438996),(89,8117549295362765340820),(90,968374535534575763),(92,4462657519995044427008637865156681),(93,14295834777),(94,12617670708),(95,436900845800923153),(98,7969862718693047320616),(100,116556689252436),(101,7969961830870668206214),(102,117108257234996),(103,38388006873149258003284014),(104,15101239449),(105,14295408692),(106,7859258839083149664308),(108,122407318197095717618630660),(114,4686035998008270299209),(115,5313225296512448634921),(116,869295341852868648),(117,100615582826536),(118,59929558425677),(119,15101239320),(124,1144037464882528343),(126,314474551308696521685982322694),(128,90168477327420),(133,314456417163125367218425397288),(138,1148524020133732392),(140,1008875593884500054),(142,309501634506926831462938378244),(143,572024226576769071),(144,571992890495377453),(145,2213848004917117386756),(150,4685909891720541708343),(151,140202833682622),(159,572025875844210733),(164,1416229364620416470272166362690491355026948113),(170,1761406),(174,8456708182),(175,819724409534857270),(177,1139534415011577896),(178,17114407033),(179,140202095476929),(180,123709555384467),(181,14295277608),(182,11611185204),(183,11074052148),(187,1134976383652405334),(188,824228557307437096),(190,563017030140862524),(191,15973408808),(196,12282290216),(197,118210990121000),(199,102266125303940),(200,140200551825449),(201,819750800901324841),(203,2398355985748178935849),(213,1071986467914825780),(214,792724804889280552),(216,16980287540),(218,100617126215720),(219,96768030212136),(231,562980193548214313),(232,68727664771117),(233,105561505325109),(238,15101255881),(242,1139534415548416053),(252,572004985593061401),(256,217707194990636),(257,1148555909662122156),(263,2089126),(272,16980123825),(273,37936842579973),(274,12483698728),(276,499951789333135404),(277,936843840987472014),(279,12953460776),(283,4362559541),(288,123709488275657),(289,12550823988),(294,3394583760066339667993),(302,314473645721158975884328550444),(303,97867541938228),(304,846774597487591476),(305,103365100077108),(309,38388006891179600975142974),(312,16980295801),(314,139652271947848),(315,990910679573143686),(322,12953559092),(323,138544975421525),(325,120),(328,1842040971433844782),(330,572025878461554743),(342,4575067281746565644332),(344,222855504012178968679329153063),(346,116561654743080),(347,139100906020916),(352,572025876515315765),(356,139100905914420),(364,571992890830880815),(370,9298113876332685008950),(371,6510272597),(374,139101711376572),(378,1679561),(380,1144053407936053374),(382,108310284689493),(383,1144019321397625006),(392,572010484828979255),(395,1744968),(409,1013428677710028948),(410,16980295892),(412,14295441480),(414,1139528365683712054),(418,138542827626549),(419,76774611829776611520815157),(420,972895730502008965),(426,11073388584),(431,3837170492802037260324),(441,3542202751401538994252),(442,77379960255384546129690686),(445,959370085729984564),(446,968391028141760564),(447,12952436760),(449,37782141844153106822406162),(451,981903479512563845),(452,1567320846489067599),(454,224306412503116),(456,69825095983126),(457,423386197420032007),(461,4685909891720541560857),(466,7933032307332046069895),(467,81373725884456),(468,139103053709512),(494,117110941712436),(501,123709689569481),(502,628941248031092350388593606804),(507,572025876515356719),(510,9371954914522668646535),(513,7010587004608040738951),(517,968384431072026756),(521,891782549570248757),(528,90170222338100),(529,9408911456361258533036),(533,13153763368),(536,106114013265960),(537,4095438417333848432646),(539,13289054248),(543,1695942),(546,120411020501140),(552,864775246732394560),(554,436896997912944672),(557,1139528367697559616),(563,107760528621621),(568,8781659038184674590745),(570,499942443484299308),(573,1433640),(574,1417256),(579,53882311630898),(581,123709756727497),(582,68010194893611054184792209),(584,140202095526088),(586,76775054659769705311027350),(587,4685756755037546512428),(589,1148525664098656264),(590,972865490711134248),(594,572025876515356727),(600,69827377619015),(602,38388006927186405009727526),(604,7969961822624330858628),(609,9445872513899807907892),(611,139104194560052),(614,137999850397758),(617,224851335888900),(619,563003285842878496),(625,1153061709185556688),(626,3542202753600629358668),(627,119860794851527),(629,77380661308240887025246361),(635,51682885427219),(646,9445746381770938777753),(647,1148541614803321039),(651,14363033724),(653,16979255381),(658,1134960438116098101),(659,792724803009544232),(664,8117490733720175542417),(665,103363288014900),(668,123709756711113),(675,4612028327736753111084),(679,968391031027605556),(682,17114259496),(688,562985690569449504),(694,572004985794387993),(695,10268180532),(696,999917328266371222),(697,120410953179188),(716,990910129816936500),(717,16711950552),(720,1499188),(724,1013430326977044532),(727,2089095),(733,139099228020788),(739,16980385844),(740,572010484829003831),(751,9408839381174766108724),(759,139652338819167),(771,999917878962200726),(777,1417268),(780,213856219611140),(784,68725651284021),(785,213858904293420),(794,3320765255823988736044),(800,3318049),(806,9224371956932157210771),(810,571987392802971689),(814,4686036001855554265096),(815,572025878663061551),(816,222105241501740),(817,224854020571180),(822,4612122914325856264217),(823,2361457992901419450412),(827,116561655660693),(836,46733271146501),(837,4575224926977527496773),(847,572010485164728400),(848,3252323),(849,3342435),(850,391851654649405462),(851,38385424153325907137044505),(858,15100813376),(862,47832447107091),(864,8322211925),(866,9408911450314413629510),(867,2213848004917117394950),(868,123708548259973),(869,17114603726),(870,563017030140936269),(878,571992889958408224),(879,3837341644433029365768),(883,9445881507353825239200),(887,391843407506776071),(890,12483657775),(894,68727664648261),(916,572025878663061566),(917,436896996973273113),(918,139100905013300),(920,117106310848599),(923,3394583758416938008601),(924,123709488275508),(929,972895731106128007),(959,69827377741886),(962,563003285440143392),(964,110511187443849),(965,4026982453),(968,2089158),(969,47832447057945),(972,51682885394454),(974,34088551882774),(976,6174728277),(977,3837251556495415623705),(981,314474552489423269086462836808),(988,309517955854095904492445089833),(991,8006751703236677795904),(998,10805780544),(1004,6174711827),(1005,3691421732),(1006,140754468700348),(1010,119861063303365),(1011,968384434159108228),(1012,968384431072002180),(1016,65289927264453166841905286),(1017,69826370822199),(1018,14832804046),(1019,7969961826475842797703),(1020,15089679859869974413318),(1030,35737685041193),(1031,123709353918617),(1032,4612122914325319295017),(1033,1013427024415604872),(1037,46733808074805),(1038,549493036447866899),(1039,130300651741276),(1043,17249050688),(1046,100615582834820),(1050,117108257235078),(1051,1343597),(1052,69827377725500),(1054,571992890495336480),(1056,571992890495352870),(1059,4686035998007666155573),(1063,116556353568855),(1064,436884902009708561),(1066,572025876515373116),(1067,499949041896489006),(1068,123709286195287),(1069,4685909891719199383577),(1070,9371959417022582866041),(1071,4685909879623900274705),(1072,819724955532304406),(1074,123709421158521),(1079,572010484829143110),(1081,34088551882790),(1086,69827377856604),(1087,571992890495377446),(1090,563003284903239712),(1091,140750441865376),(1096,1761487),(1103,68723839262773),(1106,9445602263833211363488),(1112,1679556),(1119,490941842641748012),(1120,10805780496),(1130,40134926139417),(1131,309514329740787404001386004512),(1144,77078245336349749439611014),(1146,247720521641435143),(1154,118761685926095),(1156,563017027993190445),(1158,14295531653),(1164,1013430876733325513),(1166,69827377872990),(1171,100617260679191),(1175,4685909891720541642777),(1182,1122439),(1185,77380587521266241387331744),(1186,3837359656632179826705),(1197,69827377872958),(1199,38083524775852071021019158),(1203,8302034749398523125920),(1206,69825498669118),(1211,69822679752751),(1212,1013430327178879126),(1229,22542136057861),(1234,69825297080375),(1235,69825297129531),(1238,15973671113),(1242,572024229395554336),(1243,572025876515348512),(1248,122604070346814),(1251,572024229395554366),(1253,38387453493360987906490416),(1258,1819489987478298665),(1267,1139540462862303419),(1275,140754468438203),(1281,563003286044188704),(1292,8191327264457543311495),(1293,999917878961684612),(1305,8191327264458147291289),(1315,892997),(1322,139101174472756),(1335,140754603163870),(1339,13893181606),(1345,972895731106570390),(1352,16711950551),(1353,2072740),(1354,4686035998007800373303),(1364,571992890495352854),(1365,571992890495377430),(1366,999919528296767623),(1367,118210990121107),(1370,30240126869509),(1382,8302025743848535490655),(1384,423386197419933718),(1388,1139540462862188716),(1392,563017029805056045),(1398,16040542380),(1400,9445746381771072995481),(1420,122608030015634),(1424,391853303446970393),(1425,33539064520742),(1426,47832447000584),(1429,563017029335531597),(1431,999917329071923353),(1432,1153045214564819104),(1433,572024230267854903),(1435,53332622811168),(1447,67103352950413652806238343),(1449,3542193746401240399948),(1452,201218077605937),(1455,391847256133115929),(1458,1949831),(1467,1842007985816510510),(1468,436884902143983641),(1470,68726725238869),(1471,69827377856572),(1478,8389091381),(1479,3837283095438514528281),(1487,2140029502325107515398),(1493,47831507476487),(1498,572025877991931983),(1503,15101305038),(1511,68726725025851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2603198 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd638a85550e49 0x1c945af82cf025d 0x1de201bc719006a 0x8401b876302ca) (w 0x9400d80030516 0x4c38c402180d2 0xde120871c8027 0x1a2404483f70245)) (q (w 0x1a401080130546 0x6c38f80250006 0x4e00a87248007 0xc0528119006e) (w 0xa2c034801b0042 0x1a401b87188007 0x2241fb85468037 0x1c6c1518621095a))) (q (q (w 0x5e012801b002e 0x1f6c08e81990d4d 0x22400b8ab5023e 0x5e01280030b3e) (w 0xac38f88110e35 0x5c01280690006 0x3f200bc0690e32 0x2eac044801b8546)) (q (w 0xac42c828a8043 0xde03480170e32 0xfc01080850e3d 0xc0128017006e) (w 0x86145815d002f 0x259c26a89270879 0x1c5423382a30d6a 0x163c1fc804f007e)))) (q (q (q (w 0xfac262891904ee 0xc232832d0a72 0x5c01080110192 0x1a438c80250516) (w 0xa2c00a80f88007 0x940348316804b 0x1bec00b80210006 0x3cc36483588007)) (q (w 0xf2438f80eb105a 0xc0bf8437015a 0x860688002802f 0x2ba012c4e314dd) (w 0x1d0c41a800f0666 0x5ac23e8407038a 0xde23d889108ba 0x185457882ff0a19))) (q (q (w 0xb0438b403f845e 0xa2c005847b007e 0xfc456640418006 0x2efc2a883950bba) (w 0x35c2968979028e 0xb5c43f8aab02e6 0x58c3ae81770e9e 0x224423d8037007e)) (q (w 0xc22e828b0016 0xfe5df864c806f 0x127407880f50189 0x2b41608714809f) (w 0x25c00140698006 0xf94278802480fb 0x1f40208744804b 0x5c0c5803700d2))))) (q (q (q (q (w 0x2c392871d0006 0xa00bc28b0e3a 0x5c38f4037809e 0x1060638002802f) (w 0x1b2a010c0210e3d 0x1c6a012c5fd004a 0x5c38f80110042 0x2ac05840178516)) (q (w 0x24143a1800f106a 0x5ac38e8457080e 0x5e438a40218006 0x860108017006a) (w 0x574145805b068a 0x115c30340358516 0x177426a85ef009f 0x94c14d810b03de))) (q (q (w 0x1e7406b81211082 0x174c11a80170006 0x8601a802105ae 0xd638e8457006d) (w 0x1c9201bc0210e2d 0x514117831d0bfe 0xc01b878b0532 0x1d7c026874480d3)) (q (w 0x13621a802100d2 0x13438a81150e49 0xc05d800300d2 0x57c074809e809b) (w 0x841458069009a 0xdac2588030809b 0x4f41ed80590d3e 0x198c00180ff11ae)))) (q (q (q (w 0x4fc32f86610c82 0x16611184dd134a 0x35c02c87bf021d 0x2e7c3e6800515a2) (w 0x197c09f878b0136 0x1054001875d0082 0x269411a839300b6 0x16145801709ba)) (q (w 0xb3c14c822f0625 0x13743bf878b028a 0x1439180418006 0x16c00b804d0042) (w 0x20c3a240058516 0x1400b804d09ba 0x1438a40218042 0x3ac03681b4800b))) (q (q (w 0x84001822f000a 0x51401a8002800b 0x160018037000a 0x2a543aa812d0ea5) (w 0x1c741458015068e 0x1f6a010c005002e 0x86010872300ba 0xd61458015068d)) (q (w 0xfec05080730f55 0x167c16087550eae 0x7bc4e54035806a 0x8dc0d6810b0416) (w 0x1da43ed804902ae 0x484420831102e6 0x1c8c22d82f905ae 0x841ad807f006a)))))) (q (q (q (q (q (w 0x5400b800301fe 0x861458235000a 0x84000c18b0001 0xa2c00280170006) (w 0x14009828a8043 0x1c740208016806b 0x1428b80350042 0x1dbc17387748043)) (q (w 0xa2c0028017002a 0xc0008020806b 0x861458005002e 0x1dbc17c85250ebd) (w 0x1d2201bc28b002a 0x840418745108e 0xdc00b84dd000a 0x145c38e8017000a))) (q (q (w 0x3943a34037800a 0x137401080830e92 0x143918017006a 0x3ac0368430806b) (w 0x8400287490312 0xd2020c003006e 0x10c201ac0410a36 0x106001807f0312)) (q (w 0xd402082e70e91 0xdc0108005002e 0x5c00280010e3a 0xe12000c0030516) (w 0x113426a850907a2 0x44405b80c30fce 0x1600181130266 0x35c0ae88610e2d)))) (q (q (q (w 0x161458435000a 0xc00280770815 0x46403c8758800b 0xa2c21a80050e9a) (w 0xc42f88c0800b 0x2fc46040178002 0x43c26a80170e8e 0x101c3a18835009e)) (q (w 0x35c43040178006 0x1c0028717002e 0x10d40ae80050516 0x121c34540058516) (w 0x1f64351841d0712 0x1aec55a802907fe 0x65c00f8b770ed6 0x8d432a82d7113e))) (q (q (w 0xc3a681190eb2 0x5e1458001086a 0x7e22b8461000d 0xa2c0018017000a) (w 0x13e40638444800b 0x2a0c145800b0006 0xc59780f7080e 0xf141c24017800a)) (q (w 0x28641a68021892a 0x3dc145800b00de 0xa840a440298006 0x1b743788851166e) (w 0x24446040358002 0x1dc0868133006a 0x120c24c80b5001e 0x2a0c26a84f9134e))))) (q (q (q (q (w 0xc07b800b1466 0xd600280290516 0x103c3c48387001d 0xc0148035081a) (w 0x107438d4029800a 0x12541fc83a5063e 0x30c3f3800f0896 0xa2c0058003016e)) (q (w 0x1400180f70052 0x5c0038717002e 0xb62002c71f0516 0x55200bc001041a) (w 0x7c0014005800a 0x1638f828b000a 0x440680170d8d 0x35c430815c803f))) (q (q (w 0x11741458435021e 0xa60018005028e 0xe5201ac06b0005 0x51c22e848d0a62) (w 0xebc56c40378006 0x2c641ca81c10386 0x20400680a7169e 0x74098812b006e)) (q (w 0x1bc3f8400d8996 0x3dc0a3845d021a 0x7600280290006 0xa6400682a30e45) (w 0x3dc08689790002 0x36001814708ba 0x188c36880550e45 0x411b880d002e)))) (q (q (q (w 0x206c18f81e4802f 0x3400b84cb0e36 0x140148035003a 0x18244a1400d82aa) (w 0x10c27483950e46 0x29c0a3845d0226 0x6c00f829901ea 0x4406800f0066)) (q (w 0x3400180b70186 0xa2c21a815d000a 0xd5c20940058e2e 0xc23080a50e8e) (w 0xa2c0008537086a 0xa2c00583fc801b 0x51c00bc00301ea 0x3d449e800d0226))) (q (q (w 0xd2438c400d8006 0xa2c00080050a6e 0x7603b87e88037 0x14dc38c801f8006) (w 0x1c62014c0010516 0x14dc014801b0fd2 0x14000828b001a 0x15c3f4400d8006)) (q (w 0x1f6c0cd887e8037 0x3423080a50e8e 0x1429b84350006 0x15c2006c28b0002) (w 0x5c00f834b0042 0x5e145800b0006 0x27400d893d0fed 0x3dc00b800301ee))))))) (q (q (q (q (q (q (w 0x4145805f0006 0x1c62006c00d000a 0x14dc001800d08c2 0x1c5c1458001000a) (w 0x12541e689ac800b 0x118400480f51436 0xd2400740098696 0x1184004801d155e)) (q (w 0xc14580098016 0x2abc23080a2801b 0x3424583eb0006 0x34003828a801b) (w 0x2a0c1f6804e800f 0x115c2038743106a 0xc22b80ca802f 0xa2c00580168037))) (q (q (w 0x101c3a1801b0006 0x2e27d800308ae 0x13c38f89790129 0x32c005800308ae) (w 0xc22b84070e86 0x25c0024007800e 0x1600180070e3e 0x1429b800d0e31)) (q (w 0x1c72002c28b0002 0x1e002828b0e62 0x1fe4018400b83a6 0x1e644378bb5007a) (w 0xb4c3dc85870472 0x137441c8b7f0d9a 0x3fc32f859f0e52 0x3615180010006)))) (q (q (q (w 0x1c72005c00b0e29 0x13dc1c14017800a 0x6e000865509ba 0xe0a00ec3390005) (w 0x73c11a895f01c6 0x6e00d878b0002 0x221422a84d70719 0x18f40d38065027a)) (q (w 0x56c269861903ce 0x5d41af86bd10e6 0x1bbc00180ff0036 0x5c00e8001046a) (w 0x20741c1401b8602 0x19545c682010d42 0x5c00081cf0b3e 0x1c9437384ea803f))) (q (q (w 0xc23481510c2a 0x2c00f801b0e3e 0x128c158400b800e 0xe404c84b515c2) (w 0x167c000800301fe 0x2c38a401b8cbe 0x2c42780168017 0x11143f2400b8516)) (q (w 0x1c7c0738006803f 0x8ac21140218002 0xfa40c683c70796 0x155c248820f0f22) (w 0x50c00287250053 0x1c00680030176 0x5c00582650e3e 0x11c21f400d8042))))) (q (q (q (q (w 0x1f94416800f1026 0x203c0b48445066e 0x34234800b018e 0x100c409400d8006) (w 0x10b4416800f0b1e 0x31c234833702d2 0x862628003101e 0x6a019c5ff110d)) (q (w 0x9942cf84dd0d9a 0x126a00dc0170016 0x44a28065063e 0xd401986f2806b) (w 0xc3e6800b0e4a 0x1c006801d0036 0x6c39240338e3e 0x50c00580050052))) (q (q (w 0x1c019801d0006 0xc05d871f001a 0x1d7c4e08510800b 0x7c167850f07ca) (w 0x31c0a384690042 0x8c3ae84c5101e 0x34002800b0006 0x1c6c145801700b6)) (q (w 0x1614580170032 0xc003c5370671 0x600280010516 0xe00b82e70e36) (w 0xc38f8859002d 0x2a2000c28b0002 0x101c22b80cd074e 0x12e2001c00106fa)))) (q (q (q (w 0x15ca002c74306a2 0x1f940e2800b8002 0x184c448847b0856 0x6c4391400d8002) (w 0x18c38b40178002 0x415b89f68033 0x3c2478aac8037 0x23c1be8421072a)) (q (w 0x1bec00184570b32 0xe38e800106aa 0x40200ec0010089 0x5c06682630532) (w 0x1c0200fc00106aa 0xc00b801f152a 0xc077871e8007 0x7e000837e8007))) (q (q (w 0x143f240038006 0x101c3a1800f0156 0x41be854f08ae 0x2a5400b40058e3a) (w 0x128c05c88568043 0xb7436680cf093e 0x114429b8729123a 0x105426e80210eb6)) (q (w 0x406680170b3e 0x8cc0ab82608043 0x11d40ba88410346 0x242414c829d0076) (w 0xb5c2cf895b10aa 0xe541d880070002 0x11a406683330b52 0x8438f8001002e)))))) (q (q (q (q (q (w 0xc00287170e42 0xc2001c01f0df6 0x14ec2e085bf0522 0x167410181e30af2) (w 0xec41e188f10326 0x83c2d781910aae 0x430984910f22 0x10d405d82650e4a)) (q (w 0x982002c01702ba 0x16fc14c80d50a3a 0x80c2bc853b0b82 0x23c436285df0b3a) (w 0x155c19d83c70786 0x12443c885af0322 0x994002875f0c26 0x10d405d8027019a))) (q (q (w 0x74000801702ba 0x42b740058006 0x2ec0468724800f 0x574002871f086a) (w 0x2432001c003003a 0x1c82002c00102de 0x1d5a001c6fb0006 0x1845bc401f87ba)) (q (w 0xb5c09c8909138e 0x1dc400f80218b3e 0xc00b8355001a 0xf72006c15d0002) (w 0x144592401f8002 0x41aa822f036e 0x1cac00f87168047 0x4001800d06aa)))) (q (q (q (w 0x1ce438e400d8e3e 0x34c130401f8002 0x7e00f800c8053 0x9cc11d833f0865) (w 0x2ccc55486a51212 0xc6070859f05ae 0xc4019c0250e49 0x712018c017062e)) (q (w 0xa201ac2250096 0xdec00780350486 0x14ec1678b7f0532 0x14840b5847d03f2) (w 0xa60008355002e 0xc401480250ebd 0x34001801f0046 0x97414a400d8e42))) (q (q (w 0x7e2cf86dd136e 0x158400f88d50149 0x1e8a011c0170056 0xa74183847502ea) (w 0x1294599865d1212 0x19c0ae859f05ae 0x5c01587190a6e 0x8e001800d0046)) (q (w 0x43bc855708e1 0x1e4c09c856d0066 0xc5a011c0030046 0x46c0c7402991aa) (w 0x1fd4059812b0016 0x1430980d3050a 0x4cc38b80011122 0x3401180290e3a))))) (q (q (q (q (w 0x1bf436f40058006 0x1bf45c7402996a6 0x21f40e888bf073a 0x14c01485370b3e) (w 0xc5c29b80670cba 0x3841c8859f082a 0xc002800d002e 0x9d40b38752802f)) (q (w 0x5c59084350056 0xc002800d0046 0x42d087150e42 0x20dc43e4003805a) (w 0x41aa8a92800b 0x1c3c03d8004801b 0x1c8c1aa8003003a 0x1c2a00bc001001a))) (q (q (w 0xc00b8015003a 0x6ac27f881e802f 0x2ccc4848551003e 0xc2cf82d7052a) (w 0x279c0e2401f8002 0x2627d80088047 0x7e391801f02b9 0x8a014c0010b75)) (q (w 0xea4263855b0592 0x7c29f802902da 0x1c5400080090006 0x1bec38e80170e42) (w 0x5e001871a8013 0x1e37d8009000d 0x2638580270eb5 0x1d2419e82e50f41)))) (q (q (q (w 0x7e21a80030b92 0x5400f82e70edd 0x7e39080070006 0x1d7c20c8a4710f9) (w 0x1d436083fb002a 0x9c22d84fb0eaa 0x1bec0008003086a 0x7c004801f000e)) (q (w 0x14408440078002 0xab459181730a4e 0x82c4bb81c90042 0x4e416b883d0616) (w 0xed439b40098002 0x21c3368a030f0a 0x5c004800d0ef6 0x2609c8003002a))) (q (q (w 0x7e001800d05c9 0x7c002800d0e9d 0xd54003800902be 0x216c3b740098002) (w 0xe6c043400d802a 0x54006851b0f42 0x1d244978750801b 0x2d62006c015001a)) (q (w 0x275414187f3136a 0x4e416b883d0616 0x266c06c815d0dc2 0x34004813911ea) (w 0x2638a80070006 0xa1c39688270fb9 0x40048017093e 0x271c07688be801b)))))))) (q (q (q (q (q (w 0x74443e849712da 0x5c391859f02fa 0x1c5a00fc001001a 0x26d412640098012) (w 0x139c22340218a16 0xcd437884d507e6 0xc6416785db06ea 0x162c52a8133026e)) (q (w 0x182c26185ad0b3a 0x12042ce80210002 0x88430582ed0986 0x7c29f800914aa) (w 0x5c07f84fb001a 0x1e0008003000e 0x1e00380030025 0xa1405e8533001d))) (q (q (w 0x1c38a40098002 0x240388676800f 0xa141178263036e 0x2600083550006) (w 0x1e01680070e41 0x5ba006c00104bd 0x42e340138002 0x86000866e803f)) (q (w 0x6aa011c0010b41 0x430940298002 0xc600082848057 0x9a019c00106a9) (w 0x415a40278002 0xd6003871e8003 0x1c8201bc59b0e41 0x1bd201bc03708e6)))) (q (q (q (w 0x2bb401440398016 0x182400d80030056 0x8a200dc7230a7e 0x1dfc4ad829d054a) (w 0x78c0c9403b90aa 0x15442968b650076 0x6c00e82d712b6 0x5c008815d006a)) (q (w 0x760138717006a 0x7600e80370069 0xe5425680390c69 0xef443e8b7d179e) (w 0x242414a853b0a82 0xb5c4ad85510052 0x22442cf802b0006 0x60018000804f))) (q (q (w 0x14b45b288a50325 0x2c5988394806f 0x156c48e81c509aa 0x53401880370aa2) (w 0x9c38080010c2a 0x1c3c38381dd1122 0xac38580250022 0x5c00d801d005a)) (q (w 0x7340104001806a 0x2dfc0d281e31646 0x14b429d81730326 0x6e001802916ca) (w 0x1200ec01f0e45 0x1c001871b04d6 0x9c38d400585ae 0x7601a801d0006))))) (q (q (q (q (w 0x9b433b82330019 0x1e8c0d2830502ae 0xba006c0670006 0xd45488721003a) (w 0xd3c01f800e803b 0x3e29784cd14ee 0x21042c38b2b06e5 0x4c17a800f02e6)) (q (w 0x1c6c0088007000a 0xef426a859f0aa2 0x9c4391895b052a 0xc00a885d05ae) (w 0x160198004801f 0x14dc01d81750019 0x3c3b0800511aa 0x9c4391871b0022))) (q (q (w 0xc00a885d05ae 0x1c8400e8001006a 0x2438b4005805a 0x643914009800a) (w 0x3e0ee8034801b 0x36002800d0069 0xe5c45882fd09c9 0x24740e2800b072a)) (q (w 0x2e00d85510ab6 0x2a008c00f0e31 0x22440158435000e 0x5c00880670cba) (w 0x40028009001a 0x574004800f00be 0xd45488721086a 0xa2c00188648003)))) (w 0x8c38a80350002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2603198 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),(R u57 Z2076 57),Z3300⟩,⟨Z190,(R u21 Z1452 21),Z2275,Z3612⟩,⟨Z570,Z1606,Z2444,Z3925⟩,⟨Z967,(R Z1867 u116 116),(R u57 Z2924 57),Z967⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1217 120),Z2144,Z3322⟩,⟨Z406,Z1511,Z2330,Z3666⟩,⟨(R u78 Z700 78),Z1723,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),(R (R Z3978 u15 15) u79 79)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1911 37),(R u57 Z3111 57),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3473⟩,⟨Z495,(R u78 Z1540 78),Z2366,Z3765⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1788 u33 33) u51 51),(R u120 (R u114 Z2791 114) 120),Z4048⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1062 85)⟩⟩,⟨⟨Z158,(R Z1339 u122 122),Z2258,Z3524⟩,⟨Z522,(R Z1576 u15 15),Z2394,Z3824⟩,⟨Z920,Z1822,(R u115 Z2849 115),Z4104⟩,⟨Z1128,Z2042,Z3247,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1180,(R u121 Z2096 121),(R u120 Z3304 120)⟩,⟨(R u78 Z287 78),(R u85 Z1475 85),(R u37 Z2284 37),Z3635⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3931⟩,⟨(R u115 Z971 115),(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u115 Z971 115)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1223 120),Z2158,Z3327⟩,⟨(R u65 Z434 65),(R Z1521 u14 14),Z2341,Z3690⟩,⟨(R u78 Z719 78),Z1749,(R u115 Z2639 115),Z4018⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1936 101),(R Z3129 u53 53),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1277 121),(R Z2219 u123 123),Z3491⟩,⟨Z499,Z1544,(R u78 Z2370 78),Z3774⟩,⟨(R u78 Z817 78),Z1798,(R u120 Z2795 120),Z4054⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),(R Z3205 u122 122),(R u21 Z1078 21)⟩⟩,⟨⟨Z163,Z1355,Z2262,Z3551⟩,⟨(R Z534 u15 15),Z1580,Z2409,Z3868⟩,⟨(R u114 Z924 114),(R (R Z1839 u44 44) u164 164),(R u120 Z2889 120),Z4114⟩,⟨(R u21 Z1133 21),(R u120 Z2047 120),(R Z3260 u123 123),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z35,Z1190,(R u121 Z2109 121),(R u120 Z3308 120)⟩,⟨Z353,(R u85 Z1488 85),(R u101 Z2310 101),Z3642⟩,⟨(R Z615 u92 92),Z1640,Z2483,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u115 Z982 115),(R u101 Z1891 101),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R u115 Z982 115)⟩⟩,⟨⟨Z87,(R u120 Z1228 120),(R Z2168 u122 122),Z3424⟩,⟨(R u65 Z446 65),(R u78 Z1529 78),(R Z2353 u14 14),Z3742⟩,⟨(R u78 Z723 78),(R u114 Z1754 114),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z4032⟩,⟨(R Z1038 u116 116),Z1958,(R u121 Z3143 121),(R Z1038 u116 116)⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2250,Z3500⟩,⟨(R u78 Z503 78),Z1554,(R u78 Z2374 78),Z3810⟩,⟨Z822,(R u115 Z1808 115),Z2806,Z4064⟩,⟨(R u21 Z1085 21),Z2011,(R Z3210 u122 122),(R u21 Z1085 21)⟩⟩,⟨⟨Z177,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2267,Z3601⟩,⟨Z542,Z1588,Z2416,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z930 u81 81),(R (R Z1844 u44 44) u164 164),(R u120 Z2900 120),Z4124⟩,⟨(R u21 Z1143 21),(R u120 Z2051 120),(R u120 Z3292 120),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1205 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318⟩,⟨Z402,Z1500,(R u101 Z2317 101),Z3651⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1656,Z2487,(R (R Z3969 u15 15) u79 79)⟩,⟨Z992,(R u37 Z1906 37),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z992⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2188,Z3447⟩,⟨Z488,(R u78 Z1536 78),(R u78 Z2359 78),Z3747⟩,⟨Z796,(R Z1760 u97 97),(R (R (R Z2670 u50 50) u51 51) u56 56),Z4038⟩,⟨(R u21 Z1044 21),(R u37 Z1969 37),Z3158,(R u21 Z1044 21)⟩⟩,⟨⟨Z154,Z1319,Z2254,Z3517⟩,⟨Z515,Z1562,Z2385,Z3817⟩,⟨Z894,(R Z1813 u97 97),(R u120 (R u115 Z2838 115) 120),Z4070⟩,⟨(R u85 Z1107 85),Z2026,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1107 85)⟩⟩,⟨⟨Z183,(R (R Z1391 u92 92) u123 123),Z2271,Z3608⟩,⟨Z554,(R Z1602 u79 79),(R Z2432 u79 79),Z3917⟩,⟨Z944,Z1853,(R u120 (R Z2908 u116 116) 120),Z4140⟩,⟨(R u85 Z1157 85),Z2064,Z3296,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),(R u57 Z2080 57),(R u120 Z3301 120)⟩,⟨Z191,(R u21 Z1456 21),Z2276,Z3613⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1609,Z2450,Z3928⟩,⟨Z968,(R Z1868 u116 116),(R u57 Z2925 57),Z968⟩⟩,⟨⟨(R u65 Z65 65),Z1219,Z2145,Z3323⟩,⟨(R u1 Z420 1),Z1513,Z2332,Z3668⟩,⟨(R u78 Z709 78),Z1727,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1913 37),(R u57 Z3112 57),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1268 121),Z2198,Z3475⟩,⟨(R u78 Z496 78),Z1541,Z2367,Z3767⟩,⟨(R u78 Z814 78),(R (R Z1791 u33 33) u51 51),(R u120 (R u114 Z2792 114) 120),Z4049⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1066 85)⟩⟩,⟨⟨Z159,(R (R Z1340 u92 92) u122 122),Z2259,Z3525⟩,⟨Z528,(R Z1577 u15 15),Z2399,Z3825⟩,⟨Z921,Z1825,(R u115 Z2850 115),Z4105⟩,⟨Z1129,(R u120 Z2043 120),Z3252,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,(R u121 Z2100 121),(R u120 Z3305 120)⟩,⟨(R u78 Z288 78),(R u85 Z1481 85),(R u37 Z2287 37),Z3637⟩,⟨(R Z612 u92 92),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3937⟩,⟨(R u115 Z972 115),(R u37 Z1879 37),(R u121 Z2940 121),(R u115 Z972 115)⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1224 120),(R Z2164 u122 122),Z3328⟩,⟨(R u65 Z440 65),(R Z1524 u14 14),Z2343,Z3694⟩,⟨(R u78 Z720 78),(R u114 Z1750 114),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z4019⟩,⟨Z1016,(R u101 Z1937 101),(R u121 Z3132 121),Z1016⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1280 121),(R Z2220 u123 123),Z3495⟩,⟨Z500,(R u78 Z1545 78),(R u78 Z2371 78),Z3793⟩,⟨(R u78 Z818 78),(R u115 Z1799 115),(R u114 Z2796 114),Z4055⟩,⟨(R u21 Z1080 21),(R u101 Z1997 101),(R Z3206 u122 122),(R u21 Z1080 21)⟩⟩,⟨⟨Z174,Z1358,Z2263,Z3559⟩,⟨(R Z537 u15 15),Z1583,Z2411,Z3870⟩,⟨(R u114 Z925 114),(R (R Z1840 u44 44) u164 164),(R u120 Z2894 120),Z4115⟩,⟨(R u21 Z1140 21),Z2048,(R Z3262 u123 123),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1193,(R Z2112 u97 97),Z3309⟩,⟨(R Z376 u136 136),(R u85 Z1490 85),(R u101 Z2311 101),Z3644⟩,⟨(R Z616 u92 92),(R Z1653 u92 92),Z2484,(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z983 u81 81),(R u101 Z1895 101),Z3052,(R Z983 u81 81)⟩⟩,⟨⟨Z88,Z1235,(R Z2169 u122 122),Z3427⟩,⟨(R u65 Z447 65),Z1530,(R Z2354 u14 14),Z3743⟩,⟨Z777,(R u114 Z1755 114),(R (R (R u115 Z2645 115) u116 116) u123 123),Z4033⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1959 37),(R u121 Z3144 121),(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z149,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2251,Z3501⟩,⟨(R u78 Z504 78),Z1557,(R u78 Z2375 78),Z3811⟩,⟨Z823,Z1809,Z2826,Z4067⟩,⟨(R u85 Z1103 85),Z2016,Z3211,(R u85 Z1103 85)⟩⟩,⟨⟨Z178,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2268,Z3602⟩,⟨Z546,Z1592,Z2420,Z3903⟩,⟨Z936,Z1845,(R u120 Z2901 120),Z4131⟩,⟨(R u21 Z1144 21),(R u120 Z2053 120),Z3293,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1213,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3319⟩,⟨Z403,Z1501,(R u101 Z2322 101),Z3661⟩,⟨(R u78 Z651 78),(R Z1657 u92 92),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R (R Z3970 u15 15) u79 79)⟩,⟨Z993,(R u37 Z1907 37),(R (R (R Z3104 u92 92) u116 116) u122 122),Z993⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3449⟩,⟨Z489,Z1537,Z2361,Z3749⟩,⟨Z797,Z1765,Z2753,Z4039⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),Z3168,(R u21 Z1046 21)⟩⟩,⟨⟨Z155,(R (R Z1336 u92 92) u122 122),Z2255,Z3519⟩,⟨Z516,Z1566,Z2387,Z3820⟩,⟨Z897,Z1818,(R u120 (R u115 Z2839 115) 120),Z4076⟩,⟨(R u85 Z1108 85),Z2029,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1108 85)⟩⟩,⟨⟨Z184,(R (R Z1392 u92 92) u123 123),Z2272,Z3609⟩,⟨Z558,(R Z1603 u79 79),Z2435,(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R Z959 u17 17) u51 51),Z1855,(R u120 Z2909 120),Z4167⟩,⟨(R u85 Z1158 85),(R u57 Z2067 57),Z3297,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1170 85),(R Z2086 u33 33),Z3302⟩,⟨(R (R Z272 u5 5) u14 14),(R u21 Z1458 21),(R u37 Z2278 37),Z3632⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1614,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3929⟩,⟨(R u115 Z969 115),(R Z1869 u116 116),(R u57 Z2927 57),(R u115 Z969 115)⟩⟩,⟨⟨(R u65 Z66 65),(R u120 Z1221 120),Z2147,Z3325⟩,⟨(R u1 Z421 1),Z1515,Z2335,Z3670⟩,⟨(R u78 Z714 78),(R (R Z1735 u33 33) u50 50),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1932 101),(R u57 Z3117 57),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),Z2205,Z3488⟩,⟨(R u78 Z497 78),(R u78 Z1542 78),(R u78 Z2368 78),Z3769⟩,⟨(R u78 Z815 78),Z1796,(R u120 Z2793 120),Z4050⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1986 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z160,Z1341,Z2260,Z3545⟩,⟨Z532,(R Z1578 u15 15),(R Z2404 u15 15),Z3854⟩,⟨(R u114 Z922 114),Z1831,(R u120 Z2887 120),Z4112⟩,⟨(R u21 Z1130 21),(R u120 Z2045 120),(R Z3258 u123 123),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1187,(R u121 Z2102 121),Z3306⟩,⟨(R Z296 u69 69),(R u85 Z1482 85),(R Z2299 u173 173),Z3639⟩,⟨Z613,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2465,Z3938⟩,⟨(R u115 Z980 115),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2941 121),(R u115 Z980 115)⟩⟩,⟨⟨(R u65 Z70 65),Z1225,(R Z2166 u122 122),Z3359⟩,⟨(R u65 Z441 65),(R Z1525 u14 14),Z2346,Z3701⟩,⟨(R u78 Z721 78),(R u114 Z1752 114),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z4022⟩,⟨(R Z1036 u92 92),(R u101 Z1938 101),(R u121 Z3137 121),(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R Z2221 u123 123),Z3496⟩,⟨Z501,(R u78 Z1546 78),Z2372,Z3794⟩,⟨(R u78 Z819 78),Z1800,(R u114 Z2797 114),Z4056⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),(R Z3207 u122 122),(R u21 Z1081 21)⟩⟩,⟨⟨Z175,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2264,Z3560⟩,⟨(R Z538 u15 15),Z1584,Z2413,Z3871⟩,⟨(R u114 Z927 114),(R (R Z1842 u44 44) u164 164),(R u120 Z2895 120),Z4122⟩,⟨(R u21 Z1141 21),(R u120 Z2049 120),(R Z3263 u123 123),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1199,Z2117,(R u120 Z3310 120)⟩,⟨(R Z378 u136 136),(R u85 Z1493 85),(R u101 Z2313 101),Z3645⟩,⟨(R Z617 u92 92),(R Z1654 u92 92),Z2485,(R (R Z3965 u15 15) u79 79)⟩,⟨Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z989⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1239 57),Z2170,Z3428⟩,⟨Z455,(R u78 Z1532 78),Z2356,Z3745⟩,⟨Z794,(R u114 Z1757 114),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z4034⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1960 37),(R u121 Z3150 121),(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z150,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2252,Z3505⟩,⟨Z505,Z1558,Z2382,Z3813⟩,⟨(R Z828 u79 79),(R u115 Z1810 115),(R (R (R Z2829 u51 51) u53 53) u56 56),Z4068⟩,⟨(R u85 Z1104 85),Z2020,Z3227,(R u85 Z1104 85)⟩⟩,⟨⟨Z181,(R (R Z1389 u92 92) u123 123),Z2269,Z3604⟩,⟨Z547,Z1597,Z2425,Z3906⟩,⟨Z941,Z1846,(R u120 (R Z2906 u116 116) 120),Z4132⟩,⟨(R Z1154 u151 151),(R u120 Z2054 120),Z3294,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1215 120),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3320⟩,⟨Z404,Z1504,Z2325,Z3663⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1658 u92 92),(R u114 Z2586 114),(R (R Z3971 u15 15) u79 79)⟩,⟨Z996,(R u37 Z1908 37),Z3105,Z996⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3469⟩,⟨(R u78 Z491 78),(R u78 Z1538 78),(R u78 Z2362 78),Z3752⟩,⟨(R (R Z798 u14 14) u15 15),Z1770,(R (R (R Z2776 u50 50) u53 53) u56 56),Z4040⟩,⟨(R u21 Z1050 21),(R u37 Z1972 37),Z3178,(R u21 Z1050 21)⟩⟩,⟨⟨Z156,(R (R Z1337 u92 92) u122 122),Z2256,Z3521⟩,⟨Z520,Z1571,Z2388,Z3821⟩,⟨(R (R Z906 u17 17) u50 50),Z1819,(R u120 Z2840 120),Z4077⟩,⟨(R u85 Z1109 85),(R Z2034 u56 56),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩,⟨⟨Z185,(R Z1393 u123 123),Z2273,Z3610⟩,⟨(R Z560 u79 79),(R Z1604 u79 79),Z2437,Z3923⟩,⟨(R (R Z960 u17 17) u51 51),(R Z1865 u116 116),(R u120 (R Z2910 u116 116) 120),(R (R Z960 u17 17) u51 51)⟩,⟨(R u85 Z1159 85),(R u57 Z2070 57),(R u120 Z3298 120),(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1171 85),(R u121 Z2093 121),Z3303⟩,⟨(R u78 Z284 78),(R u21 Z1461 21),(R u37 Z2281 37),Z3633⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1620,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3930⟩,⟨Z970,(R Z1870 u116 116),(R u57 Z2928 57),Z970⟩⟩,⟨⟨(R u65 Z67 65),Z1222,Z2154,Z3326⟩,⟨(R (R Z429 u10 10) u137 137),Z1518,Z2340,Z3689⟩,⟨(R u78 Z718 78),(R (R Z1737 u33 33) u50 50),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4017⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1934 101),(R u57 Z3118 57),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1274 121),(R Z2217 u123 123),Z3489⟩,⟨(R u78 Z498 78),(R u78 Z1543 78),Z2369,Z3773⟩,⟨(R u78 Z816 78),(R u115 Z1797 115),(R u120 Z2794 120),Z4053⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z3186,(R u21 Z1077 21)⟩⟩,⟨⟨Z161,Z1353,Z2261,Z3546⟩,⟨(R Z533 u15 15),(R Z1579 u15 15),(R Z2406 u15 15),Z3866⟩,⟨Z923,Z1834,(R u120 Z2888 120),Z4113⟩,⟨(R u21 Z1131 21),Z2046,(R Z3259 u123 123),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1188,(R u121 Z2106 121),(R u120 Z3307 120)⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1487 85),(R u101 Z2304 101),Z3641⟩,⟨(R Z614 u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2482,Z3939⟩,⟨(R u115 Z981 115),(R u101 Z1889 101),(R u121 Z2944 121),(R u115 Z981 115)⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1226 120),(R Z2167 u122 122),Z3372⟩,⟨(R u65 Z443 65),Z1527,(R Z2351 u14 14),Z3703⟩,⟨(R u78 Z722 78),Z1753,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z4025⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1941 101),(R u121 Z3138 121),(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z130 65),Z1293,(R Z2222 u123 123),Z3498⟩,⟨(R u78 Z502 78),Z1553,(R u78 Z2373 78),Z3795⟩,⟨Z820,(R u115 Z1801 115),(R u114 Z2798 114),Z4063⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),(R Z3209 u122 122),(R u21 Z1083 21)⟩⟩,⟨⟨Z176,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2265,Z3598⟩,⟨Z541,Z1586,Z2414,Z3895⟩,⟨(R u114 Z929 114),(R (R Z1843 u44 44) u164 164),(R u120 Z2899 120),Z4123⟩,⟨(R u21 Z1142 21),Z2050,Z3291,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1204 u56 56),Z2122,Z3317⟩,⟨Z401,Z1496,(R u101 Z2316 101),Z3649⟩,⟨Z618,(R Z1655 u92 92),Z2486,(R (R Z3966 u15 15) u79 79)⟩,⟨Z990,Z1905,(R (R (R Z3101 u92 92) u122 122) u123 123),Z990⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2185,Z3430⟩,⟨(R u78 Z486 78),Z1533,Z2358,Z3746⟩,⟨Z795,(R u114 Z1758 114),Z2667,Z4035⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1961 37),(R Z3155 u117 117),(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z151,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2253,Z3506⟩,⟨Z512,Z1560,Z2383,Z3816⟩,⟨Z883,(R u115 Z1811 115),(R u120 (R u115 Z2837 115) 120),Z4069⟩,⟨(R u85 Z1106 85),Z2022,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1106 85)⟩⟩,⟨⟨Z182,(R (R Z1390 u92 92) u123 123),Z2270,Z3606⟩,⟨Z548,(R Z1600 u79 79),(R Z2430 u79 79),Z3916⟩,⟨Z942,Z1849,(R u120 (R Z2907 u116 116) 120),Z4139⟩,⟨(R u85 Z1156 85),(R u120 Z2056 120),(R u120 Z3295 120),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1216,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3321⟩,⟨Z405,Z1507,Z2329,Z3665⟩,⟨(R u78 Z698 78),Z1712,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),(R (R Z3972 u15 15) u79 79)⟩,⟨Z1001,(R u37 Z1910 37),(R u57 Z3106 57),Z1001⟩⟩,⟨⟨(R u1 Z104 1),(R Z1256 u17 17),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3470⟩,⟨(R u78 Z492 78),Z1539,(R u78 Z2365 78),Z3756⟩,⟨(R (R Z799 u14 14) u15 15),Z1774,(R u120 (R u114 Z2790 114) 120),Z4041⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1973 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z157,(R (R Z1338 u92 92) u122 122),Z2257,Z3522⟩,⟨Z521,(R Z1574 u15 15),Z2390,Z3823⟩,⟨(R (R Z908 u17 17) u50 50),Z1821,(R u120 Z2841 120),Z4078⟩,⟨(R u85 Z1111 85),(R Z2035 u56 56),Z3246,(R u85 Z1111 85)⟩⟩,⟨⟨Z187,(R u21 Z1449 21),Z2274,Z3611⟩,⟨Z565,(R Z1605 u79 79),Z2439,Z3924⟩,⟨(R (R Z962 u17 17) u51 51),Z1866,(R u120 (R Z2911 u116 116) 120),(R (R Z962 u17 17) u51 51)⟩,⟨(R u85 Z1166 85),(R u57 Z2074 57),(R u120 Z3299 120),(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
