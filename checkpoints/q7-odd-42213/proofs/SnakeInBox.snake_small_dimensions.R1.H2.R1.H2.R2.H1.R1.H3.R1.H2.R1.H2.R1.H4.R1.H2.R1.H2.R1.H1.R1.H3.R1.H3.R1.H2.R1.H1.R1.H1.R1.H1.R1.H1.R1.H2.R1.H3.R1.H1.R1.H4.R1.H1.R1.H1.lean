import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2596745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335403) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 132506252353681) (lf 8523833435)) (node (node (lf 13758734477) (lf 2031683) (lf 13758734477) (lf 13758734477)) (lf 3959857203) (lf 6376087579) (lf 3473689)) (node (lf 118207768879251) (lf 9298023808194401697964) (lf 53332689952801) (lf 3293515)) (node (lf 15100813465) (lf 1679555) (lf 15906480301) (lf 3416479))) (node (node (node (lf 2483200005) (lf 11275124776) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 14430134419) (lf 1711436585126035516)) (node (node (lf 7674566190327676371080) (lf 117661971955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846776247694688404) (lf 12839492372788973043788) (lf 3408169)) (node (lf 14563877015) (lf 12953559201) (lf 13060772241828601151522) (lf 3391835)) (node (lf 811043) (lf 14832771277) (lf 1144046262788374734) (lf 12886081552))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 1540282755446358038) (lf 1148555360443547838)) (node (node (lf 46730922074131) (lf 139652339056726) (lf 46730922074131) (lf 46730922074131)) (lf 16711491737) (lf 16980353229) (lf 3391797)) (node (lf 12684845197) (lf 14295867589) (lf 1908841) (lf 3359079)) (node (lf 3154452519) (lf 7449862223) (lf 1085498367919390896) (lf 12886147096))) (node (node (node (lf 40133852274697) (lf 16913006716) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783057) (lf 136904298930391) (lf 3514795)) (node (node (lf 117108257235077) (lf 2031723) (lf 117108257235077) (lf 117108257235077)) (lf 1423205656064114732) (lf 140202833862871) (lf 3178821)) (node (lf 12819030159) (lf 118211393151111) (lf 1958123) (lf 3408241)) (node (lf 10920940892388331929608) (lf 62127843434569) (lf 2056371) (lf 12080021539)))) (node (node (node (node (lf 1335429) (lf 2031651) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 1080987069898670224) (lf 16980598971)) (node (node (lf 11745239183) (lf 17046683715) (lf 11745239183) (lf 11745239183)) (lf 12550840499) (lf 14967070875) (lf 3277083)) (node (lf 14429642899) (lf 1432213954964701230) (lf 1585320401457250336) (lf 3375445)) (node (lf 10805780625) (lf 1794255) (lf 62129856897103) (lf 3539325))) (node (node (node (lf 11074084997) (lf 16644374568) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 1531274456545771540) (lf 1139548160517701820)) (node (node (lf 1543675923) (lf 15772319828) (lf 1543675923) (lf 1543675923)) (lf 170428463464470) (lf 139103053766869) (lf 3522857)) (node (lf 14563877001) (lf 581699) (lf 129757943185572) (lf 3342685)) (node (lf 1351717) (lf 15906480325) (lf 62129856946257) (lf 116557896908816))) (node (node (node (lf 11208351879) (lf 139650057355316) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 122610110881943) (lf 3162371)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 136352328122520) (lf 69825498701915) (lf 3522869)) (node (lf 14832279693) (lf 954875284410613892) (lf 62129453998121) (lf 3506535)) (node (lf 56627600613383) (lf 14966989007) (lf 1007699) (lf 116558433779736))) (node (node (node (lf 84122371432583) (lf 14227767363) (lf 84122371432583) (lf 84122371432583)) (lf 97318390276241) (lf 123709622493337) (lf 3440913)) (node (node (lf 117110136283269) (lf 17046683755) (lf 117110136283269) (lf 117110136283269)) (lf 12685107381) (lf 17114603743) (lf 3227975)) (node (lf 999903581619568782) (lf 44535120453701) (lf 68727060930637) (lf 3506545)) (node (lf 8560081976655523119240) (lf 62127843418185) (lf 1126035161941164210) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 6107603027) (lf 2072701)) (node (node (lf 13892968591) (lf 15033172040) (lf 13892968591) (lf 13892968591)) (lf 33538661834773) (lf 68725987057755) (lf 3244321)) (node (lf 18143619768341) (lf 140200686117039) (lf 123709890961617) (lf 3490133)) (node (lf 15100813457) (lf 1053962173398220994) (lf 69826438291535) (lf 3441023))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 990910679573217428) (lf 69826438225983)) (node (node (lf 82814444134824463330082835) (lf 139652204838996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953493673) (lf 139103322218709) (lf 3260715)) (node (lf 155037179535378) (lf 1630403) (lf 57731273482279) (lf 3408225)) (node (lf 10773132750418740527108) (lf 8707854109071898083468) (lf 111225344864161882050265136) (lf 131951059927056))) (node (node (node (lf 1122313) (lf 14228652116) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 8191327264458147414166) (lf 3252619)) (node (node (lf 10182981059645083369476) (lf 876646) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3473719)) (node (lf 990895282853200020) (lf 43435608825863) (lf 136905372803241) (lf 3309933)) (node (lf 96218610196615) (lf 16040714439) (lf 679987) (lf 10201423896))) (node (node (node (lf 756683911430455428) (lf 15033172035) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030833297) (lf 1008925627905638552) (lf 3391763)) (node (node (lf 47830433718291) (lf 139654083887216) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472885) (lf 140202699579599) (lf 3424585)) (node (lf 158331889188880) (lf 12101424440460528091144) (lf 13429788191944845393964) (lf 3506547)) (node (lf 1433773) (lf 62127843385361) (lf 16712130793) (lf 14227767331)))) (node (node (node (node (lf 1089541) (lf 11274879016) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 14430150867) (lf 1711436586065690716)) (node (node (lf 82209907429036952849072136) (lf 16107044936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1387137825643986964) (lf 68725987057741) (lf 3227941)) (node (lf 1261025489527685140) (lf 1144019871287689390) (lf 1013431976714698912) (lf 3424599)) (node (lf 123708011454609) (lf 6241755205) (lf 140203907735759) (lf 83572547584016))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 1761367) (lf 1720444884026638398)) (node (node (lf 12013723795) (lf 15772336214) (lf 12013723795) (lf 12013723795)) (lf 16711590041) (lf 16980386013) (lf 3178801)) (node (lf 1794203) (lf 46734412161093) (lf 13208364209916567371846) (lf 3514795)) (node (lf 11611185285) (lf 7449747535) (lf 132507192107185) (lf 10200834072))) (node (node (node (lf 22541666164741) (lf 1572971) (lf 22541666164741) (lf 22541666164741)) (lf 11216124826914795126800) (lf 9076798001593970114710) (lf 3350935)) (node (node (lf 14295408787) (lf 16912449638) (lf 14295408787) (lf 14295408787)) (lf 1548349) (lf 123710025195735) (lf 3178813)) (node (lf 12819062935) (lf 56630687948871) (lf 909419) (lf 3285391)) (node (lf 26940786663433) (lf 16040714383) (lf 2023635) (lf 138548666662936))) (node (node (node (lf 11611021453) (lf 1925187) (lf 11611021453) (lf 11611021453)) (lf 132504104607889) (lf 6376104027) (lf 3211543)) (node (lf 5838659603) (lf 12685058221) (lf 9371954918371161194702) (lf 3162443)) (node (lf 1581217) (lf 12101532530700077006856) (lf 139104396091597) (lf 3187075)) (node (lf 1433763) (lf 132505178595473) (lf 2056315) (lf 15033172003))))) (node (node (node (node (node (lf 155653) (lf 1925283) (lf 155653) (lf 155653)) (lf 1417261) (lf 1080987069898670284) (lf 8523833403)) (node (node (lf 918828891648401540) (lf 2031811) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 104576584825608357357961242) (lf 3490073)) (node (lf 10268893319) (lf 1564735) (lf 1585320401457348688) (lf 3342667)) (node (lf 12953329809) (lf 1794253) (lf 9298240007368015970476) (lf 3441021))) (node (node (node (lf 4630683653) (lf 11275165736) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 1744981) (lf 139105000063196)) (node (node (lf 7674638256168252850316) (lf 123159530176596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228276247) (lf 123709890978005) (lf 3424553)) (node (lf 10268876937) (lf 869299194305052832) (lf 15906709701) (lf 3440987)) (node (lf 1351843) (lf 15906513101) (lf 1080995317913600174) (lf 9664225296))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (lf 12819226767) (lf 1540278906820018198) (lf 1148555359906676926)) (node (node (lf 46732801122323) (lf 15033221216) (lf 46732801122323) (lf 46732801122323)) (lf 105565197238424) (lf 9298167940976811344076) (lf 3424565)) (node (lf 14832328845) (lf 117111747289221) (lf 62129454243913) (lf 3408231)) (node (lf 56628003282983) (lf 7449731087) (lf 1085498367650955440) (lf 10201096216))) (node (node (node (lf 40134926016521) (lf 17047224446) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607919) (lf 123709622509721) (lf 3547567)) (node (node (lf 12147925125) (lf 2031851) (lf 12147925125) (lf 12147925125)) (lf 1423205656064065580) (lf 15101321431) (lf 3227973)) (node (lf 855771900466610318) (lf 963883583311200390) (lf 1925347) (lf 3441009)) (node (lf 10920940892388331913224) (lf 62128917192783) (lf 1859795) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 2031779) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 1080987069898653840) (lf 17114816731)) (node (node (lf 13892722831) (lf 17047249022) (lf 13892722831) (lf 13892722831)) (lf 12148170899) (lf 9224371956933029675162) (lf 3293467)) (node (lf 14429642887) (lf 12953575611) (lf 1585320401323032608) (lf 3391829)) (node (lf 12953329817) (lf 1925327) (lf 62129856897071) (lf 3359103))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 1531270608053633044) (lf 139104060407996)) (node (node (lf 1812111379) (lf 131955623329876) (lf 1812111379) (lf 1812111379)) (lf 170427658059798) (lf 14832853205) (lf 3162411)) (node (lf 7969714099905612644488) (lf 680003) (lf 127558517031076) (lf 3211615)) (node (lf 29140078370853) (lf 13758931085) (lf 62129722499121) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 1572931) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 119311441649815) (lf 3187075)) (node (node (lf 46732801122309) (lf 16644833376) (lf 46732801122309) (lf 46732801122309)) (lf 4228358203) (lf 53332690001999) (lf 3359031)) (node (lf 14832607373) (lf 1630279) (lf 16712081641) (lf 3539303)) (node (lf 6912598055) (lf 16040730831) (lf 1007667) (lf 117657945423896))) (node (node (node (lf 92918464454791) (lf 14228676692) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833321) (lf 136903762026649) (lf 3457297)) (node (node (lf 7822230218758660702340) (lf 17047576702) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 139100906021045) (lf 140202699612375) (lf 3342663)) (node (lf 999903581619536014) (lf 40136939708425) (lf 68727060930605) (lf 3539313)) (node (lf 876589) (lf 62128917192781) (lf 17114800375) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 12886278184) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 5704933395) (lf 68727732019261)) (node (node (lf 927837190414786694) (lf 835656) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 68725718605909) (lf 3293473)) (node (lf 13745439023113) (lf 17114341567) (lf 1013431976714764496) (lf 3539285)) (node (lf 15101075617) (lf 1679437) (lf 69826438291503) (lf 3473791))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 972894631594852500) (lf 1720444884832075870)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 12953493657) (lf 15101305045) (lf 3309867)) (node (lf 155037179789339) (lf 1728707) (lf 57731273252903) (lf 3440993)) (node (lf 11611218085) (lf 1695823) (lf 13577312605488510795824) (lf 16644177936))) (node (node (node (lf 22541666164743) (lf 14362869846) (lf 22541666164743) (lf 22541666164743)) (lf 62125695672361) (lf 9076798002144061571222) (lf 3260675)) (node (node (lf 10268876947) (lf 1925222) (lf 10268876947) (lf 10268876947)) (lf 12819341499) (lf 69825364418639) (lf 3506487)) (node (lf 990895282853200012) (lf 56630687899719) (lf 136355549880488) (lf 3342701)) (node (lf 1384489) (lf 13893165199) (lf 1666398938913718322) (lf 15771828248))) (node (node (node (lf 756688309476966532) (lf 15033983072) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751733905) (lf 1117012018962530456) (lf 3178773)) (node (node (lf 1677910023) (lf 16913465468) (lf 1677910023) (lf 1677910023)) (lf 12953559213) (lf 14967038159) (lf 3457353)) (node (lf 158336117121040) (lf 99135754491495030974873608) (lf 16980517101) (lf 3539315)) (node (lf 1417379) (lf 62128917192721) (lf 16712130777) (lf 14228414548)))) (node (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 14698586323) (lf 1711436586065690684)) (node (node (lf 82209907429036952849055752) (lf 2031688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11363464594523139899412) (lf 68725718556749) (lf 3309861)) (node (lf 1261021641035644936) (lf 12953575613) (lf 1013431976446263456) (lf 3473751)) (node (lf 303139) (lf 7315497029) (lf 140203907735727) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 11879702671) (lf 52232641470535) (lf 14093884496544365527102)) (node (node (lf 7748434236364146507923) (lf 131955757547606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953395353) (lf 139103053717709) (lf 3211569)) (node (lf 14832378011) (lf 46734143692805) (lf 13208364209916567371814) (lf 3539297)) (node (lf 12148056197) (lf 6375989319) (lf 132507057856721) (lf 10939990040))) (node (node (node (lf 40133852209157) (lf 1925312) (lf 40133852209157) (lf 40133852209157)) (lf 106114751783081) (lf 123709622509781) (lf 3416479)) (node (node (lf 117110136283283) (lf 17046683750) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860085) (lf 140202833862875) (lf 3309885)) (node (lf 14966546583) (lf 56630687883271) (lf 876643) (lf 3309935)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 2023603) (lf 139648178307096))) (node (node (node (lf 13758505101) (lf 1597547) (lf 13758505101) (lf 13758505101)) (lf 8855234388183685070992) (lf 8255152219) (lf 3375385)) (node (lf 5838659591) (lf 139100905971885) (lf 1843297) (lf 3195211)) (node (lf 1843361) (lf 876623) (lf 139104396091565) (lf 3219847)) (node (lf 1532079) (lf 132506252353741) (lf 8523849851) (lf 15033720928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 1008921229322190992) (lf 17114833147)) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (lf 483379) (lf 14967087323) (lf 3522841)) (node (lf 14429659287) (lf 8523341883) (lf 12986944728738600452128) (lf 3359055)) (node (lf 15100813457) (lf 1925325) (lf 1957999) (lf 3473789))) (node (node (node (lf 4630814725) (lf 15771959336) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 51132995510293) (lf 139105000063164)) (node (node (lf 7674638256168252850312) (lf 14227914836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228177943) (lf 139103322218715) (lf 3457321)) (node (lf 14563877013) (lf 1597507) (lf 15906414757) (lf 3178845)) (node (lf 1466531) (lf 14027432077) (lf 1144045712696787118) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 16644472884) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 1540282755446259734) (lf 1148553160883421374)) (node (node (lf 29138736029701) (lf 15033262176) (lf 29138736029701) (lf 29138736029701)) (lf 136352328220840) (lf 1826911) (lf 3473717)) (node (lf 14832607387) (lf 13758931077) (lf 62129454243881) (lf 3424615)) (node (lf 2751782919) (lf 100949364644900102929432590) (lf 1085497268139327664) (lf 13087473688))) (node (node (node (lf 40134926082057) (lf 589891) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849681) (lf 136903762043033) (lf 3383707)) (node (node (lf 14295408773) (lf 16912449643) (lf 14295408773) (lf 14295408773)) (lf 12953559227) (lf 140202833862863) (lf 3260741)) (node (lf 999887088542466190) (lf 113263053914246) (lf 2056427) (lf 3457393)) (node (lf 11342749833) (lf 53331750412305) (lf 1859763) (lf 1572899)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 1728595) (lf 17114816699)) (node (node (lf 11745222791) (lf 14227767368) (lf 11745222791) (lf 11745222791)) (lf 837768498751226002) (lf 1810525) (lf 3326235)) (node (lf 963853893275631750) (lf 140200686117051) (lf 123710025212121) (lf 3424597)) (node (lf 15100813465) (lf 1794243) (lf 69826572574799) (lf 3383707))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 3154436111) (lf 1531274456545656852) (lf 2089087)) (node (node (lf 1812127763) (lf 16644735060) (lf 1812127763) (lf 1812127763)) (lf 170428463366166) (lf 16980353243) (lf 3195179)) (node (lf 1269787) (lf 811075) (lf 129757540286628) (lf 3318163)) (node (lf 29139809902597) (lf 15906611405) (lf 13577312605488510992464) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 1597632) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 122609976533143) (lf 3195139)) (node (node (lf 10182836929063844724740) (lf 138553498501216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 4094124083) (lf 69825498701911) (lf 3408183)) (node (lf 846764701211852940) (lf 47834058006599) (lf 16175145129) (lf 3178861)) (node (lf 6912532487) (lf 14027448463) (lf 811091) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 14362001475) (lf 84122371432581) (lf 84122371432581)) (lf 106114751766673) (lf 136904298930329) (lf 3490065)) (node (node (lf 1237015) (lf 16644964464) (lf 1237015) (lf 1237015)) (lf 16980091067) (lf 14967070935) (lf 3375433)) (node (lf 1318945) (lf 57729259970569) (lf 68726792233005) (lf 3359091)) (node (lf 483375) (lf 62128917192777) (lf 16712130775) (lf 589859)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 6107619411) (lf 68727731888189)) (node (node (lf 1187857) (lf 876616) (lf 1187857) (lf 1187857)) (lf 1387141674136125476) (lf 53332555767885) (lf 3326241)) (node (lf 18143619768329) (lf 17114325179) (lf 8302034753247350751392) (lf 3359063)) (node (lf 123705863905425) (lf 6241787981) (lf 110620845065368920025317422) (lf 3506559))) (node (node (node (lf 13221798021) (lf 12080185396) (lf 13221798021) (lf 13221798021)) (lf 91277957943850287122137102) (lf 990909030104334484) (lf 1720444884832075838)) (node (node (lf 10403094675) (lf 14362132566) (lf 10403094675) (lf 10403094675)) (lf 16711688373) (lf 139103322218701) (lf 3326251)) (node (lf 1269907) (lf 1859779) (lf 61029808365607) (lf 3473761)) (node (lf 11342749829) (lf 5436465223) (lf 13577312605488242360368) (lf 138548129792016))) (node (node (node (lf 40133852209159) (lf 15033958496) (lf 40133852209159) (lf 40133852209159)) (lf 62125695639569) (lf 9076770979996205891734) (lf 3293443)) (node (node (lf 117108257235091) (lf 16107044966) (lf 117108257235091) (lf 117108257235091)) (lf 12819325083) (lf 12913153249393756520526) (lf 3522871)) (node (lf 990895282853150860) (lf 47833655336967) (lf 1925227) (lf 3211631)) (node (lf 22542605918217) (lf 16040845519) (lf 2056439) (lf 131951596797976))) (node (node (node (lf 1155085) (lf 835651) (lf 1155085) (lf 1155085)) (lf 132504104607913) (lf 1117015867454554264) (lf 3227925)) (node (node (lf 47830433718279) (lf 17047683198) (lf 47830433718279) (lf 47830433718279)) (lf 139101174472877) (lf 17114587351) (lf 3490121)) (node (lf 1319065) (lf 12101532526851584983048) (lf 16175177933) (lf 3252619)) (node (lf 1532077) (lf 132506252353743) (lf 16712016089) (lf 14362001443)))) (node (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 14295916691) (lf 1711436586065559612)) (node (node (lf 97316511015053) (lf 16912449608) (lf 97316511015053) (lf 97316511015053)) (lf 1387141674136010772) (lf 12839366271999406669900) (lf 3309863)) (node (lf 1261025489527685128) (lf 12953575601) (lf 1013430876934635680) (lf 3490135)) (node (lf 319523) (lf 7315628109) (lf 132507191861423) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 12080431156) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 52232641372183) (lf 1148555360443678942)) (node (node (lf 1220629) (lf 16644751446) (lf 1220629) (lf 1220629)) (lf 16711688361) (lf 14832804045) (lf 3309873)) (node (lf 12684845205) (lf 11953832472922519257092) (lf 13208337187768711561254) (lf 3228003)) (node (lf 6641602578041397330052) (lf 7449731143) (lf 1085498367919587536) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 16107700336) (lf 40134925950981) (lf 40134925950981)) (lf 97318524493969) (lf 136903762043093) (lf 3449251)) (node (node (lf 10268876933) (lf 16107044971) (lf 10268876933) (lf 10268876933)) (lf 68723570810925) (lf 15101321435) (lf 3277119)) (node (lf 12819062927) (lf 98531217785703672605851654) (lf 1007723) (lf 3342703)) (node (lf 10920940892388331929636) (lf 1712209) (lf 2056419) (lf 11274616867))) (node (node (node (lf 11610988677) (lf 16107044931) (lf 11610988677) (lf 11610988677)) (lf 1466419) (lf 6241869851) (lf 3408153)) (node (lf 10256777027746147745798) (lf 16980091061) (lf 53332690051153) (lf 3244363)) (node (lf 10805780625) (lf 12175328519692063703106) (lf 16980484301) (lf 3375485)) (node (lf 1532067) (lf 123709085556881) (lf 8389615707) (lf 835619))))) (node (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 1080978823360118928) (lf 16980599003)) (node (node (lf 113809185431687) (lf 16913031292) (lf 113809185431687) (lf 113809185431687)) (lf 417811) (lf 14832853147) (lf 3244315)) (node (lf 118207768879239) (lf 8523341871) (lf 1585320401457348640) (lf 3457359)) (node (lf 15101075617) (lf 1695939) (lf 69826572574823) (lf 3506557))) (node (node (node (lf 10000343173) (lf 131952670539816) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 1531274456545771588) (lf 139104999932092)) (node (node (lf 7674638256168252833928) (lf 14227955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 170428463464486) (lf 15101305051) (lf 3506473)) (node (lf 14563942553) (lf 565315) (lf 129757943185604) (lf 3277149)) (node (lf 1859747) (lf 14832738501) (lf 1974385) (lf 9664266256))) (node (node (node (lf 10134610055) (lf 138550545711156) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 12617996332616565440534) (lf 9408965512754617893054)) (node (node (lf 46730922074117) (lf 15772418144) (lf 46730922074117) (lf 46730922074117)) (lf 136351522816152) (lf 53332690034775) (lf 3506485)) (node (lf 12684894357) (lf 14295801989) (lf 57731273269289) (lf 3457383)) (node (lf 6912548903) (lf 14027448519) (lf 1007715) (lf 10201137176))) (node (node (node (lf 79791760533807327459983364) (lf 1597512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751766697) (lf 136904298930389) (lf 3178761)) (node (node (lf 14295670933) (lf 16913358972) (lf 14295670933) (lf 14295670933)) (lf 139101174472891) (lf 15101321423) (lf 3342661)) (node (lf 999903581619568790) (lf 117661100425350) (lf 1941613) (lf 3482023)) (node (lf 15637749897) (lf 53331750395977) (lf 1728691) (lf 1573027)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 5839167571) (lf 9372081034554964132026)) (node (node (lf 13892706439) (lf 14362001480) (lf 13892706439) (lf 13892706439)) (lf 1482805) (lf 53332555817045) (lf 3211553)) (node (lf 1253401) (lf 12953575599) (lf 123710025179345) (lf 3473749)) (node (lf 12953329809) (lf 1925339) (lf 69826572574767) (lf 3408255))) (node (node (node (lf 13221601413) (lf 12886376500) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 990910679573217476) (lf 69827243532351)) (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 1396149972701069334) (lf 123709890928845) (lf 3244331)) (node (lf 155035032051730) (lf 1614019) (lf 129757942939812) (lf 3375457)) (node (lf 10773096719422698307588) (lf 15906480269) (lf 13577312605488510992432) (lf 9664512016))) (node (node (node (lf 7305658333200028598407) (lf 1572936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 9076798002144061571270) (lf 3227907)) (node (node (lf 10182981044251920580612) (lf 139653010145376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8254906427) (lf 69825498701903) (lf 3424567)) (node (lf 990879889287708812) (lf 56630151028807) (lf 16712016041) (lf 3244397)) (node (lf 88859811084653856798556166) (lf 14966972615) (lf 811059) (lf 10201382936))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 1117015867454570708) (lf 3358995)) (node (node (lf 1677910035) (lf 138554572243056) (lf 1677910035) (lf 1677910035)) (lf 12953559221) (lf 17114587355) (lf 3408201)) (node (lf 53328528744465) (lf 12101532530700077023300) (lf 13429734148749316948012) (lf 3391859)) (node (lf 10994736881380318609442) (lf 53331750363153) (lf 17114783959) (lf 1335368)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 5839151123) (lf 68726792364093)) (node (node (lf 26939175854089) (lf 1925192) (lf 26939175854089) (lf 26939175854089)) (lf 1387141674136125460) (lf 68725987057749) (lf 3178789)) (node (lf 18143619751945) (lf 17114325167) (lf 1013431976714764448) (lf 3408215)) (node (lf 123708011454617) (lf 7315529805) (lf 110621361578709332567638062) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 990910679573102740) (lf 1720444884831944766)) (node (node (lf 10403111059) (lf 14362173526) (lf 10403111059) (lf 10403111059)) (lf 16711590057) (lf 15101305037) (lf 3457327)) (node (lf 1532059) (lf 1613893) (lf 61029808136231) (lf 3490145)) (node (lf 12148121765) (lf 6376005711) (lf 13577312604388730732592) (lf 139647641436176))) (node (node (node (lf 40134925950983) (lf 1572966) (lf 40134925950983) (lf 40134925950983)) (lf 11215841098488869093392) (lf 9076798002144061472918) (lf 3326211)) (node (node (lf 12147925139) (lf 2031718) (lf 12147925139) (lf 12147925139)) (lf 9224227824150620029082) (lf 12913288357932669026382) (lf 3391803)) (node (lf 10403111055) (lf 56629748359175) (lf 893035) (lf 3244399)) (node (lf 57727112241189) (lf 14966972559) (lf 2023651) (lf 16644243480))) (node (node (node (lf 9731940485) (lf 1597542) (lf 9731940485) (lf 9731940485)) (lf 132503030800529) (lf 1794139) (lf 3277077)) (node (node (lf 5838675991) (lf 139654889193596) (lf 5838675991) (lf 5838675991)) (lf 16980123837) (lf 17114587343) (lf 3539273)) (node (lf 1319057) (lf 12101532530700077023240) (lf 16175177901) (lf 3449251)) (node (lf 1925293) (lf 123709085573265) (lf 136905708339416) (lf 14362632278)))) (node (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 14698602707) (lf 14020088513050138345532)) (node (node (lf 6493974569610265067656) (lf 17046683720) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058213) (lf 12839492374438441861196) (lf 3375401)) (node (lf 1261025489527668744) (lf 12953575585) (lf 1859683) (lf 3539287)) (node (lf 417827) (lf 14027432133) (lf 140203773255855) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 12080472116) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 1540282755446358086) (lf 1148555360443678910)) (node (node (lf 29138736029715) (lf 138552827412566) (lf 29138736029715) (lf 29138736029715)) (lf 16711688345) (lf 16980353237) (lf 3375413)) (node (lf 14832328853) (lf 11953868503918561476612) (lf 13208364209916567142438) (lf 3342691)) (node (lf 1368103) (lf 5302181903) (lf 1085498367919587504) (lf 98966247473176))) (node (node (node (lf 22541666230281) (lf 2031808) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 119311441764505) (lf 3482023)) (node (node (lf 14295441557) (lf 16108052592) (lf 14295441557) (lf 14295441557)) (lf 1423171021246464044) (lf 123710025162959) (lf 3350935)) (node (lf 14966841499) (lf 98531217821735768159698950) (lf 1941739) (lf 3375473)) (node (lf 10920940888539839889416) (lf 53331750412361) (lf 2056403) (lf 11275624488))) (node (node (node (lf 13758472325) (lf 16107724912) (lf 13758472325) (lf 13758472325)) (lf 434227) (lf 6376087635) (lf 3424537)) (node (lf 10268893331) (lf 16980091053) (lf 53332690051105) (lf 3260747)) (node (lf 12953329817) (lf 1695949) (lf 16980484269) (lf 3391869)) (node (lf 1925307) (lf 132505178579089) (lf 8389615675) (lf 1335398))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10fa47cc353087d 0x18a247dc3590996 0x1ddc39948fd897e 0x141c480c67f11ff) (w 0x32424b81191207 0x241e2fd8636920b 0x532484c40f0881 0x109a485c215042e)) (q (w 0x802486c6190b92 0x18da188c30d0622 0x1c54222490f8b92 0x474488c67b0cca) (w 0x24561d580829227 0x9fc48bc0c9052d 0x17bc278844e9233 0x24763c687149237))) (q (q (w 0x2486222891f8dda 0x1b4c29e85cf0555 0x1c7432f86610e8e 0x151c0e384450e36) (w 0x1e34365465f86a6 0xaa4492c67b1247 0x24a613f8119124f 0x1e043bf492b8192)) (q (w 0x1864497c731125b 0xa9a499c5071263 0x6bc0f783070382 0x192c32886970d5e) (w 0x24d600286490c9e 0x18d249bc0f70231 0x177c31e49398b0e 0x15cc311493b8bb2)))) (q (q (q (w 0x24fe48e867a927b 0x1b4c31b85cb0551 0x1c7432e86610f22 0x174422049418e32) (w 0x188c2ef84309287 0x251e13f82a8928b 0x10a24a4c6050c45 0x17bc229494b881e)) (q (w 0x1e343c5494d820a 0x5a4a8c77d129f 0x115a4a9c0ff0206 0x1d82228c4510bb2) (w 0x16b430c8457925a 0x217c160881292ab 0x211c4a4884892af 0x210c2b9884692b3))) (q (q (w 0x25762ea862292b7 0x257e466818710c1 0x2586185830f0401 0x1f1c44d846b1119) (w 0x226c236889092c7 0x181431349658f8e 0x1c543c6870892cf 0x232c0c3885e92d3)) (q (w 0x25b615f895692d7 0x1bea4b7c59b0491 0xaec41449718ef6 0x255e4ab82bb92da) (w 0x1e2c4b9c78d0e5d 0x10aa4bbc50912eb 0x1db42e9497992d2 0x13a428b476d8cca))))) (q (q (q (q (w 0x1ddc361497b830e 0x25fe189864092fb 0x1d9c38d498189ea 0x248c35f49838e8e) (w 0x261e3c0870a930b 0x153c42f49898e62 0x25cc38a498b9026 0x1cde39c873692e7)) (q (w 0x1ef43e082bd0fad 0x1ddc386498d92ae 0x26462e48632931f 0x18143124993887e) (w 0x265e23e8130932b 0x80207ec67901f9 0x8b4153467984ce 0x5d40b2422d8462))) (q (q (w 0x266613f82988463 0x266e2f585ed1181 0x1d044cec78d0ebd 0x26862b9862a933f) (w 0x1c024d1c7810ec1 0x7bc1be86b30e5a 0xefc1e18992934b 0xf0e1788626877f)) (q (w 0x264e24682d90c4d 0x1ad60f786590d69 0x5aa4d3c4190861 0xbf431349a98626) (w 0x26b630482009357 0x10c24a6c4f51299 0x1e0436049af897e 0x202c44180169363)))) (q (q (q (w 0x13042bc862a9107 0x1c4439c86c69367 0x26de2158299136b 0x26e621689890a15) (w 0x1f624ddc7390e21 0x62c42a49bd892e 0x138c22849bf831a 0x270e3c687409383)) (q (w 0x122a4e2c6010c6d 0x1acc0f749c78c0e 0x1e2e4ce878a8d67 0x26aa4cec4870a2d) (w 0x13a44d449c98972 0x21bc4a949a9830e 0x1e0a4a9c1050fee 0x273630e89cb92fa))) (q (q (w 0x273e1cf83a30a4d 0x1a824e8c341085d 0x13e24e9c6c10f02 0x174414b44f98912) (w 0x274625d89d093ab 0x275e076816d02d5 0x1d524ecc1d31319 0x1d562ca837d12e2)) (q (w 0x1e4438cc7770e31 0x1f024eec43f13b7 0x1ddc37849df856a 0xddc4f1c73313c3) (w 0x18f24f3c50913cb 0x1ddc36749e98c0a 0xa9c4f5c7910d9f 0x18c3cc49ed8c6e)))))) (q (q (q (q (q (w 0x27c63ba864e93df 0x160a4f9c0050d5e 0x27d6293852b0432 0x1a8a17dc2fb0401) (w 0x7744fbc7630eee 0xbae17582fa93f3 0xdf400289f10df9 0x27c6498850285f7)) (q (w 0x142c4fdc92f0c39 0x199436582aa93fb 0x27fe13f82948ccb 0x186a500c7750df9) (w 0x133421f4a0385b2 0x1c2c3c086ee940b 0x282609c848a940f 0x282e09c84ad0915))) (q (q (w 0xa9a506c57d0a51 0xbfc1004a0f84fe 0xb5418c42ed85da 0x1bb216ac16b02ca) (w 0x196432b43199246 0x1e5439b85028caf 0x284648e877c8cb3 0x1b4c509c7390e39)) (q (w 0x192c370833c942b 0x28661be86f9142f 0x17da50dc0b70219 0x277c3df4a1d88e2) (w 0x287e2fd861c93bf 0x1862510c92f0a15 0x10a4386865d0f06 0x289616c83229447)))) (q (q (q (w 0x142a513c40f087d 0x27ec2834a2987da 0x28b622e85f69457 0x8021b1c3cf06c5) (w 0x28541554a2f8c1a 0x3dc13f84451463 0x28d6496867c9467 0x1a9c51bc7390de9)) (q (w 0x1a1633186849473 0xaf44174a3b823e 0x28fe4c78782947b 0x159c19b8619085a) (w 0x10a2520c5290a56 0x1c44521c61d0b92 0x1b1c32e86610f06 0x193c00246618d86))) (q (q (w 0x1c34214464f8ca2 0xa5c3c185d10cba 0xdc2328c6610c3a 0x14ba32ec42d140e) (w 0x25a450246c38352 0xc8a386c40f0852 0x8dc1914711831e 0x240c08f4237847e)) (q (w 0x291609b81669207 0x213a523c05f0239 0x1862524c835056a 0x1d342b74a4b8736) (w 0x29361be86f90c96 0x1a8a527c0bd0859 0x198c35446a391fe 0x1b5633186d48d53))))) (q (q (q (q (w 0x15241bb48ff854e 0x294e0328a5187da 0x266252ac13702a5 0x198c3644a578192) (w 0x1b264f981ee8cc7 0x142a4f9c5670c31 0x198414b4a5993c6 0xfb41b74a5b8b96)) (q (w 0x1abe35781ee94bb 0x186252fc5cf054d 0x1c243be84290b92 0x1bf637e837c94c3) (w 0x298e17c82e90401 0x1dfc21385c90c39 0x1d92532c65b0e16 0x299e39a87658ece))) (q (q (w 0x29a64d585e10541 0x29ae30584ef1411 0x1b0636087810cf9 0x1bca536c0c90531) (w 0x29be34086f38ece 0x1e9a538c0790441 0x552539c3ed07e6 0x1843ce4a7580ee)) (q (w 0x24042854a7780ca 0xcdc2154a79823e 0x261c33e4a7b8a56 0x29fe24a842694fb) (w 0x192e32586490009 0x10a2540c13502cd 0x218232dc65b0e16 0x247435f470b856a)))) (q (q (q (w 0x1a963b386a49507 0x285c3244a858d02 0x24fc2214649800a 0x24de20780f7126e) (w 0x9fc50bca310885 0x15945174a8781ee 0x2a2653e8428945f 0x29b2545c2b51091)) (q (w 0x214a546c19b033e 0x472547c839056a 0x1ddc33f4a9181e6 0x2a4e302863e8cff) (w 0xaaa54ac6c10531 0x12342184a9784fe 0xfb441a4a99817a 0x2a761a3852a9537))) (q (q (w 0x55254fc5d10885 0x4d40a84aa182f2 0x2a9603c80a29547 0x2a9e22289730a11) (w 0x28a537ca6f0239 0xd1c21b4aa984e2 0x2ab6032888e9557 0x20b2557c0ed02d5)) (q (w 0x5aa558c81d099a 0x28ec39d4a1b9436 0x29403d84029477 0xafc4174ab3813e) (w 0x2a9a55bc2b9156b 0x1e343764ab987da 0x2af63c6869e9577 0x10744d746cb8d96))))))) (q (q (q (q (q (q (w 0x49c090816a935f 0x2afe15f8862824f 0x542560c4c5155d 0xafc4304ac38272) (w 0x2b1e36a82ae958b 0x5aa564c05106ed 0x11341b14acb82ea 0xb7430d43638662)) (q (w 0x25cc281444d8ad6 0xdf44b8872a959b 0x24e120809292e3 0x9061578a150885) (w 0xabe3c68715144d 0x1c56319878b0b5d 0x17da50ac58f049e 0x261414b4acf88d6))) (q (q (w 0x2b4614782c2930b 0x2b4e29583a90a51 0x78256ac3c70a29 0x10642194ad793ee) (w 0x28fe51f861c95b3 0x2b6e2e183a30b7d 0x78456eca85023d 0x78256fc0650a92)) (q (w 0x18ea570c54900ca 0x14e2571c5390b8e 0x2b9e2218ae58b9a 0x10a2574c3f106ed) (w 0x161c3194a3f947e 0x18cc3c585b495d7 0x2bbe3bb879095db 0xde2578c07902a9)))) (q (q (q (w 0x13642274af3940e 0x25a42144af5883e 0x17c3d34af79212 0x1ce43a44af980ca) (w 0xb94179820095f7 0x2bf6274864085cb 0x110a57fc54b1085 0x1bd2580c53f1306)) (q (w 0x85c0aa4afb95f6 0x16442c989a4842f 0x2c162e6853c9607 0x16bc583c7770ec5) (w 0x13444d24b098e8a 0xe5c2b58305060e 0x16bc31a8633076e 0x1ddc3af87910b6a))) (q (q (w 0x14fc3a087450f1a 0x2c2e2c385fb038e 0x14ea586c75f0b69 0x25a42214b099612) (w 0x25a620783531296 0x173c39c87490a79 0x171c29c471d8e3a 0x110c38e8240961f)) (q (w 0x1c7657787448483 0x1d1a576c5fb15d9 0x138c28d47478ece 0xfd426f851a95df) (w 0x136425385169623 0x2af655e87409627 0x16dc378cb070de1 0x2c1e03183f106f2))))) (q (q (q (q (w 0xb5a58ac4b90c4d 0x4dc0a84b17826e 0x2c6e2b986249633 0x2c7645585871149) (w 0x2c7e45d83531131 0x1bd639c86f506ed 0x2c8630c84570b6d 0xde2591c02b0a55)) (q (w 0xfc41bc4b25866e 0x2ca61d1851c964f 0x2c8232bc6570009 0x18c1bc4b218bf6) (w 0x2cb63a1853a9657 0xdda597c5850c7d 0xfc42c385b50de2 0x2cc62c385ae8de3))) (q (q (w 0x1dfe3bf89a30b5d 0x1f524d1c02d02a9 0xf6a599c79904aa 0xd4c5804b358116) (w 0x28bc31f4b018b0e 0x1ed412a88ee966f 0x235412a87ae9673 0x1ea412a88aa9677)) (q (w 0x226412a87a6967b 0x1d0455d8374967f 0x2aee38e86388e83 0x10c23a2c7770e89) (w 0xb9c10047778962 0x103c57b4b4185ea 0x2d0e48f837695ef 0x21725a2c02b0865)))) (q (q (q (w 0x188a5a3c7a104aa 0x17ec31a4b498a46 0x19042cd8a2e9697 0xc0c3204b4d8c8a) (w 0x2d3e2e585f90552 0x28061be8a010dc5 0x14b25a8c5691431 0x2d563118b538bba)) (q (w 0x28bc10083150c81 0x190c2ea864496af 0x191601789148c87 0xa32024c0490125) (w 0x15943074093834a 0x16962b085a4851b 0x168a2d0c5610b41 0xcc41b245a38ac2))) (q (q (w 0xd26197834886cb 0x160a1b3c33106cd 0x68c0de45838abe 0x183e2f68a2c837b) (w 0x15ba2b8c5570ae1 0x6740e7456f8aae 0xcfe193833e839f 0xd7a19ec3270679)) (q (w 0xca41ae435f8652 0x165e2ac859686bb 0x14822cac5590b29 0x66c0d745218ab6) (w 0x6c60cd81b0835f 0x2c1a1dfc4d3077d 0x155c5a8491584aa 0x2c062a18b00945b)))))) (q (q (q (q (q (w 0x1bc2581c5591605 0x151458546f18a86 0x24d60cd8934960f 0x1232ac6550009) (w 0x194c002464d8c9a 0x194e33780b0800b 0x7ba058c6710161 0x1ab40f7466f8d56)) (q (w 0x7be35881ee8ce3 0xb4211ac6b70469 0x1be41be42d18dae 0x1ab637d837c8d57) (w 0xdf2358c6ff06f9 0x1c0c1be46b78e02 0x1b5e38283c486fb 0x120a1e2c7070789))) (q (q (w 0x1c8c24146f98e42 0x1bee39e85208907 0x174a290c73f0a41 0x1dcc2e946ff8ede) (w 0x174e3b885d28e03 0x1b5a329c78d0ca5 0x1e0405846d78f1a 0xb463c082d08163)) (q (w 0x1bfa37cc7810df1 0x1d9c33546ff8f02 0x8d63b382348cd7 0x19b21e2c7670789) (w 0x1ce4341466d8e72 0x19be3bc866e8d07 0x1932355c7790d55 0x1dec338464d8ef6)))) (q (q (q (w 0x1ab63bd86ac8ce3 0x1a6233ac7750ce9 0x1dd437146998eea 0x1ba63ba86e88dc7) (w 0x1b9237dc7750df5 0x1d6400246e58eb2 0x7be3ac81ee800b 0x1a2a358c7590d61)) (q (w 0x1cb4349468b8e5a 0x195639686548d27 0x1a3235bc72d0d6d 0x1b7c34a468d8dbe) (w 0xe1e1c380168d2b 0x5a199c333002d 0x21ec00b432f865e 0xc9619280168dbf))) (q (q (w 0x5a198c331002d 0xe0400b4335866a 0xe361c680168703 0x5a381c817002d) (w 0x21ac00b470590ce 0x1c8642680168e0f 0x5a391c887002d 0x21fc00b472d9116)) (q (w 0x1cf643780168e73 0x5a39fc877002d 0x21cc00b47598f8a 0x1dbe41980168ecf) (w 0xe4200bc7a5002d 0x1fac1c84015802a 0x2e00583908ee3 0x1dc2008c0110721))))) (q (q (q (q (w 0x200436f43919006 0xc963f483248dbf 0x148219ac1a70669 0x68437d45218342) (w 0x1bee3ef87028343 0x1c1a381c7ef0e09 0x1f9c39047078fe6 0x1c8e40687228e43)) (q (w 0x1ce2396c80f0e59 0x1fdc39e4739900e 0x1cfe3ff873e8e7b 0x1d9a3acc7bb0eb1) (w 0x1f8c3b747678ff6 0x5e3cd80168edf 0x28b23b8c5491229 0xa043644773864e))) (q (q (w 0x5444147758506 0x1de6471800b0022 0x1e5c3bdc6d50551 0x105c1aa864e8f03) (w 0x20f23c6c441088a 0x24223cdc8430b0e 0x27dc2db47a59282 0x95402f83f303c6)) (q (w 0x8e4121809e8f8b 0x104c20882fa8473 0x1fae1f6837885f7 0x200e08f8a7d0859) (w 0x26b240bca5906f1 0x20ce31586270426 0x1b22328ca5b0ca1 0x1902364c1c30392)))) (q (q (q (w 0x984100484d8c0a 0x3bc327486784da 0x21be26489c490d7 0x21ce1f183eb06f9) (w 0x1152056c0ad0261 0xa2458b48778bbe 0xc8c433860910f7 0x47415281e090ff)) (q (w 0x1614262863c910f 0x13b420f8a0a9117 0x1a143b549158c0e 0x108408480ba935b) (w 0x2ee06b81350516 0x202c47188670f65 0x1aa4342888681af 0x1adc3a885708517))) (q (q (w 0x27161cd842c910f 0x282e07782870551 0x28b624784c90a0d 0x29662f784f51099) (w 0x10a252dc5ef1099 0x1cbc4c3894f121e 0x5aa585c5070e62 0xc4c52d4b51810a)) (q (w 0x1433b4a5b89ea 0x19de0bb87a0800b 0x14f25acc4f5089d 0x3a41924b5b838e) (w 0x39c21840db81b6 0x2d761d6862681d3 0x189c1d684a90ef1 0x1de25afc605132a)))))))) (q (q (q (q (q (q (q (w 0x16c25b0c4f309da 0x543904b63935a 0xaaa5b2c00b0022 0xc4c1914b67838a) (w 0x2dae0858b5096d3 0x142a5b6c079013d 0x3cc4354b6f87d6 0x2dc6032811c90d7)) (q (w 0x142a5b9c3131099 0x1b6416f4b75892e 0xc240f786dc96ef 0xc0c19143098596) (w 0x2de62ae86188dbb 0x18725bdc4f308a1 0x17bc3234b7d8bfe 0x424085888296ff))) (q (q (w 0x89c11486349703 0xcac19384269707 0x2e1e05e811e970b 0xc8a5c4c17916d1) (w 0x19bc35c4b8b92c2 0xc141534b8d84b2 0x173c29e4b8f850a 0x89c11282ac9723)) (q (w 0x2e5611382a69727 0x2da25bcc55716f1 0x140684b978306 0x34627a8862800b) (w 0x47a01fc03f0a79 0x14e25ccc059018e 0xfa1e0c3bb0782 0x13d4320403d807a)))) (q (q (q (w 0x2e6e27a88f6807f 0x23ac3db81831715 0xc0c1534b8b901e 0x2e7e03281de973b) (w 0x193c39380c10941 0x29a2250c6fd0d62 0x156431946b185e2 0x180c31b4ba18aba)) (q (w 0x2e9620c84349747 0x18ca5d3c06506ed 0x2ea626785090772 0x125d5c3df06ed) (w 0xfbc1bc40058152 0x2a460298a90975b 0x10a25d7c02103bd 0xaaa057c0c1015e))) (q (q (w 0x1a940f04bb183aa 0x2ed626284509767 0x2ed25b2c85b16c9 0x16525dac0ed0696) (w 0x133c31b4bb78eae 0x2eee30186349773 0x28a5dec59913d1 0xfe40b281438286)) (q (w 0x42c042801109e6 0x22c1fc80a2977f 0x2d3413783229783 0x16525e1c31302f2) (w 0x15ec110475d8eba 0x4439e4bc580f2 0x2f1e45c80150016 0x11625e4c9e306f1))))) (q (q (q (q (w 0x27942854bcb8832 0x2f360e4853c93cb 0xcdc3428b871749 0x12b43bc4b878e76) (w 0x18243144bcf8982 0x2e045b0845097a3 0x2f561888b4c97a7 0x2cda55ecabd03c1)) (q (w 0x2cde13782630622 0x77a5ebc3130c85 0x9e43884bd9838e 0x2f6e18386b28e23) (w 0x2f76076834b08a1 0x18925efc0770145 0x1b543a54be18c12 0x2f9618b8b4c97c7))) (q (q (w 0x1ada5f3c2f914c6 0x1bf25f4c4cf0992 0x22c25f5c4cf0992 0x11742184bed89ea) (w 0x13d44444bef8832 0x13b42798b6497e3 0x2fd61e3840297e7 0x2fde13782630401)) (q (w 0x47c5fcc9010a11 0x2f265e4850297f7 0x26525fec2450b45 0x25d43194b5d96ba) (w 0x17ec3194bff8a0e 0x300e03d81549803 0x30162bc84bb1291 0x994603c0890145)))) (q (q (q (w 0x166c18b863e9813 0x3036042809e9817 0x17da51aca350c31 0x1845d64c0f8bd6) (w 0x30465c28868975b 0x1422609c34b089d 0x73415543c18782 0x1acc357865510d6)) (q (w 0xee41da8538982b 0xdbc43243b98782 0x1de21e0c329064e 0x13ac2274c17873e) (w 0x306e2c2853a9833 0xd8a60ec3d106c9 0xfb42814363809a 0x5bc1f78508983f))) (q (q (w 0x161c2fd89549843 0x161c2fd87149847 0x3096262843e8e2b 0x16d2613c4b1086d) (w 0x172430f4c298eca 0x1bc61a986f09857 0x1102616c04506c9 0x25cc2204c2f8b92)) (q (w 0x2240b149738a0e 0x30ce1e885a29863 0x30d622983cf06c9 0x30de2f6842108aa) (w 0x30e62c4834f0a71 0x142a61dc5870c71 0x9ea61ec5b514ce 0x2884310427b847a)))))) (q (q (q (q (q (w 0x2c1658288f89443 0x30fe2bb81b70a51 0x1152620c5250869 0xf742e04c438832) (w 0xd4c2224c458ace 0x31261f685b6988f 0x312e17b84bf12cd 0x1e3407880f50cad)) (q (w 0x1b5a626c6fd06fa 0x24742c6834d077e 0x260c29c43bf929e 0x14f2627c4450daf) (w 0x1e2c2d64c519306 0x314e2c38aeb0f17 0x269a62ac5eb1099 0x270c57349a788b6))) (q (q (w 0x1bb41bb4ae7923a 0x3166258862a98af 0x2c024edc9db15d5 0x10544b94b01881e) (w 0x188262dc491098e 0x12642b48a29125e 0x11e423f842898bb 0x318607b844298bf)) (q (w 0x10c2631c27f052d 0x2e12632c42f0066 0x24644184c67892e 0x31a631382b505b2) (w 0x10c2635c2f70c4d 0x205206dc46701b6 0x21f42a8887516b6 0xca42a0836f07da)))) (q (q (q (w 0x1d1c379832d064e 0xcac1948c6098db 0x26d64da829698df 0x5aa638c59b0c85) (w 0x21b2639c643048e 0x17bc4bf4c7598c2 0xc924bfc5fb1112 0xa8205ac0b501ca)) (q (w 0x2440b54c778376 0x106422f894c98f3 0x2b5626f8ad498f7 0x24f263ec1350649) (w 0x2c1924c7f8c0a 0x320e1fa8c81802a 0x321628d83cd02d5 0x2d6a643c2f70c55))) (q (q (w 0x320a644c32d0652 0x15cc4ca4c8387f6 0x31e62738c789917 0x190a646c4e90c85) (w 0x32462cc8c8f89ee 0x15fc30282f50c49 0x1dee3bd871e9927 0x1db263bc0e318ed)) (q (w 0x3256196832b0bf2 0x21f2160c2c11029 0x18146054c978a96 0x326e15b88149933) (w 0x32464a87090855 0x325613f83270656 0x2d40aa802f0869 0x327464a8868993b))))) (q (q (q (q (w 0xc9431385df02f2 0x327615f87c305ee 0x15cc43e8a5310c9 0x325438786250de6) (w 0x21c443480c90856 0x205464e84b9097e 0x20c415f82bd0f86 0xcac19482f7056a)) (q (w 0x3276440884b064e 0x115264fc3f70a35 0x114a1e7c453079e 0x18aa650c5ed08ba) (w 0x153c40a4ca38afa 0x329e35081e2994b 0x198c48c82fd1061 0x32a616c8c6f0e3e))) (q (q (w 0x32723bbc4670eed 0xe9c2194c9d826a 0xafc4254cab8862 0x18fa657c881195b) (w 0x2224181864107aa 0x1bfc36a85fb0552 0x318413f871f0e2e 0xad400580f71062)) (q (w 0x177c20c84bd10da 0xca421984370bb2 0x32c6196832b10f2 0x32c2659c2bd1029) (w 0x2d4442884b068e 0x327465787c3064a 0x21d205ac1391102 0x2a1c15e8815038e)))) (q (q (q (w 0x21b43e183290656 0x32c415a88309963 0x32bc05a845d1096 0x13c465040b59102) (w 0x2d609a80b49963 0x1db265ac5471911 0x18f441885f904fe 0x270c65a8815056e)) (q (w 0x319c43288750e12 0xcac278845907a2 0x326a65bc5ed065a 0x9fc4188875196a) (w 0x319c38489c30eda 0x22242fd832d0656 0x113a64dc865196e 0xad4425415b82b6))) (q (q (w 0x9fc65cc831196f 0xcb419585fb0eda 0x21d42a185389977 0x190c2c2859910fa) (w 0x11240ac8cbb1112 0x1c244e1832d0652 0x220464d886518ce 0x21a464e888510e2)) (q (w 0x5643214449816a 0x56465d888882b3 0x11240ad836307a2 0x21c464d8c670e12) (w 0x327444280b510d2 0x212a0acc8810bda 0x17b427886410626 0xb6463b415b8bbe))))))) (q (q (q (q (q (q (w 0x9fc30e883106c7 0x1c244dd876d0f0e 0x56c44485fb18ce 0x5642f384210666) (w 0x2204196832b0fd2 0x2d44348871092e 0x5664368c9d110a 0x9fc418836318f9)) (q (w 0x17ec3b6861d04fa 0x1c24442832d0656 0x21920adc9bb0f0e 0x17b42fb436387da) (w 0x31de659884a8893 0x11943e1886514a6 0x1c3c37983290892 0x31f42a083c098fb))) (q (q (w 0x319c38786f306c6 0x302c1004363910a 0x149c29785dd0372 0x1fa41a285750a96) (w 0x4dc1b1887d10f2 0x2c43488710bda 0x222443c8135064a 0x319c436849702b6)) (q (w 0x564434888510e2 0x327405a88810272 0x21d465a82c082b3 0x1f0c44088651386) (w 0x319c384891d18de 0x21a464e888510e2 0x14e205ac159016a 0x320a0acc8750b0a)))) (q (q (q (w 0x303c444415b90f2 0x2bac38e85388583 0x17ec19683290b0e 0x9fc37f4363992e) (w 0x31f615e884a9817 0x4ee28d813b0a25 0x1d0c641cc8910e9 0x2054418827f0dfe)) (q (w 0xcb419582bd056a 0x327442588850bf6 0x3dc2234c979102 0xca42308c74888f) (w 0xca42234c758656 0x138c43644478656 0x174c50984471937 0x17ec196832b04fe))) (q (q (w 0x1462659ccb9098a 0x9fc2e94cbb8326 0x32f62fd832d0656 0x32e209dc15b0275) (w 0x10da65fca13197a 0x151443a4cc1895e 0xaf409d881510fa 0x32cc65f8c751096)) (q (w 0x22144408139192e 0x32bc3e180b5193a 0xb0644082c10277 0x21a463780c912f1) (w 0xcac230846710da 0x56431f4c75864e 0x1d1c15485f90606 0x1c5c38d86d50dfe))))) (q (q (q (q (w 0xcb419583290e3e 0x3dc63085410bd6 0x25fa0acc32b0652 0x32243a186ff0bf2) (w 0xcac2a788150586 0x21b42708541065a 0x20c413f888502b2 0x31d416088750f86)) (q (w 0x32bc3e18c9d1062 0x220405a813b1112 0x114a05ac881196e 0x1c3a09dc44f009a) (w 0x270c641415998da 0x194160c3750dda 0x1504193832910ca 0x5645c2497f994a))) (q (q (w 0x12dc28b4159892e 0x5644388181170b 0x107c1b088650022 0x17b443c813b08a2) (w 0x31b64348465020e 0x2194271815910e1 0x566442886918da 0x131443a836317e1)) (q (w 0x11940ac84190276 0x2d4442897f0f86 0x420acc5410bda 0x41c22a836113a2) (w 0x117420c813b0912 0x138c43841078bda 0x32243a48a3714a6 0x152c2a7887d102a)))) (q (q (q (w 0x4ec2a0832910ea 0x117420c88650bda 0x2d40ac81070f86 0xca452e410790f2) (w 0xd842284363864e 0x12d4008897f8216 0x144c1ee83c093a3 0x4ec20f887913a2)) (q (w 0x21941b1887108c2 0x15042f6854b10fa 0xad464a883086c7 0x44260884b18d2) (w 0x32b43e1887909e6 0x198c51b83630912 0x2054644874b0e92 0x21a443a854f0a82))) (q (q (w 0x2d605a8159020e 0x17b420c845d0275 0x151c3a08cb4820f 0x11943e1886500ca) (w 0xca463e88150bee 0x1f0a0acc5ed064e 0x2d40ac4363995a 0x17b423085f6816b)) (q (w 0x1d062b9852882b3 0x20c205ac0b510e9 0x5ec28b49d1997a 0x1f0c63a8cb894bb) (w 0x3242154bf188da 0x14a2634c3270656 0x148c2fb429f853e 0x25146138c6d8bb2)))))) (q (q (q (q (q (w 0x18408e4c278eee 0x18f45fe864098eb 0x2a1a641c5eb17fb 0x20c43e18815038e) (w 0xca415a82bf057a 0x2d4436884b0656 0xd8422c40b590ea 0x17542ef813a86c3)) (q (w 0x2ca6594862a950f 0x2202244c4891339 0xbbc0a840b5816a 0x13a428c499d8326) (w 0x2f44ce88309913 0x30442158c69091a 0x267643483270656 0x14720adc01102b5))) (q (q (w 0x10742184c958302 0x32060088c80992f 0x56a5f0c57317c1 0x32020adc3f510f2) (w 0x26d42154c8190f2 0x122a4dac3270656 0x190a64ec4db0c16 0x3202657c3c90796)) (q (w 0x32de2738cb389ba 0xe8c21785df0c45 0x106c4e34cbf873e 0x32524e3ccbf1902) (w 0x153c2fb4cc3896e 0x12342578c10998b 0x331e0bd851c9823 0x111c38b89871822)))) (q (q (q (w 0x131464d8cc30f86 0x12dc0bd8514888f 0x32d443a4447888e 0x326e0c382c29823) (w 0x111c65b817b0a35 0x32de10e8582888f 0x212a661c4a70915 0x261c05a8423133a)) (q (w 0x111c1ee83710dde 0x26760328329064e 0x327406d89d11111 0x28dc4ce88690836) (w 0x2d4193832906e2 0xf7403284a71102 0x107c09d40db888e 0x318448f8370933b))) (q (q (w 0x19406d899d10da 0xf74193832b0652 0x63428b40db888e 0x219406d87c3094e) (w 0x27464e18c1081b7 0xdce03183730dda 0x21f443287a30a92 0x3276640815b07ee)) (q (w 0xf74193832901b6 0xca464e40db888e 0x330a64ec3dd064e 0x36c05a85d50bb2) (w 0x1e8a06dc447193a 0x32041fb886506e6 0xc9c19484a5193b 0x33262fb854107ba))))) (q (q (q (q (w 0xf7419383291939 0x1f0c0ca8406993b 0x21a42dd886d1952 0x271c3138623083e) (w 0x32741c486070916 0x17dc2a08cc90a2e 0x36c4428447016a 0x267c2d841959102)) (q (w 0x152412a8587196a 0xfdc43e88650f46 0x122c2b38c8102b6 0x122e1ee80b50c46) (w 0x95465a80631579 0x21f443287a30a92 0x1294640815b07ee 0x222443a81c70916))) (q (q (w 0x6542ea85d90bd6 0x111c44080db110a 0x6561e48cb281b7 0x220206dc44701b6) (w 0x36e06d8815198a 0x122e3a48a370781 0xcb419485430a72 0x17ac44485b18b0e)) (q (w 0xf7443285bb90ea 0x271e44080db088e 0x271c43e8cc302b5 0x17642ea8447016a) (w 0x2d6223819501b6 0x36e193832906e5 0x56e43e85bb1989 0x56c40a854901b5)))) (q (q (q (w 0x21f443283dd1102 0x2d41fe87a307f6 0x31a465c40b5888e 0x2fc405a40db930e) (w 0x122c65a40b59102 0x21941f6854110ea 0x56e65280b510e2 0x1bb448e8c6f06c5)) (q (w 0x21941f685490782 0x2d44388c7d102a 0x294c06d86ee832b 0x219423287c30652) (w 0x21a463b80b510e2 0x21b42f6860f0bee 0x16ca06dc15b032a 0x247c1e0415b8eca))) (q (q (w 0x21941f688f90a86 0x16c443241958656 0xdce4bb863886c7 0x29a1e0c0df17dd) (w 0x122e1ff844780f6 0x1d1c63e8c111029 0x32b43e18c6f0e36 0x29f408d45b190ca)) (q (w 0x17e458d88848b67 0x26ec16c876d197a 0x32463489b50e12 0x16ee196832b04fe) (w 0x32e23d1c2fd1341 0x21a406d887d0b76 0x1f0c2d8886d0c1e 0xbf458d45bb995a))))))))) (q (q (q (q (q (q (q (q (w 0x2744384491f8c0a 0x247c4428c67136b 0x2d443880db10fa 0x26d463440b590ca) (w 0x16ec44480b51062 0x16c4436860f10d2 0x2d665687c310ca 0x19405a85410581)) (q (w 0x32b43e183270652 0x113a05acc7710ca 0x2d444040db86ca 0x107c2768452816b) (w 0x16c620f84528583 0x2ef22ddc4b1085d 0x3dc4c647c389ca 0x271e4a182aa936b))) (q (q (w 0x4400580150e0d 0xc5443d49d19152 0x8045178a63157b 0x53a132c27104ca) (w 0x19e2138c4b700f6 0x11e41be467984b6 0xc1c4d24bbd873a 0x119c2fb4bf1860a)) (q (w 0x3244d5882e9823 0x125c2fd893298cf 0x31a601a81bc9267 0x17742948527042a) (w 0x31be2b989a10c46 0x2f4261cc5431871 0x195a5e8c20105da 0x299263bc0c30196)))) (q (q (q (w 0x543ac4c7d892e 0x32063e9800b0022 0x248c07b89430551 0xb4c1004c9d923a) (w 0x189c311821d05a7 0x32425f88aa994b 0x8432b8bbc9953 0xa5430e82970c36)) (q (w 0x1dd63ba8296977b 0x30662f7841f1831 0x14b2656c2dd0c39 0xbdc31245818b02) (w 0x2d9c0d74cb38bba 0x1abc32a869901f6 0xf642d14cb58d66 0x28e41bc4cb9848e))) (q (q (w 0x331615f87e4997b 0x2e7a664c3ed13c9 0x1fb45cfc19b033a 0x26464c884409997) (w 0xaaa666c05f023d 0x28c42204ccf8daa 0x33462a487ec9463 0x16d255dcabb0a75)) (q (w 0x131432149f793ee 0x27ac31a4cd38b0a 0x335e15a87e499ab 0x116266cc3a90691) (w 0x14ea66dc6470bbe 0x13145754cdd9386 0x338638b8c6099bf 0x338e2fd84cd0c65))))) (q (q (q (q (w 0x2022672c4971295 0xafc4044cd799ae 0xaf43ee4ce78fca 0x1a9440487ed173e) (w 0x67407b82ab0da2 0xaf4404419d833e 0x1ff62a387fc99d3 0x6743f68ce90fba)) (q (w 0x67667387b90fca 0x339e3f686a5173d 0x2a34662ccc50f71 0x10d2546ccd70fc2) (w 0x12fc4d04ce98bbe 0x33b61e4851c99d7 0x2812300c6010dfd 0x2ea65d483b50b92))) (q (q (w 0x183a677c54b0bed 0xaf43f24cf18a96 0x1fb43fe8b9e99e7 0x1b143528cf30fba) (w 0xafc3dc819b14ae 0x1ff666b87e10fca 0x1fd43fe8cf10fe1 0x32f45cf47fd833a)) (q (w 0x1fe43f683ed00ca 0x10cc21883370966 0x10643fe8805017a 0x15040ce87f508ba) (w 0x66c0cf860f0532 0x335c3f0819d0fea 0x66c67386c48337 0x66e3fe880519a2)))) (q (q (q (w 0x33140cd8cf30fb9 0x67e24b86508337 0x1ee43f68549173d 0x20140ce87f508ca) (w 0x1f7436286a50ffa 0x11243fa47e199e6 0x1ee20cec7e1033a 0x1b1435282bf1996)) (q (w 0x150467987dd0fca 0x2a343f8419d833a 0x16920cdc19d0336 0x6762df85c50796) (w 0xd223dcc4c10c45 0x14a429384c1006a 0x1f7658d85dd0c56 0x1f862bc83fb0b89))) (q (q (w 0x26ca3f2c4b51651 0x199435f47ed85ee 0x66e0cd88088fe3 0x14820d0c32d0341) (w 0x1064650432d865a 0x1fd613c8b968a43 0x32fa3fcc4191961 0x17ac32047fd8742)) (q (w 0x9c60c88270900b 0x2d72006c00d186d 0x155c44348098c0a 0xefe26983be910f) (w 0x2efa43fc17910fd 0xdfc20449b382ee 0x152c63744098816 0xefe1f083be8817)))))) (q (q (q (q (q (w 0xdf243fc2f710fd 0x1e8a546c48f092a 0x177c6204b298972 0x12fc313862b14d2) (w 0x1f1a534c0e705fa 0x6824f7caf913de 0x8cc16586af1606 0x18644838633041e)) (q (w 0x1bfc37c879516f2 0x242438b8a13125a 0x2d414380f90156 0x1aba055c19b081e) (w 0x18cc10782330596 0x1e545bc8619120e 0x110c38b8a13125a 0x19d4325835501f6))) (q (q (w 0x19d60cd80b50ce6 0x241c10782cb17b5 0x24b43ca8b790c32 0x2be60cd87171426) (w 0x2e8430c820f0d5d 0x1bfc3b6878f0efa 0x66c15182cb060e 0x1bfc14880cc96bb)) (q (w 0xcb45ae86370f1e 0x195c57c843f06a6 0x3ec07b864f0caa 0x3360cd8675016a) (w 0x163435b812f0905 0xc1c337874d0ade 0x241c319820f0596 0x1e543458b790c32)))) (q (q (q (w 0x284c38c8af9125a 0x2ac06689090e2e 0xce419d840f016a 0xcb43b640ab8336) (w 0x3e41518657019b 0x1104483835506a6 0x2d448e894f087e 0x2ac214412f8336)) (q (w 0x4bc3be87090c3a 0xcb2055c40f0676 0xc1c10785d30d6a 0x18741a982a30596) (w 0x11044838ba10c32 0x24744a78787087e 0x2ac21387091376 0x109a055c19b081e))) (q (q (w 0x66c324412f95e6 0xa8e07b8af68523 0x120e30384ad1355 0xbf42e9c5730fb9) (w 0x19262a587a3097e 0x271a33ac3a90c55 0x31823d1c923123a 0x1f761a9811b127e)) (q (w 0xd4c20b80f10885 0x2d76239851695f3 0x24fe08c893f1211 0xa9a5cbc0f712d1) (w 0x14ea5cfc2cb059a 0x8a41138a5f94be 0x2f6e1a98538977f 0x110261bc0f70235))))) (q (q (q (q (w 0x1cac26b4c4181e2 0xd4c22144d78d5a 0x3e414382aa8e57 0x126c525842698df) (w 0x6c2650c92d130e 0xfbc44c4cb1840a 0x33b428b4cbd87e6 0x17bc2708458997f)) (q (w 0xfec25b8518998b 0x89411785b49997 0x335e22d85ba99a3 0x221a57ec31315f9) (w 0x16b42da8ce78412 0x33c64bb8aea99db 0x544121821b05a5 0x8c60b38231029e))) (q (q (w 0x90e021804508a1 0x2692169c18502c9 0x33ce0cd84d109a6 0x33d61fe83f70015) (w 0x10d267bc57f0c45 0xe542834cf98bc6 0x66c5834cfb8a12 0x2c0e0cd8b02960f)) (q (w 0x192a364c19b0d91 0x66c326464b8336 0xbee0cd82fa8c9b 0x193a32bc19b0cad) (w 0x66c32a464f8336 0x1ace0cd86b28cab 0x1aba35ac19b0d69 0x66c33746af8336)))) (q (q (q (w 0x19c60cd86708cdf 0x1e320f7c19b03dd 0x66c4d2478d8336 0x2e360cd8b8c934b) (w 0x12250c19b0941 0x66c18440058336 0x21ae0cd886a8613 0x313260ac19b1829)) (q (w 0x66c5f84c4d8336 0x1dd60cd877497e3 0x31da5dec19b1779 0x66c65a4c778336) (w 0x32d61ee85c48337 0x22f267ec3df1349 0x1f2a67fc7d708be 0x33fe67f845d08d6))) (q (q (w 0x340645084650f91 0x340e06980dd1105 0x73a682ccfb06f9 0x1aca0e7c6550d3a) (w 0xd5c29e469d8caa 0x340667f8d009a0f 0x342644d83ed11d9 0x1a6a333c64b0ccd)) (q (w 0x27a2685c1af0caa 0xfb42da4d0d8bd6 0x34462f588da9a1f 0x1d9a49fc0f7127d) (w 0x231c00a800b0022 0x345632b837c9a27 0x345e26084ad1901 0x270c15585cf0a75))))))) (q (q (q (q (q (q (w 0x283a68dc6d51a33 0x72c2c9830719aa 0x19d61d3867499ab 0x34760cb84630a39) (w 0x87610f821d02a9 0x347e35587250939 0xa5414b80211a15 0x132c26386fc9a17)) (q (w 0x348e19c8d149a43 0xb5e2ee85e505ad 0x349613f80f70551 0x349e2af85650c49) (w 0xd72694c2db1349 0x1bf21aec6fd0dd2 0xc4c47546e98342 0x17ec26680aa9a57))) (q (q (w 0x34be0e38a0e9a5b 0x24e2698c3490a5d 0x2b8444b49398bf6 0x14a415a8c689a67) (w 0x157c0fb854b0a4e 0x32408d4d358ac6 0x34d669a88e29a6f 0x17b4083841901b5)) (q (w 0x349e17b8d269a73 0x15ac4d24d3b91ce 0xeec26483eb1a7b 0x18cc2da85af060a) (w 0x253c3b58d2f0a7e 0x1a7c35489231386 0x21040e38cd51a66 0x92c15f8c81056a)))) (q (q (q (w 0x15541c7838b070a 0x238c412854510f2 0x34d446f85fb0b0e 0x14fc5da86328aab) (w 0x248c4e1894f0556 0x71c13f8d330d3e 0xafc15a8c811082 0xe3c1c5838508c2)) (q (w 0x34ca43cc5870a8a 0x71c13f82ab0d96 0xad4640884101ee 0xe3c1c58385057e) (w 0x155446388791172 0x238c412824b0bf6 0xe1669d8d3511be 0x23ac1c7c5eb0c7d))) (q (q (w 0x15842b288e3070a 0x71c0f04385863a 0xe1415e88e28aab 0x21e61a9836e870b) (w 0x1e8a1c2c38511a5 0x3dc2224d3381ee 0x34ee02f81e09a6b 0x34fe2af85650c45)) (q (w 0x35062948c690a4d 0x7de2b1855f03ee 0x11022afc4170dfd 0x106466b4d4381f2) (w 0x34fe69f88e699af 0x36a6a2c64f17d5 0x193407e4d478276 0x2c161a98b0481fb))))) (q (q (q (q (w 0x34fa033c66700cd 0x216a333c48d092e 0x124c30c4385870a 0x71c1534d3f8bfa) (w 0x352e1818c8c9a93 0x270c5c8cb91054d 0x1940f14d4d8daa 0x1154616812a9a9f)) (q (w 0x24744e18b04985b 0x35462c589a4960b 0x216c15a82bd03ed 0x171c4e18bda83ef) (w 0x150c2848cf10e5e 0x354e266858707da 0xa726aac4911605 0x34ac1c74d578352))) (q (q (w 0x15862b0856511d6 0x23ae0e380f71601 0x1d1447c85cd17b5 0x133467187910e32) (w 0x34ae12a8aec9603 0x237e0fb854b11bd 0xfb46acc4cd0a05 0x357606f84329ab7)) (q (w 0x1e020a5c14b0145 0x2baa3c0c9411286 0x1d145ed494393ba 0x2bac4a187910b9a) (w 0x18fa4a1c3530b0e 0x158442d49dd8626 0x28ee51d8a288ac3 0x2f6e69789eb1271)))) (q (q (q (w 0x2e604980b90019 0x199c06482d90ca1 0x2e42f484191152 0x5e45ed83030646) (w 0x349c4738b011172 0xe142b181ff0aca 0x1f4c2f885f50a82 0x161c44b82b51082)) (q (w 0x7dc469856111be 0x14fa05cc2bd104a 0xd4c15581ff97c6 0x324328456381ee) (w 0x34e428b88a9091a 0xb642b188b909c6 0x2f6c18181870646 0x2e44638d2711ce))) (q (q (w 0x234c44b8587038e 0xaf4420882504fe 0x15041c2838b056a 0x1f4c2b081f70bea) (w 0x12c1b240b991be 0x2e605c885a83ef 0x2e605c82bf10b5 0x1aba1c2c05b10d5)) (q (w 0x133469a438b90d6 0x158e07781188ac3 0xa522b2c0bf1a29 0x164431946678502) (w 0x19bc3a647d3899e 0x2106060811a904b 0xde242dc69302e5 0x714327489780ca)))))) (q (q (q (q (q (w 0x124443948a98d5e 0x195a45cc5070a12 0x186a078c0f101ea 0x2694463c5ff05b6) (w 0x237e2fd8aea91a7 0x16b2473c56b17e1 0xdba5edc5b50412 0x14fa693c3b70776)) (q (w 0x12e46434d358b0e 0x2aae0728aaa9abf 0x14ea6b0c02f02a9 0x161c5758d638b8e) (w 0x19bc36c82e09acb 0x2c160e38b049acf 0x193a6b4c2330b69 0x8cc29d4d6b81f6))) (q (q (w 0xac1a44d6d8456 0x35be24b861c8057 0x11626b8c20f0b6d 0x32c3274d738bce) (w 0x2e605c88e29aeb 0x238e02980f50235 0x35de25384b716c9 0x18ca6bcc0530235)) (q (w 0x35f63148d7b8bf2 0x23726bfc353109d 0x32c40f04d818b5a 0xdac50c4cb183be) (w 0x110c08d83bb003e 0x360e09b81629433 0xe644848c5f1431 0x286620784290856)))) (q (q (q (w 0x21fc321827b0645 0xc4c177891f1926 0x1dba13dc0b902f2 0xbcc5a6491f802a) (w 0x12e45ae4b4d9786 0x4448f4bc38326 0x31fc421491f8016 0x345262fc8471092)) (q (w 0x31aa63fc33b069a 0x6c5d74d858c0a 0x15742ad876c8037 0x93612686ae975f) (w 0x2e8a6c3c20903c5 0x6ac49a4ba3860a 0x214027493584fe 0xb8410381dc809f))) (q (q (w 0xd3419e4d89854a 0x1c9439386ab0dca 0x1aba19ec399093e 0x1bf2355c253049e) (w 0x932372c49b0926 0x12e442a424d84a2 0x199e16d866684a3 0x10a421583990521)) (q (w 0x26660d689988e4f 0x31fa6c5c5cb0c31 0x192a63fc33906aa 0xcf4392844301f2) (w 0x14fa19ec399093e 0x127e0e38d2f0c62 0xaa40e3862f0199 0x71c29f40cd8556))))) (q (q (q (q (w 0x36361138a0e8e4b 0x129425a87c3123d 0x20ec4248c5f1086 0x177429347c38172) (w 0x317e2bf81bc923f 0x16142e78b9d0c85 0x363e0e387250a7a 0x802188c0b90621)) (q (w 0x2e44b042018172 0xbb605c82ec92c3 0x27d2531c0b914c5 0x2e417249f58172) (w 0x2d0605c8b4085cb 0x2d5a175c0b905d5 0x2e40054b578172 0x21fe05c887e8017))) (q (q (w 0x219a419c0b91065 0x2e400848678172 0x5605c80148023 0x26ca59bc0b9166d) (w 0x2e45ea49b38172 0x2f9e05c8be697ab 0x32925fbc0b917ed 0x2e433c4ca58172)) (q (w 0x99605c82648cf3 0x33d25e8c0b917a1 0x2e41184cf58172 0x8c61028b8c8173) (w 0x19c0ec8b8f0499 0x15ba033c0b50c9e 0x61c3e641d9841e 0x2c3b74b8f82fe)))) (q (q (q (w 0x2dde3378b769b23 0x1c8a26bcbf109ad 0x4439f4d93802a 0x21726cac00b002a) (w 0x5e433b4d9782f2 0x2e242cd82e48cef 0x366618982750c86 0x364600a80111b21)) (q (w 0x366e00580150df5 0x802638c31718e1 0x15fc4ca4d9d862e 0x2c0088d929b3f) (w 0x1f34064883a9b27 0x368e1aa84429b43 0x36963218cb902d5 0x31ca6d3c201062a))) (q (q (w 0xf745644c73862e 0x1f5406488429593 0x369e6398da69b53 0x27a6d1c0fb1b45) (w 0x4dc1004dab8112 0xbb40aa815100f2 0x2f0e2118bc29b5b 0x1c9a6d7c4ad16c9)) (q (w 0x13dc5b24727804a 0x4d405c4db189de 0x10ac39382989b67 0x4dc33c83228e4f) (w 0x446cd4db585ca 0x36de2c585b49b37 0xdf26dcc33b06e9 0x28b467d80f1076a)))))))) (q (q (q (q (q (q (q (w 0x133408880c70a12 0x3fc6d943b58652 0x36ee24689a09b67 0x195a691c33b1a45) (w 0x36ca6dec0c1018e 0xcb43004db38026 0x83610682948c03 0x36fe06180cb0d39)) (q (w 0x153448fc573123d 0x82c0d74dc1927a 0xe561ca836e9b87 0xcec69186570c01) (w 0x37165fb83228c03 0x16d26e3c9830e55 0xed421f4dc994ce 0x103c50987371212))) (q (q (w 0x372e1078b76876b 0x161c49c871d0a7d 0x373e65c81689b9b 0x284c3a387951ac9) (w 0x2bac41e4dd18e36 0x3756021810c9ba7 0x3fe07f81031105 0xfd4081c4a70ef1)) (q (w 0x375e28d85171996 0x37661fb83fd0ef1 0x2af61008a2f1579 0x1eca6edcae70ebd) (w 0x31446304ddd84e6 0x377e273877898a3 0x1eca6f0c4ef0ef1 0x284c50c4de382de)))) (q (q (q (w 0x1b4c4c386831bcb 0xd3462b4de78d9a 0x161c5874de9877e 0x37ae2bf8200961f) (w 0x34b26f6c0f91a45 0x131c6f64d2d892e 0x23e447d872b06de 0x23ee2078da306a6)) (q (w 0x3182506ca0d0691 0x1f344618da386a6 0x14a40198cd89bdb 0xd6455340338a56) (w 0x14ea66cc4cb07c6 0x34f26f7c58b0396 0x12dc00a4d3d8ad2 0xc4c4024df1894e))) (q (q (w 0x37d617b882e9be7 0x16ce215801d0b65 0x1de2117c22f0c69 0x1e1c30c4df78272) (w 0x37ee03e80369bf3 0x191a6fec01f0855 0xadc42f4dff8b3e 0x1bcc1bb4e018562)) (q (w 0x2d0e02a8b429c07 0x2112702c4b914b9 0x2d5a700ce01147a 0x1e545714be597ca) (w 0x10fc38d8a130e8e 0x2b8e1ac84d30b22 0x1de2081c4b70205 0x3782272c4db09ca))))) (q (q (q (q (w 0x12d46c84de189ee 0x15408d4e07894a 0x3dc6f38d249c13 0x5ac65c86469c17) (w 0x383e09a88829c1b 0x2862708c97d0ec5 0x1b1c48e86831376 0x384e48c8a198d7e)) (q (w 0x3dc7094e158192 0x28444844e138192 0x23ea508c4cd143e 0x1c24387891d0de6) (w 0xf7412585b491f7 0xd4c5738c56943f 0x124c4d24e178b0e 0x942d94e198936))) (q (q (w 0x16ce3378697035e 0x28646928a57060e 0x385416d82dd1bce 0x215270ac8f501ee) (w 0x8ac1844e1b857a 0x349470fc2ab1c3b 0x2096412856e9c43 0x2b361f68acd11f1)) (q (w 0x17ec67185a91445 0x1aca2d4c497081e 0x16a428146938d26 0x1c244c3894f0e62) (w 0x16a624b840f0852 0xd4c47c85c70dad 0x161c26686d79286 0x16a626685a89c47)))) (q (q (q (w 0x38960b783f30a15 0x140a713c3151489 0x14724c4c4291312 0x1de40818e2987f6) (w 0x61c6eb84dd09ce 0x43c21c8dd788e6 0x16146224e2b8846 0x133467186190a06)) (q (w 0xb6448c4c458bf6 0x5e413a8b691c5b 0x311447a87130cc6 0x261c39889bb0f0e) (w 0x3242148709129e 0x38ac4658497081e 0x217c4798e0104ea 0x103c70a4c4593b2))) (q (q (w 0x3804064888103a6 0x1de42448dce9c2b 0x145c28d83a1195e 0xc4c2748643030e) (w 0x36d66da81688913 0x108c70a84730911 0x43c42f88f30872 0xc8a70acc4513b2)) (q (w 0xc4c13981831c5a 0x198c3988e250f66 0x10a447a8713130e 0x385446584970b52) (w 0x27640648c4511da 0x23cc700840f10be 0x86e10d814e8b53 0x53a622c4e914b9)))))) (q (q (q (q (q (w 0x8ac2d94e158272 0xb7452b8d250556 0x384c50c8de705b6 0x103c05a827f01ee) (w 0x38044ec80c903a6 0xb7470e45b390c2 0x32d62b38cb49c57 0x16a62d482bd0b65)) (q (w 0x16ce1ad83591a29 0x1c9e4d889870e4d 0x2422717c48f18fd 0x37dc0b3477b8ef6) (w 0x38c63c786369bef 0x1de2719c3ed1135 0x285a71ac4a5096a 0x33da71bc1cd06b6))) (q (q (w 0x367c1004cf78c0a 0x38e66398e2705da 0x2d7271dc6631231 0x131408784390846) (w 0x28925aec8cb030e 0x12e45ae4a258606 0x82c6b34b5d9196 0x8ac71fc2cb1c7b)) (q (w 0x198c155891914ae 0x24243bd871f0daa 0x184413f80f716ba 0x217c70089d90b52) (w 0x32e412d8db49c83 0x5e417b8d990646 0x133447a83130c86 0xc8a6ccc80b098a)))) (q (q (q (w 0x5b40b783031bba 0xbdc6cc893f0ef6 0x217c720827f01ee 0x16a470089d90192) (w 0x196e32d86cc8b53 0x1b5a6dac46d0a35 0xbb431346d78b0e 0x264e4c982969bbb)) (q (w 0x299e2d68a670a11 0x35ea6d7c4c11b5d 0xb6410586271606 0x198c3ca891914ae) (w 0x123c24a871f1426 0x2bdc2208305091a 0x32420784cd0ef6 0x198c716477b84fe))) (q (q (w 0x1104246871f0c4e 0x2c0e064840f15ee 0x24ac69284ff0cb5 0x2c0c26286410606) (w 0x32420786050bd6 0x17740d48a7a8cb7 0x1c5c3138a57130e 0x1cac246898b1432)) (q (w 0xb64064840f172e 0x74c4da884f1c26 0x380415e89d91096 0x24d24dac2bd10ae) (w 0x3ec71b4935835a 0x264e4c9896893b3 0x24744e1849f087d 0xbdc58a449f9246))))) (q (q (q (q (w 0x10a4717842a94f7 0x1b1c48e89bb140a 0x10fa58ac40f0d7e 0xd5450b4d7b9426) (w 0xafc3e74e01838a 0x24d46c482949c5b 0x1aa43318d2f060a 0x37f26c4c27f0daa)) (q (w 0x77c36380671376 0xc1449a829903ba 0x1c9c36686a11a5e 0x19e0e3827f016a) (w 0x357c2c385730fa9 0x1d2c5028ded0a7e 0x192c36c8d890e3e 0x276405a86110196))) (q (q (w 0x71c13f8a1701f2 0x32fa393c40f06a6 0x32043e68b8f0bea 0x17743038e230a56) (w 0x102c313857d0faa 0x6a4246833716aa 0xa64214842b05b2 0x1afc3848727052e)) (q (w 0x38b43e38353093e 0x26d4207898d057e 0x213a393c27f051e 0x28c46c4871f11f2) (w 0x192c36c81c7099a 0x204c4ec80b50196 0x2d56061840f04fe 0x362438f8d7f144d)))) (q (q (q (w 0x11b428b84c51462 0x2d5442a8251137e 0x32c061864b0db2 0x103c13f89d90c22) (w 0x2d43e08857038e 0x1b664da87271026 0x21745aac2d91b75 0xd4c71182970e1a)) (q (w 0x28c407c8067162a 0x9fc4ec80b5099a 0x10aa386c1c7081e 0x261c5098429067a) (w 0x28c436686d309a2 0x103c00180f918de 0x13745b2400384fe 0x12343f28517197e))) (q (q (w 0xa5c214818105b2 0xd4c24f86bf0e12 0x2154236800300ce 0x27640e386d90e1a) (w 0x1c9c3e0881310ae 0x26d4308840f04fe 0x18c5934003816a 0xcf61f78b2a80cf)) (q (w 0xc4236cc60513b9 0xf54320870d9926 0xbdc4b38d170db2 0x1b662f586050f76) (w 0x1c9e1a9871f087d 0x1b6600186d90fb5 0x1b4c19c8d211af5 0x276450784270c9e))))))) (q (q (q (q (q (q (w 0x103c13f81c711f6 0x18c52847e586a6 0x1b6615f86d891f7 0x1f924eec4f713d1) (w 0x217432083ed0606 0x27742cc83d510ae 0x30c42785eb0c0a 0x12344da88130196)) (q (w 0x2132128cdaf04a2 0x18fe302863f07aa 0x3b40ba8db11c71 0xd4c0e38a170afa) (w 0x944311827f10ae 0x26d4409884f0c0a 0x1c92128c7e7081e 0x10fc262863d0b0a))) (q (q (w 0x10a4384891d1386 0x18142078627091a 0x270c6128d8e8fcb 0xa5c35f8923123a) (w 0xd4c3f282d904fe 0x17ac128884f10ae 0x1b643e0881310c6 0x2d44da840f0006)) (q (w 0x94615a88348007 0xc15f82b50f7d 0x1f0415c882e8db3 0x343a001c0030db2) (w 0x18c3d042b98eca 0x1f960b78a468db3 0xbdc4eec8670645 0x182418187af0ffe)))) (q (q (q (w 0x1e940b6816f0ef6 0x3dc49f80b51606 0x33323bdc0c9099a 0x108c50e47a582de) (w 0x1dec001493f8872 0x3dc32f88348ef7 0x133415a883d1022 0x1dee00189b50ef6)) (q (w 0x46a50ec0c91c15 0x1c7c52b868503aa 0x9fc4848a191462 0x2d4064840f01ee) (w 0x46c066867a948f 0x295c0d581d50d6a 0x286418283070556 0x3dc13f8a1d1bce))) (q (q (w 0x33652380c9081e 0xc0c4ee4a47816a 0x5b4692879d0c12 0xb646f380610c4e) (w 0x384c3ee848d126e 0x3dc40c8b9706a6 0x2d452388210fbe 0x348a3eec0c9081e)) (q (w 0xad441d4937864e 0x23ac4ad8d5e93bb 0xad4308883d106a 0x20424eec7dd13ba) (w 0x1dec3ee89dd056a 0x31a23bdc003136a 0x2c6c293852905ea 0xc224eec5730fbb))))) (q (q (q (q (w 0x384c52b81c10356 0x379c50c82ab0552 0x32407b827f016a 0x2c9e001877b162b) (w 0x2c9c41680f70cb5 0x196e3bd8003136a 0x3642595c6051515 0x1f8c18884ad0c7e)) (q (w 0xeb42bf82b51092 0xbdc59586270c4a 0x196e32d8b2b8ef6 0x17ac4168b151515) (w 0x1dec00189b50cb6 0x181457e883a8cb7 0x2c9e5938b2a9517 0x2cae13f8de70555))) (q (q (w 0x29ec4674c2581ee 0x1dec59385d50bd6 0x17ac57e4b278cb6 0x31a6416881f0c0a) (w 0x26d43bd865b164e 0x204c0668b148cb7 0x26d4001865b1096 0x213c47588568ef7)) (q (w 0x192442e89b51026 0x196c3bd882f0006 0x71c6bf824091d7 0x26d4409840f10ae) (w 0x319c6d7863f0606 0x23ac43180030c0a 0x123415142418cb6 0xbac6cf8b568547)))) (q (q (q (w 0x26aa175c84d062e 0x90417584c50546 0x1dec41787e70006 0x196c47588630c0a) (w 0x276a120c00301ee 0x28c4484885d0b96 0x1dec41784cd0c92 0x71c2f58863081e)) (q (w 0x3dc4da881310ae 0xa8e001865b0482 0x20ba175c0c91849 0xa8c42a82eb1392) (w 0x9042ea8857038e 0xc32d88131096 0xafc42c4003936a 0xafc07b87d08483))) (q (q (w 0x46c5d88a568547 0x1bfc33d86bf0d9a 0xaf4411827f175e 0x103c064855b0aba) (w 0xad441f82bf0fa2 0xc151c8590546 0x196e0c385168007 0x24fa3bdc9350531)) (q (w 0x150415f88eb89f6 0x151c42b49098006 0x24fe001898d109e 0x150c42749099212) (w 0x181c31349b590ae 0xc2a088ea9393 0xb0a475c909021e 0x24262a2885d0c92)))))) (q (q (q (q (q (w 0x1f3c41e8a471041 0x276e15f82bd056a 0x25964b285471319 0x2d42a380cd1069) (w 0x17e42988c0a948f 0x1cac4c982ab0e2e 0x3dc40c8de71432 0x291c40880c904fe)) (q (w 0x17dc20789db12ca 0x23ac05a82bd056a 0x295a4edc0030a82 0x3dc1758a1903ae) (w 0x31a405a81d78192 0xaf415f87cf13b6 0x2122523c00311d6 0x23ac15a8a471516))) (q (q (w 0x75c3e14a4793b6 0x291c4b28c690a8a 0xad415e80b513b6 0x150447585f70c22) (w 0x2d545cb47c38006 0xadc41780c91c26 0x151c2a1881310ba 0x11b43e0884f10ae)) (q (w 0x17dc3e1884b10aa 0x1f0e001854111d6 0x26342a289dd0fa9 0x150415a82bd057e) (w 0xc71685d70baa 0x33441048eb8f86 0x344415a82bd107a 0x256c3ee4965816a)))) (q (q (q (w 0x18442a281d71086 0x2d42eb85d50a82 0x75e15e82b512ca 0x14cc2988c0b19c1) (w 0x379c69282ab0c5e 0x3dc064827f1606 0xaf40eb882d1022 0x17ac2ea840f056a)) (q (w 0xc4758965016a 0x14c649f81d78f86 0x213a299c1d31211 0x32413f8a191326) (w 0x14cc40982b7105e 0x215c05a85d50006 0x75c29880f7021e 0x192441740038f86))) (q (q (w 0xe151800283af 0x226a046c08d0401 0x139c09342a38006 0x1de4191823b197e) (w 0x181c30489610402 0x357c313857d0afe 0x65c40582f70972 0x202c4b041279196)) (q (w 0x149c62f852a8a63 0x18be00188d68a67 0x2112324c2b11051 0x16142df47c38566) (w 0x23ae5f08bf68fbb 0x3592484c7971ac9 0x49a49fc9c3129e 0x49e2a3840f1c46))))) (q (q (q (q (w 0x242c268812d0df1 0x283c296837d0d9a 0x31dc19b833915c6 0x109c1818961017a) (w 0x17742fc83231296 0x268458d8bf7091a 0x49c476857317c2 0x127c0bf89d90e12)) (q (w 0xd4c20781c704fe 0x49e2a3880b11c2 0x259c6d383ad1bc1 0x5fc6458c93132a) (w 0x71c13f8a1701da 0x23d44058353081e 0x18bc05a898d024e 0x1f0c00187d70546))) (q (q (w 0x49e17b80030fae 0x21ea24fcd9916b9 0x71c175462f8616 0x1314405827a85d7) (w 0xc47085a884f7 0x127c07b8b028b53 0x1be64b08dc4893f 0x5400580110e05)) (q (w 0x295c6e189188f87 0x20fa485c69710f7 0x139c642495b9816 0x220447080cc92cb) (w 0x3360938003108a 0xc06685a91051 0x16a632f88d6819b 0x2f0c465499381ee)))) (q (q (q (w 0x10e44c984c5099a 0x49c1518003021e 0x33600180cd0c92 0x235a4c9c54311ad) (w 0x211444088e105d6 0xbac24f882885d7 0x197a175c605108a 0x74c07b88d704f6)) (q (w 0x23d4175864905d6 0x33415181270006 0x189a001c00310be 0x15ec10040cd895a) (w 0x4e40408778824f 0x14a2040c15102aa 0x367213dcd410422 0x152c2e942a3862a))) (q (q (w 0xc562d18a9285d7 0x37aa1f2c3e50a11 0x15f43dc449f8c12 0x19262ee8d408ba7) (w 0x34ba32fc0530239 0x13bc6ca47b98606 0x27762368c9493b7 0xbb4313849f0c55)) (q (w 0xc5631f8314893f 0x240d18a0d0a65 0x120624081328a67 0x2c32506c05714a1) (w 0xefe1f083bf0b1a 0x127a50cca390fd5 0x16246a84a398972 0xec603d83b0948f)))))))))) (q (q (q (q (q (q (w 0x29d2545c1ab0529 0x1a44414a7581ba 0x2b8e07d8e009527 0xa4217dc32b05f5) (w 0x117469c4291864e 0x2af65318abc9607 0xd72033c54900cd 0xca463f435d8652)) (q (w 0x2c562ab8d3c961b 0x291a2d9c3290b65 0x17ec0554a478ab2 0x2e60ba80b88157) (w 0x2d32593c1cb177d 0x150c4a14b4d8626 0x1b5e2a186d69287 0x18025aac3e11bd1))) (q (q (w 0x34c6d94601864e 0x2d760328c3681a7 0x2aec3cb85cf11fd 0x10aa47fc5871876) (w 0x151c46a46018c02 0x18240934abb8a92 0x49e17686270c56 0x1c225d8c4dd1bbd)) (q (w 0x14f25dfc7131a9a 0x199433d453d97c6 0x2f0e09c81668ccb 0x285a5f0c1ad0531) (w 0x309607b8c510b9e 0x30de1a981c71a69 0x37fa50cca1903c5 0x4aa628c4f7062e)))) (q (q (q (w 0xfec5d84c5f80da 0x1462633c51d0a2e 0x2e42634c17b1762 0x1c7c38d86d50e8e) (w 0x31fe3b286d09723 0x366a488c9110231 0x1422642c4a90976 0x3644d74c8b9b92)) (q (w 0x32564808118935f 0x20ca666c4bf190d 0x1422419c32304c2 0xe6419f4ba99752) (w 0x1dc072815499c3 0x55c67a80a09a2f 0x22c0b540a18272 0x5ac1e480a499eb))) (q (q (w 0x12ec3bc4d238116 0xfa42d64d358952 0x34f670186809a73 0x2826a6c57d1291) (w 0x18fa050c07702f6 0x3645514d518626 0x35961fb89d09547 0x35ee36a87970c6d)) (q (w 0xc1422084170ef5 0xaac0e280b5099a 0x2404514477b84fe 0x3626625882c9aff) (w 0x37726c7c2790b85 0x541974d99897e 0xd1c1a083910022 0xca4195843e9b3b))))) (q (q (q (q (w 0x1e341de8bb68653 0x33aa5dbc4451322 0x3d432f4d9f85ee 0x1104119890e8cbf) (w 0x66a5dbcbb71322 0x253c5db419b8356 0x2a944b04bb7923a 0x66a6d9c18f063a)) (q (w 0x218a0cdc0b504fe 0x2fe408e4dbb857a 0x372620a84409b87 0x2d43258673019d) (w 0x19ce20b8d42819f 0x33a6a1c1771b59 0x70450740a98152 0x18c433940cf860e))) (q (q (w 0x2d9e07d8b668ce7 0x1be23aec6b50eb9 0x189c31586090af6 0x36b636a8d2e8df3) (w 0x2afc3ed4ddd8606 0x377e2a58c0e957f 0x37a6254841b085d 0x35326f5c70d0c7d)) (q (w 0x34d627b8de11a6a 0x318a6a6c3c90b81 0x25ba360c1190d82 0x5e437c496f8112) (w 0x5aa37cc2f7097e 0x224691816309f2 0x378607b87e489f3 0x37b63d980611135)))) (q (q (q (w 0xfcc12a8b630fc9 0x37f615e881096c7 0x3272502c5d11409 0x26c4491891d0ef6) (w 0x47a3bdc67d0cf6 0x12fc6354c9d9a7a 0x29be537837698d7 0x24f46e086071b39)) (q (w 0xaac2e6853c9a7b 0x1dec5ae453d942e 0x14f23bdc0f7099a 0x3242612cc250ba2) (w 0x3dc6124dff8626 0x3092700c1c7184b 0x32fa701c1c706a6 0x3492705c469032e))) (q (q (w 0x2a545ae4985930a 0x102c2ee829e952b 0x152c2b9893d1342 0x384e2ef85ba853f) (w 0x24f4711c5d51821 0x309a716c4b10a96 0x37a2613c4670962 0x384a5a4c6071692)) (q (w 0x12c462c86270a46 0x441c883329bd3 0x26bc55585df0ba6 0x16ee2588d9d0b76) (w 0x12c43138de91c45 0x15144494de988ce 0x208255dcabb1132 0x2aec41388190a86)))))) (q (q (q (q (w 0x26d64da885c9c27 0x388e1fa84e70a35 0x1caa717c0bd0235 0x151c7014e378ba2) (w 0x12e025816a9c73 0xdf24edc4f713b5 0x3502720c3e707be 0x26842ee82f505e2)) (q (w 0x323a721c573127a 0xbf46fa4c8f8b3e 0x1ee63dc86429beb 0x1b5e4a185c90dad) (w 0x1b724a1ccbd0f61 0x71c49f4cbd8496 0x3c602c80f09c8b 0x2ea64a7891d1751))) (q (q (w 0x165631982330b29 0xdf2723c08b1595 0x3e46b54e4987ce 0x155c2ac8d809ad7) (w 0xdbc00f833e9b03 0x2fc32b4e4b86ee 0x10ec29c4e4d818a 0x61c4094e4f8b9a)) (q (w 0x394e0c285189ca3 0x29aa6a5c5851a95 0x105c6204a6b8836 0x2b9c152853e9883) (w 0x19bc35c4e559386 0x396624384c29caf 0x5540a683a10a22 0xfb444a4511814e)))) (q (q (q (w 0x360272dc8dd1b02 0x11226c0c8dd07da 0x15cc6af4e5d8a96 0x39866ce842e9cbf) (w 0x10a2678c3ed19e1 0x70445449d593aa 0x398e2a48d0e9153 0xaaa1cdc39b0add)) (q (w 0x2fc06288a910d6 0x176c58b4e6584fe 0x26ec6f24e678baa 0xcec4db4de58d06) (w 0x129452e49b7835a 0x2bf62f78afc94bb 0x6960d281a70bd1 0xbd62bd82f50c55))) (q (w 0x39a641b80031071 0xe42735c25515bd 0xbdc0c98675197e 0x1fcc22d8cd70962) (w 0xcd78fee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(2,25389877416324768745963524),(5,119860593524869),(6,1121515068900688019),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,10920940888539839766533),(21,116561924366473),(25,1044959372592316565),(30,13208337187768711176199),(31,1148555360443490494),(36,113260906021007),(37,8191250689517230932103),(39,7305658333200229924999),(51,12101573059248096878609),(64,74961518311344329976971412),(70,837764099563708551),(73,102266662445202),(80,8301732974134400450693),(84,3099161103420054618116),(85,38388006882171852031696969),(86,155037179535383),(87,12544200348019135275027),(88,126033542186047456325828627),(90,67),(92,67103500285672163697148052),(93,14429888659),(102,139104999923900),(103,1396185707030372393),(104,122609976475774),(105,999920074293977235),(107,1116998822943662096),(109,74357129233564152391909510),(116,990910679573217461),(120,123615875086324775648419849),(126,25994340200031293565616132),(127,136349710737540),(129,136354543149262),(131,1121518367436087431),(147,1139543211641258146),(151,257519336601526065335468851208),(157,9076798002144061571207),(161,66800826171964430826479758),(165,66800826230520022410862734),(172,136904768757975),(173,15680241429891399680048),(202,4169428084752600719427),(205,51509734987502575367690101888523583492),(206,9372031486712591286446),(207,4612122914324513988628),(208,26643054691),(210,137455463973027),(215,1315075283132653572),(216,1315079681447600132),(222,810742502202318980),(231,252559716987521837668862312452),(235,1139547611097202740),(236,1639371844329504829),(247,1806001728584532012),(251,13826056335),(255,11474370266987869290534),(256,102266259734690),(262,11363685274753373192237),(267,8117414164280978440340),(269,8117418667880270217364),(270,1067474069577007252),(278,170427658133519),(279,14093884496541143916583),(280,33853833920188962826395664),(282,128452426897000134244352014),(283,869298093920936096),(284,7047444454062500708488),(288,16711360619),(289,999917878961578119),(294,14610298719827592028177),(296,136902150258740),(306,9408924944619749523601),(312,1013422626436186257),(317,8707908162161353302184),(325,1072087508416955247032837283848),(326,1144052860663316666),(328,2804229396311381688324),(335,1139547611097432232),(337,140200551743650),(343,1860038328989687878),(348,128452537793668148296753200),(349,12953264168),(352,1108005919353659542),(360,126035017979635242799349786),(361,8302034716959037333646),(362,76774980764684476340158606),(363,1022421581635739802),(370,106115557081250),(373,1139547611097366716),(374,139100905914530),(378,1139543211641413805),(381,32039670540121858879045636),(388,4649056922774018572332),(392,1148524020670759074),(394,9408979023553633960110),(396,2695479),(402,80273342496835),(404,188022797295683),(406,27381252195),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(414,99135754568056224505733137),(415,1459212463857246212),(420,116561924366468),(430,262474119257666047147497807878),(431,12027736550504854511622),(432,74357129229057803783684231),(433,572019281995890755),(434,13826056326),(435,14362927238),(441,38387453493361538668937248),(446,15053020595190753755202),(448,923326993851793540),(450,14647043593583743655945),(451,932334193106534532),(453,262463237744553761984097738756),(454,986377388634980484),(455,1148555360645005502),(456,119860593524899),(458,99135754550044025355288644),(461,1639371844329447468),(472,8707854109071898083473),(474,8701468188776658409987367395074069),(476,886471457437845056170932953120),(479,38387564205347329960124464),(480,1121517267924459673),(481,1139548159443738805),(482,128452427041132916653998094),(487,9076770979996205965462),(498,12986944728737727643665),(516,131956429430928),(517,9335174030110164943016),(547,7674768869354546274440),(548,136904768684247),(550,14020088513050473570349),(552,999917878962077846),(555,3121521),(576,155037515333659),(577,16980336821),(580,9408956502255955804353),(581,8892253978219376681096),(591,139102986289314),(592,168797668150216573936684183442075429158916),(619,2150173131189928839054456693186604),(626,1148554259522642124),(636,42207532655818064223487422742362464392),(648,41875083675052245073449614340533616776),(656,1121518367436087446),(664,136352395419820),(665,76473118397805572631363747),(670,31435871731111196553953302),(682,10920940922625371480072),(687,15385134050510213890067),(688,12618144956902162350105),(689,1261025489527668755),(690,17614096554156082120614521895129235460),(695,1639371844329504812),(696,1639378441399271468),(704,1017926228882333860),(705,1135039063399170220),(714,7748786679091591283086777245089855),(715,13503584177088541343790),(720,139654084813006),(721,131957436039342),(722,139654017433774),(724,9150008446758565519382),(728,9076798003793396162710),(729,262474421489161483201370275844),(733,9335065931074456166606),(745,16980590797),(768,38094177722501464247414740764490973295136909443078),(775,136904768676053),(791,1126006022332702901),(799,1148557009710866622),(801,140203706269886),(802,108313439240333),(804,9261328502069684175016),(805,1751936540138848260),(806,1769950938648330244),(807,1787965337157812228),(808,4612100396326377136148),(809,124824616366432827151122451),(810,1823994134176776196),(811,1842008532686258180),(812,1724931989905834064),(813,1013431976714764481),(814,227806659853984634505198206984),(815,10330568516987066195975),(816,11400650838089163833364),(817,3547445),(818,154484739457046),(819,1387177408666705956),(821,3481873),(822,3514641),(823,1751958533056086060),(824,1769972931565568044),(825,12618144964598743687187),(826,139101979844796),(827,1318928),(828,869296994543542434),(831,3449113),(833,3514649),(834,3547417),(837,3318043),(838,3350811),(841,1301598570319036460),(842,3350817),(844,3252517),(846,262463237744553761983627837444),(849,2892073),(850,3481897),(852,3547433),(853,14610330271413866733609),(854,14499618272979467206722),(855,1783483730447679532),(856,9335043399330074755220),(857,1819512527466643500),(858,1842030525603495980),(859,14942340130748496445506),(864,2213847997219260776468),(865,129757942939685),(868,2150190453584585897409895756611588),(869,2548009),(871,3449143),(874,3547447),(875,4685981958111276752969),(876,864770298191618057),(878,869298093987987519),(879,80273342496875),(881,3252549),(882,119688268305299409180672066),(884,32040297801484556246286402),(888,314470925933311835585707646984),(889,3481929),(890,15827774833589406449672),(892,1139543211171651746),(893,756685010740740136),(894,14610298737421724516418),(895,1878068121400131634),(896,1945622115810689074),(897,80273342496840),(898,729663412976517192),(899,954843394345042004),(901,138555176689788),(902,1148557006153965730),(904,1085473625820594321),(906,314474553079800153585719427120),(908,3449175),(910,3137895),(912,105562915258500),(913,1134987379439861884),(914,13208364209916567142441),(915,15938450802129557405769),(917,12618036865013211799574),(918,1143994578694602878),(923,3514721),(924,1080944183911415920),(926,963850593599782998),(927,80273342496870),(928,1139543212446990500),(930,3449191),(931,3481959),(938,2271904730338006202848682145497134),(940,684627416702812184),(942,277332120402588641210264829996),(946,3481969),(947,1008886589873487968),(950,1860053722890649650),(951,810728206269186100),(952,4169450589554852831249),(953,309519165997544756919897989124),(954,51177427936563469212387987540404125700),(955,9335174021313602404500),(956,136354073264332),(957,2576128492271751832375075084115988),(959,14056927951404959334448),(960,14130777969297078075414),(965,14130714927699797540944),(966,983027757818548728225922727940),(973,1080962875139153972),(977,1860038328989302806),(978,10330613552982870097937),(988,93701159931590116928561193),(993,119860593524808),(994,279807093712985176152765308945),(1001,14093884496543895789647),(1006,1085497268139065455),(1008,9335137996365679403184),(1010,10330613552982870114321),(1013,99136086640987943144554504),(1014,139104395829441),(1016,169877902245910),(1018,1148550409084174481),(1020,9408960992110882447510),(1022,1139529467276435661),(1025,27808430103891370167140360),(1026,1148555360644874430),(1028,140204712763580),(1035,257520848017045989605989679112),(1042,33853944816841031409844268),(1049,626464157919780223449618972817),(1056,10330559500991047294984),(1062,1148557009710989502),(1069,222657547345936),(1075,869296994543485073),(1077,1787965337627713540),(1079,1720444883154198590),(1081,123314603042287727034376258),(1083,9261373529272213880982),(1084,99135754595085519656919108),(1085,93098061391700600899706884),(1087,9334921800490868293777),(1089,136349240836228),(1091,37480722203628425615786028),(1093,1148555360442638431),(1099,99135754491495030840434713),(1108,262463237744544753136515039236),(1116,8276094665860639745236720700375072),(1123,1711436585125765173),(1129,517249969098023311461261407400700556984364),(1135,14093884498193834369118),(1137,10330568516986596392967),(1139,21104030014093391959346481739516624959),(1141,9335137974922719404194),(1148,12618036868861838114889),(1149,99136086609449551411879953),(1150,1139548160517644476),(1151,38387564205356127059689510),(1152,2892057),(1153,29319919527889374464344072),(1154,309514329740841444447195701270),(1155,1720444885033271358),(1156,1069688397489406025485616136230),(1157,117277168079803543099482116),(1158,114860497212369227316109380),(1159,1720444882952806462),(1160,28412966809682178847457300),(1161,28412966809682178847457288),(1162,16980336855),(1163,11363577188362316300313),(1164,1387155418501259289),(1165,9408812373322977894598),(1166,3383639),(1167,1139548710609158340),(1168,1481735960290443286),(1169,3383607),(1170,2547993),(1171,154485544861718),(1172,2287634973514098982932),(1173,3136225744846726570006),(1174,3416445),(1175,3121505),(1176,1589839396126687324),(1177,38388006945224996063715360),(1178,51510160965148391581751650419803832326),(1179,262470492295739760873408970758),(1180,14093884498193834369086),(1181,140203706269907),(1182,139105000104156),(1183,124826276857169123925016614),(1184,1544804497485185046),(1185,1080943082923106385),(1186,9335115471769868869780),(1187,170428463489046),(1188,140204713017564),(1189,1531274456680013844),(1190,1148536666665402521),(1191,3383679),(1192,3137917),(1193,84122774044758),(1194,309521886228302930912586989648),(1195,1253416),(1196,8707854093673433104436),(1197,15385395272484083482706),(1198,139104798736604),(1199,138549270642784),(1200,106115691282594),(1201,119302649348120),(1202,8302007724501015724182),(1203,140204712886460),(1204,31133234447846165530722324),(1205,16644317280),(1206,16711360552),(1207,77077913186856835860447377),(1208,12950091770787864870978),(1209,29319919527919614859411478),(1210,3137889),(1211,1724931989905735712),(1212,1544781406935744532),(1213,1148541614803321025),(1214,3449141),(1215,999917878962151559),(1216,1148555360443490497),(1217,2941271),(1218,26296424243128442590273556),(1219,3416405),(1220,29319919527918515348176916),(1221,15637938216),(1222,327704),(1223,3449173),(1224,115465033918161135642271766),(1225,136347026006089),(1226,140204713017532),(1227,155037380861970),(1228,1387137825039876101),(1229,136905774579798),(1230,9076798003793396162695),(1231,3023207),(1232,139104395952316),(1233,8117414159882596286597),(1234,262470492037476332793191841836),(1235,1013430876867567764),(1236,1148541612990840974),(1237,139104999932085),(1238,3023129),(1239,139102718173331),(1240,3416373),(1241,596753900130835802982527934599),(1242,16107700329),(1243,210474592351280099663320088581),(1244,29319845709414273399390228),(1245,3514709),(1246,9297843613625530097688),(1247,10805780576),(1248,1013428677844189334),(1249,3383655),(1250,12544276913065118244884),(1251,12618969113984703447062),(1252,139102986657980),(1253,3121461),(1254,1391681012522254396),(1255,127558517137613),(1256,981901280825409620),(1257,2531625),(1258,102770058275970783923052564),(1259,999903580410617879),(1260,463918595878305799),(1261,140202699489382),(1262,1121520017039032473),(1263,136899398631448),(1264,3449161),(1265,2892105),(1266,257520848017045989606123896840),(1267,257520848090832965900962103304),(1268,1148557009711120606),(1269,3137847),(1270,4686022485557972975654),(1271,83572547723273),(1272,37783433354953239219109968),(1273,1711498158918287452),(1274,9298240004618700030148),(1275,10957874947021486030896),(1276,13614165527149926465572),(1277,1589839396126556220),(1278,37783433305410893599178784),(1279,169328817643556),(1280,11990861078954968186946),(1281,1711471770639220844),(1282,12618144956902162350131),(1283,2793801),(1284,1126021967399051474),(1285,170428463259667),(1286,99136086609449551411879943),(1287,170428463489062),(1288,314474552489432276285918773270),(1289,3514711),(1290,314473646385435442613234032681),(1291,3210102802481169088534),(1292,2292169806059954773563903186337800),(1293,549710061984541633888419692678),(1294,32039744336098754963087385),(1295,13577744987886713684072),(1296,37782916796576829731733536),(1297,37783433354950489835978772),(1298,869291495843684413),(1299,1540282755446382662),(1300,12987016787981905764384),(1301,37783433305411993916112928),(1302,12987079838376621940768),(1303,1148555905367113890),(1304,3468379744108309430294),(1305,3468379737511440990233),(1306,1265580222956011612),(1307,3514697),(1308,139103321833634),(1309,279803768724151286813908172808),(1310,136901278638132),(1311,37783433282889047305846804),(1312,574472488588319747308102787092),(1313,114860497212360430753120276),(1314,999903583431557270),(1315,279808000370424893023302664236),(1316,16710697012),(1317,14020088513049064480837),(1318,277331515939624790701357154348),(1319,1531305793096949828),(1320,99136086609449551411879944),(1321,99136086609449551411879961),(1322,990895284665188492),(1323,1387155418031357977),(1324,140204712845502),(1325,140204712845505),(1326,1139534415682822360),(1327,108210298332288151586324518),(1328,15200680126069894455316),(1329,103915996954786),(1330,15385147558010427047996),(1331,279807698323500492044639010848),(1332,16980287669),(1333,140202498285781),(1334,11363577184513824161817),(1335,257515709381291294091886379016),(1336,8707709976289488437393),(1337,79172421296209),(1338,8117414157133347430533),(1339,756683907134595081),(1340,29319845686869884097691656),(1341,139104999973057),(1342,2793753),(1343,12544222866021097775172),(1344,999903581619536019),(1345,2810165),(1346,2433305),(1347,1130525566757953671),(1348,1265562078530912276),(1349,11363464594523139973161),(1350,123314344747336099095494722),(1351,136903559659572),(1352,1261030437799796743),(1353,9150274191577006022788),(1354,215423631687444209151871492116),(1355,170427859386390),(1356,972894631594008597),(1357,810710061843882036),(1358,1044959372659425413),(1359,1540278906014556182),(1360,990898033511268492),(1361,990909028627644563),(1362,7674638263316085088398),(1363,29319919505397767626555414),(1364,72845455256526777146785932),(1365,120960776315013),(1366,963817602008948745),(1367,999903581619470359),(1368,9371909852130196578344),(1369,594278926303732231058777817224),(1370,136901278507060),(1371,16711360564),(1372,279803768798001336046537932822),(1373,16106987561),(1374,1148517422460141730),(1375,139654687866904),(1376,855771899660853271),(1377,990912327162527892),(1378,138555176460412),(1379,1950092726867640342),(1380,12102005439999112716358),(1381,999903581149773966),(1382,279805582297442758076450619465),(1383,1121531562716471449),(1384,105564391800885),(1385,127558517104804),(1386,68010194893611054185111712),(1387,13614165527149926465544),(1388,972895731307806868),(1389,1085498367650930864),(1390,1337586683192967176),(1391,279796513545776008663348224020),(1392,89464679944432381115809817),(1393,3210102804130436554759),(1394,13208364209916567248966),(1395,124825649627337670324174870),(1396,99136086640974748803276808),(1397,14093884496544566927454),(1398,314474553079809160784370073648),(1399,1013428677844271264),(1400,8117414164280642797713),(1401,12581147876616525348872),(1402,9076811514592278274246),(1403,3468402264857574031380),(1404,12618036865012607426579),(1405,2941257),(1406,1148555359034204353),(1407,1121524412400402484),(1408,314474552969101674194794111049),(1409,1121518367436087502),(1410,124825428261900238379884585),(1411,21104030014092485154287791127778426921),(1412,279807698323500495343442067494),(1413,314466089898014508338383159316),(1414,262470492369558262365773406226),(1415,108203546882508916916019270),(1416,8892344072205848141984),(1417,1013430327178879136),(1418,309519165997544756919495245870),(1419,1126004373065261234),(1420,990895284665188500),(1421,139105000104124),(1422,1080980467325198420),(1423,1080981565830127687),(1424,314474553079800153584981114928),(1425,1044959369370869893),(1426,12101951378660031799304),(1427,13209264929842041069615),(1428,139104395993269),(1429,2150150845246021596846513356718100),(1430,15348186522466875359270),(1431,1148555360443285615),(1432,111225861386506744800010288),(1433,8855121781692070961176),(1434,8781650092566125265041),(1435,77078097884015240020369570),(1436,9298239956233342033961),(1437,1080943082251624489),(1438,8855391997672062066729),(1439,1080943080238358569),(1440,1139516821281816738),(1441,103669226315049890379669511),(1442,7969952822021810364549),(1443,1080969473349263401),(1444,9335101960971188109525),(1445,1720444885033402430),(1446,9408947495606255362210),(1447,11438129878859730870294),(1448,8191210140627239051399),(1449,138004548583588),(1450,38387564205347329960124424),(1451,9408947485157673500834),(1452,9408947481861890392262),(1453,13208337187768711561257),(1454,10330568534579856220180),(1455,9408979024651333779644),(1456,136354408882380),(1457,2292184664666116030800542027661329),(1458,119860593524928),(1459,1396163716596441095),(1460,1148524020469465248),(1461,8191322747111268819079),(1462,6494033124651959435400),(1463,12987016787981905797152),(1464,10330505466592283009046),(1465,1148557009710989505),(1466,12987070831176964505632),(1467,3910984495093021786156),(1468,208915598762076),(1469,972895730905170070),(1470,1711436584052031547),(1471,9408965508355497582782),(1472,136353871487108),(1473,1720444884831576111),(1474,1013431976446238880),(1475,874052166588616535034426499080),(1476,140200686092464),(1477,76773910835514902993420304),(1478,33853833920188962826453008),(1479,106113677393944),(1480,12654934865555545899046),(1481,170427591024662),(1482,1396143375564267558),(1483,31133234447846165530746900),(1484,10330559509787811454981),(1485,1135029716073300092),(1486,170437120507942),(1487,170428396429350),(1488,210015244607582),(1489,210015244501051),(1490,990910129817288852),(1491,99135754491495030974652441),(1492,1022644862607760090003017424928),(1493,99135754568059523376398344),(1494,99135754568056224505602065),(1495,227056332455986),(1496,136354543165644),(1497,15680200863405396246536),(1498,972895723387936791),(1499,68623971425745345577507974570825662468),(1500,14093884496543492988990),(1501,1720444884026376251),(1502,34714098371530974360876913147404806476809793323014),(1503,12581147889260707692582),(1504,8892262985418631422092),(1505,999919526551486614),(1506,76473450268042321884119185),(1507,981902380337037398),(1508,257520848090887012944982867976),(1509,9076798001594171441302),(1510,108202698242201285109817351),(1511,139104865722574),(1512,9335115471767049961634),(1513,9150557956290641444996),(1514,77078097884006443927306402),(1515,140203706269889),(1516,10920940922624901677064),(1517,13577312605488242360365),(1518,999917878961037335),(1519,7674638256168252850309),(1520,11363433067675876753413),(1521,2941239),(1522,9408947495606255190178),(1523,77078097884006443658944674),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1526,1004420928631717972),(1527,1121517267924459668),(1528,314468809833471633322033012780),(1529,122609976574144),(1530,1080987069898653895),(1531,1085473625552068770),(1532,1265564827913945120),(1533,29319919473846178935898120),(1534,9408965512754752110798),(1535,38387896273767753061204000),(1536,1720444885033402462),(1537,8117490733720645304465),(1538,1148557009375371469),(1539,7674638264415596716172),(1540,8892267488468502978700),(1541,1878068121400131637),(1542,6493974569610130817159),(1543,140204444549336),(1544,1121531562716569813),(1545,9076798002144061571143),(1546,421967749342159459622477478531062644752388),(1547,1117012568382750917),(1548,1148538315999994054),(1549,13208945174268498165798),(1550,16040648838),(1551,12987016787982040137801),(1552,12986944728737324933137),(1553,314474553079800153585719410768),(1554,3837386685926659637273),(1555,1139547610023633044),(1556,15680241429891131244592),(1557,14020088505352483135548),(1558,4990007617582793573196550827589780),(1559,1540298698834763798),(1560,7010550965915685666961),(1561,131957435981998),(1562,74356907868128918732193926),(1563,886403455692537632954362961961),(1564,13208377720165357969481),(1565,14093884491596093440062),(1566,279807698175895011507852148768),(1567,1085495068713197741),(1568,1540282755445891091),(1569,9076770979996407218326),(1570,140202833838296),(1571,12618036868861838041110),(1572,111225344855152483302449200),(1573,140204712829121),(1574,465523892125557326400555437718122614956036),(1575,272378244514564324466885181462),(1576,1148555360443424943),(1577,314473646385435442613838397520),(1578,1148557009912316094),(1579,15200585535083281694728),(1580,1139540463198052540),(1581,4612122917624860639254),(1582,37783101264009320020279328),(1583,65287897906426778783719557),(1584,1540278906820018201),(1585,169328817643540),(1586,990910679573217413),(1587,9150670551779957735584),(1588,1117016417411662028),(1589,139104999874753),(1590,1121526613840388293),(1591,170430141087763),(1592,140203907596463),(1593,1148539962515521686),(1594,10330505461644010897425),(1595,15089819494550180372486),(1596,8301967182757513920662),(1597,140202162692249),(1598,15385147560759206117436),(1599,3023159),(1600,981897982155882520),(1601,9408965514404019552462),(1602,9335047913926496157736),(1603,139104060408001),(1604,1148541614803255456),(1605,279807698175895012607363776544),(1606,140203706294462),(1607,140201625632943),(1608,140203907473598),(1609,140204712665261),(1610,1589788262325731348),(1611,990910679572709523),(1612,1148557009711145135),(1613,1013408883480469656),(1614,257515709381291294091886362632),(1615,8302034751047723122833),(1616,15385147574503101579341),(1617,139102986543292),(1618,9335178522162974015650),(1619,15348159470078624301064),(1620,76473413523137769741950997),(1621,972894631594926228),(1622,14020088513049064284205),(1623,140201759989950),(1624,732948758678933967724783665156),(1625,139104060465345),(1626,1085495065357164625),(1627,1135039063399170237),(1628,16108085391),(1629,1013431976714698945),(1630,869298092913451057),(1631,1013430876934627488),(1632,8302007727800557535380),(1633,9224385468831423414426),(1634,9408852905719624155286),(1635,123709823844560),(1636,279805884528888644087987830792),(1637,1085491220154261664),(1638,139104060350657),(1639,238047623168022),(1640,13577312602188096593959),(1641,140200484135007),(1642,572024229797994543),(1643,76472860107349297176690772),(1644,34155954870289456265691158),(1645,631423777755100336306609701014),(1646,15237506058024618049574),(1647,14094316844858177626215),(1648,1459217412196442116),(1649,14093884498193632993367),(1650,12544348973408069525524),(1651,37480722203628425615786033),(1652,1130524467044843668),(1653,139104395894972),(1654,61147003104704681136571173945312116802),(1655,136905708413144),(1656,314473646385412920766806695968),(1657,2576128491667288936085707345477676),(1658,8191286718314249896081),(1659,140204712886445),(1660,1022438075987951764),(1661,1585320401457225760),(1662,17614238560735380151456110419145769004),(1663,119311306506264),(1664,1121515609998917656),(1665,136349710721158),(1666,8276094660117651752209828521984032),(1667,108202698242201285311119367),(1668,136355548766289),(1669,6247145584145743035067464222392326),(1670,1148557009912447198),(1671,111225344864159682557190192),(1672,136905774579814),(1673,1008926177124515936),(1674,262470492037476332790507159556),(1675,8117526762517664243845),(1676,124833028351989302738337814),(1677,130881457479341632779501590),(1678,8302025743298779947161),(1679,262472305979671137239970709570),(1680,119687567288493311217205314),(1681,62568921720526574835605640),(1682,1396163717401845785),(1683,12101532538946816909380),(1684,20771337592410081520240228794185924652),(1685,2576175538829796645145559643267089),(1686,4686035998007800537161),(1687,1396172513494868009),(1688,8707908154466382413956),(1689,1860038328989302809),(1690,1148557009845215445),(1691,10330559516384411435016),(1692,111225344864161882050240585),(1693,89464347790445215167488017),(1694,9335137989767804338345),(1695,1711436585126027349),(1696,8707908162161353261224),(1697,9335043388883439091857),(1698,2576128492272046993798198600974340),(1699,9076798002144061571278),(1700,1396172513494843433),(1701,140202832945215),(1702,8892402629996657107120),(1703,89464347903039054343864345),(1704,1148557009710866625),(1705,38387564200849228427763744),(1706,21104030009139818081447655068085469228),(1707,1387199398966370324),(1708,12987079838376689066064),(1709,106390158108042179981795401),(1710,972894631594852505),(1711,139104060448961),(1712,8117454704923626340485),(1713,13208422760010325221414),(1714,68010121088617062100770900),(1715,4575269945379467411500),(1716,111225344837124888371527727),(1717,1787976885251268612),(1718,13208337187768711503919),(1719,14020088513049400090684),(1720,111225344837124888237309997),(1721,9076798001593164652694),(1722,119989023840511190087385094),(1723,123709890871488),(1724,10330361342607443001351),(1725,1400689311288639550),(1726,945862663279975253389777682526),(1727,10367579129515149434912),(1728,13577884560991651110985),(1729,855786744276238478),(1730,140204712886465),(1731,89464532510089730620424200),(1732,9335011874131810435112),(1733,1711436585126035507),(1734,1396145024831709222),(1735,8892402627796627103889),(1736,981897982156111924),(1737,1135026966690889852),(1738,119860593524838),(1739,16107446384),(1740,1139548158973821090),(1741,981897982156013608),(1742,119861063303365),(1743,139104395894977),(1744,8264952076524132671509),(1745,12618036865013211799577),(1746,9408920463560982921366),(1747,77077876437481676621480086),(1748,8855247886883912065045),(1749,6494042131851214160008),(1750,1950115267661439017),(1751,139103053660352),(1752,140202699489472),(1753,7674714834405489254542),(1754,9187491980683265704089),(1755,111225344837137533896097839),(1756,99135754514013029111234565),(1757,139654688219262),(1758,15089819494548301324294),(1759,2150145887743171664255145149112326),(1760,1139543211641438377),(1761,29319919473846178935914504),(1762,72844901930781155439952032),(1763,13245226163519336554518),(1764,1540282755714834454),(1765,4021867623168180912174),(1766,314474553079782138635239276582),(1767,8855513637750069002394),(1768,103670075013913113367658534),(1769,115459057173087852092440628),(1770,963853893275631753),(1771,74962293160178114966855832),(1772,1117016417277452433),(1773,111527465611576749402406934),(1774,1950163648924524585),(1775,140204444623064),(1776,10330613578272711319569),(1777,1116971878934913049),(1778,1062184593451192374615928389652),(1779,770030744179842629739735072788),(1780,1139547610023633084),(1781,9408979023551419392162),(1782,136349105725449),(1783,13208377720715449483311),(1784,123709890871443),(1785,1148555360644874433),(1786,16980090932),(1787,74961592098329422049050774),(1788,1927609368179474524),(1789,7231902889799566033029),(1790,1121502422167355432),(1791,140203907473601),(1792,3837386685926659661849),(1793,3837386685926860988441),(1794,139103322226904),(1795,9335065932723052249140),(1796,10330505457795518857223),(1797,8302025742199201210521),(1798,631424986976148924756183482518),(1799,136349844816004),(1800,3023157),(1801,16107503721),(1802,990912325283381388),(1803,2576145825548512370900123770863624),(1804,2535563671855448907461402672087084),(1805,136904231428192),(1806,4649056922774018555943),(1807,767560909431247135197869998102),(1808,51510140682745134901314672666249207830),(1809,1085491219751624864),(1810,12987016787981905371153),(1811,1148539963320828054),(1812,8892344074404938490016),(1813,38085775481295445602770983),(1814,1139547611097473237),(1815,1261089810957910024),(1816,1873567272162541630),(1817,136347025940561),(1818,1139547060267884750),(1819,12618036865012607639574),(1820,463918595274252313),(1821,1950105371922571289),(1822,4575269945379467411493),(1823,4575269946479180365861),(1824,123314344747334449559576642),(1825,9335137996365343760552),(1826,124826276857169123925016617),(1827,8191286718313780134033),(1828,1010191112170163810792387452994),(1829,812186592599899358982828531782),(1830,15089733919008555704326),(1831,108202919607636519708975187),(1832,123706333732904),(1833,1013431976714698897),(1834,124825649627337670324174911),(1835,1373656164356964396),(1836,9298167940976408625307),(1837,1657456611449176161),(1838,136905372664023),(1839,139104395993281),(1840,8117549295912521187534),(1841,111225344864155832655675433),(1842,65969227100266819955268136196873854997),(1843,135802438254779),(1844,1139528367697461300),(1845,279796513287508077533527703569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1702736c57d1abd 0x27bc40c4e6f87a2 0x441b24e7194ee 0x138c28b4e73878e) (w 0x118c0cb84b91ceb 0x327e26f8c9e9cef 0x381252ec4d914b9 0x175443b4e7989c6)) (q (w 0x133c2c6863890ef 0x47c00f842c8c73 0x261c39d8685018e 0x12ac535401f8e62) (w 0x21e62a1887894d7 0x309273dc56b1a15 0x211273ec1cd06b6 0x12bc2174e7f956e))) (q (q (w 0x1f0c741cd9d1d03 0x2a2e16e8a8a9d0b 0x113a4d3c0e7134d 0x113a743c5db0bce) (w 0x1bda744c3310666 0x1d4c2b84e8b8cc6 0x133436b45718d6a 0x17fc2fe8b149d1b)) (q (w 0x2ae61a98ab89d1f 0x1112748ca470b59 0x222e48e8ae71116 0x23e2694c2dd1a51) (w 0x2612749c41509a2 0x13ac6c8498584fe 0x4c3904e9589e2 0xc5274bc00f0012)))) (q (q (q (w 0x118c28d43158bd6 0xe561cc83949d33 0x336a26ac97109a9 0x5ac2f783d307b2) (w 0x336e0618d7492e3 0x35d60e683570a7d 0x269274dc4130851 0x1fa42e684111ada)) (q (w 0x11944414d6d9002 0x3a7e2a787de9d3b 0x304a750c2bf1105 0xf1c1b24c13898a) (w 0x2dce2628b729d47 0x3a7e2a087251d3d 0x3c00480131d41 0x3a6274bce970f76))) (q (q (w 0x68c5694e9989c2 0x14a42c18ad3834e 0x4c00488829d43 0xe1408f4ea5801e) (w 0x1ffa754c1191d4f 0x1614686880f0b0e 0xd3422247ff898a 0x3ab615e87de9d57)) (q (w 0x150c74b83531c02 0x3c00480130e7e 0x7cc7504eaf8fce 0x220a750c1a70346) (w 0x3c00480131d5e 0x45c5928ba49d5f 0x395c12b4b25817a 0x1f9c15a87e29caf))))) (q (q (q (q (w 0x18744064eb19016 0x10640d285f905ee 0x4c16c89190e0e 0x3ace2f6800f0012) (w 0x9541918183002d 0x71c1818ae10496 0x153c39f86fb1a5e 0x2400985a71d42)) (q (w 0xc0c18a4eb5801e 0x1cfc7228d2f101e 0x3c00480130b4e 0x3acc75a8ead03f2) (w 0x1cbc36a86a90cc6 0x1f9c1f685030e76 0x4c0048eaf0e7a 0x3ace4058eb1001e))) (q (q (w 0x159c2fc8c530e7d 0x259c3158627101e 0x3ade00780090026 0x1bdc36a86a91d69) (w 0x19421783370fd6 0x1c1c37d845d0832 0x203475084970a9e 0x1f9c1f685a71d6e)) (q (w 0x4c0048eaf0e7a 0x12344058eb1001e 0xa5c74587ea9d6b 0x19421780bd066e) (w 0x1bec22e841917de 0x3a8424b854f0e0e 0x3abc39e85a7101a 0x9fc00780130012)))) (q (q (q (w 0xbdc2468eb11016 0x3a2e3f38eb505b2 0x3a2c281892f1d65 0xafc3dd492f87da) (w 0x14ac30783489d17 0x68c004854115a6 0x3a2c4978eb1834e 0x3abc39e880b0fce)) (q (w 0x24be00780130012 0x2f5a759c2f70ce9 0x3c22e844f183a 0x220c75ac5ef0832) (w 0x3c00480130e7a 0x3ade49784c50fce 0x1cfc37d8e031d2d 0x4c75b880b0a9e))) (q (q (w 0x3a842a0800f0012 0xe241464eb78b4e 0x7f42f68b03034a 0x4c4418eb98832) (w 0x133439e800f0012 0x240098eb7101e 0x3ade49784c5001e 0x1bec74f8afb14a5)) (q (w 0x183c227854f0696 0x161c40585ed08ba 0x1cf420c873f1d2e 0x24009880f099a) (w 0x3a7e49784c5001e 0x7e440583130629 0x3aee1828bba862b 0x169c75b83151d3d)))))) (q (q (q (q (q (w 0x19475643158fce 0x2dcc4074e9f9d16 0x296c4074b73899e 0xc1c58a4ead8992) (w 0x3af64a3876e9d6f 0x243619c85691219 0x3a7e3f38e9f1d49 0x24dc6de80ef0235)) (q (w 0x270c4f08d7506f2 0x1dac3af87630d0a 0x14b42b387ff0b5a 0x20043f481a70346) (w 0x3a7c18a87f307da 0x2dcc7568eb11d16 0x3abc39e8ea50bda 0x24bc00780130012))) (q (q (w 0x3acc1a44ebf8fce 0x3b0600487e7062a 0xdf44f0833906f1 0x1fa42d68ebf0ec6) (w 0xc543f983ed1002 0x2dcc7568eb11d3e 0x1f9c757873d0bda 0x24bc29687ff0ace)) (q (w 0x69c0d18ec10e7e 0x3c00480131d4a 0x203c2d18bd68fff 0x159c2c18c2306fe) (w 0x20340fc81f30b4e 0x3c00480130e7e 0x81c5cf8d6c83e7 0x270c61c82a715c2)))) (q (q (q (w 0x173436a86a914ca 0x1bdc37786ed0ba2 0xd243f5812f0726 0x71c0f9852d066e) (w 0x125c2a786fb0e7e 0x3ac43ff880d1d42 0x3abc39e8ea51d16 0x131418a87f31d3e)) (q (w 0x4c2d387e7125e 0x69c0d1800f0012 0x31820d1c7ef07da 0x2fc34e41f39506) (w 0xc56259843683f3 0x7f475c84d90519 0x6962f68419034a 0x335a0fec4e11d69))) (q (q (w 0x1cf40fe81a514ba 0x3a5c15e86fb1c06 0x108c233873f0a86 0x2438181a30ff6) (w 0x2bba0d2c013001e 0x113c75181fd830e 0x160e5938c14851b 0x29ea34ec2cb01de)) (q (w 0x17c4271828d0bbe 0xaf4299873d0bea 0x1fec0d382b50006 0x4c00780090346) (w 0x1a720d3c1a50fe6 0xaac57089191516 0x1aa433189c31a5e 0x1fa438987090daa))))) (q (q (q (q (w 0x71c74b85431002 0x123432d453384fe 0x10344db85330852 0x1bec4068703051a) (w 0x169c0d38ea10a9e 0x32413f84610bda 0x68c3fd82b50ede 0x1cfc74b81a50fe6)) (q (w 0x138c00780090026 0x1fda0d1c1a30ff6 0x153c37d81a31c06 0x150c74b81a71d42) (w 0x242d387030e7e 0x145a0d1c013001e 0x12cc28b41a58742 0x4c0d18720834f))) (q (q (w 0x145a0d1c00f0012 0x12cc4d3428d8946 0x240d188828a67 0x32220d1c00f0026) (w 0x118422745f1830e 0x4144e0469d8bda 0x17b444147e988c6 0x1ffe249861c8fe7)) (q (w 0x2d62400c95308b1 0x20362f783330662 0x2432407cc3b0e7d 0xcc4400490d8936) (w 0x1152400c4390666 0x68c19983310fe6 0x1952497ce9d020a 0x10ba4a9c0c1018e)))) (q (q (q (w 0x68c38249a78966 0x27060e28cb08e0b 0x1de2532c45d0865 0xe341c38b65056a) (w 0x2d9253dc1a30702 0xe341c08387056a 0x15147224a838346 0x131415e86fb16b3)) (q (w 0xe1c3bc873f16ca 0x2dce0d18381071a 0xaac0e382bd0df5 0x248c5b9845901da) (w 0x1fcc5b283330662 0xe341c387790e7e 0x1dbc13f81a30702 0xaf45b24b7394f6))) (q (q (w 0xe341c387791913 0x242266bc1a30702 0x242636886d50e8e 0x24d422e8a6d0e0d) (w 0x3b407980ef08aa 0x9fc19286df0556 0x34de0328d36864b 0x3b422e87030e0e)) (q (w 0xccc19884591d12 0x35b426289089adb 0x1bec2a281c7064a 0x2dcc33d86bf19ae) (w 0x1d641998331060a 0x1dbc39f87f3125e 0xe341c3877914f6 0x1a72192c1a30702))))))) (q (q (q (q (q (q (w 0x68c199833109c6 0x1b5415a8ebc8fe7 0x1154076880f0f2e 0xc945b283330662) (w 0xe341c083870bda 0x18e4300492f8346 0x261c4a78c3b121e 0x20ca300c7310e5e)) (q (w 0x125c0a8872302be 0x30842818017091a 0x282c07982d90c02 0x1b5433189471232) (w 0x32413f83ed0dbe 0x203a00bc1a302f2 0x3ac00b815f8f2e 0x1c0c3838a830ede))) (q (q (w 0x24bc232845d0eb2 0x1fcc689832516ca 0x68c1c68381070e 0x251c36a815e802f) (w 0x11640768a830ede 0xc941998331002e 0x24da00bc1a30bda 0x10b408d841300aa)) (q (w 0x13fc4c386830852 0x251c49586cd0da6 0x2a0c3b740eb8192 0x1d64381870701d6) (w 0x3a2440080ed08ba 0x131426484cf08b2 0x17b43f98d13002e 0xe1c19983310dbe)))) (q (q (q (w 0xc940d18381071a 0x57e22d842e802f 0x140a00bc0171105 0xc3401f4325892e) (w 0x17a42f782b50126 0xe1c5b28333066a 0x17bc0d18381071a 0x27d2049c0170e5a)) (q (w 0x169c27a844f0bea 0xccc198832f066a 0x18140d183810bde 0x5e00b872d0126) (w 0x1a72049c4f51be5 0x5c441430d89c2 0x320415f8720802f 0x5c5e380f70bd3))) (q (q (w 0x68c1c683870702 0x14b410a82168c03 0x34dc2f44215843a 0x1bec395871f0d0a) (w 0x169c4fa854f0e7e 0x1dbc207832f066a 0x2f1c00187051506 0xe341c08387002e)) (q (w 0x322210bc6010346 0x68c1c68381070e 0x17a623389a6843b 0x1d62300c46b1ab9) (w 0x1cfc1a986011c02 0x2f1c2a48333065e 0x87437d8705002e 0xe1c1c082170e0e))))) (q (q (q (q (w 0xc5200bc1a3071a 0x5c441421788d2 0x87626f813a802f 0x145a18ac4d90275) (w 0x17242214381832e 0x109c5038878871b 0x7cc48c4443881e 0x24b431041f3881e)) (q (w 0x172c2e88a3e8c03 0x187214dc6610536 0x125c47b46398b8e 0x10dc63689448cc3) (w 0x126428546df8862 0x370a382c3e70df7 0x8640ce472380ca 0x2a5a108c1f10422))) (q (q (w 0x1fce07b872d838e 0x27a400c27f1529 0x63c407c0a7079a 0x152c2ba8526925f) (w 0x71c1a9853c928b 0x27d61c68618934f 0x28fe26583df154d 0x1540e686650239)) (q (w 0x248c70f89468ccb 0x299253dc2dd0cf6 0x12f42174a658832 0x12bc7394a839b3a) (w 0x128e28b851b0946 0x2a561e883d508a1 0x2a54bc06517b1 0x38a25b2c4bd0956)))) (q (q (q (w 0xb6c4544b73895e 0xd761dd835c97b3 0x16c2069c17501a5 0xfd428945b189b2) (w 0x31b62768d9c9877 0x85a640c4ab0861 0xbc465b421781be 0x81c102829c9913)) (q (w 0x35761d08d9099af 0x3642660c3411981 0x20f26b6c3fd07ee 0x38626e1c1e1038e) (w 0x12ec2174e038b1a 0x18fc2758d9d1b22 0x117442385eb18aa 0x31ec1614e298832))) (q (q (w 0x1f8c2a78e290e1a 0x20d2161c8470c1e 0x31ee3df88111c72 0x20f44178e7f057a) (w 0x3432161c2c31072 0x12b46c884f10b3e 0x25644ca85d305da 0x39a4302862d0fc6)) (q (w 0x2d5a4acc8470586 0x3a5462a8d0d048a 0x17ac3f1857d0afe 0x256442382c31cd2) (w 0xc7c1e5851a8587 0x374448489c692b3 0xa7a4e3c1c70a8a 0x21247468843097e)))))) (q (q (q (q (q (w 0x211c21c8e690586 0x315651e883d106a 0x170c56d83f91b21 0x1ec1ff8c089ba3) (w 0x37440bb859d1b22 0x32c434c8bea9ba3 0x20fc41881c71c8a 0x278444b833b0672)) (q (w 0x1dac3af87630d52 0x20f42a385670b5a 0x204415f87bf00ca 0x21243cd8837147a) (w 0xbac42183ed0586 0x38a641a884705ee 0x1556191824b0aa9 0x297e36a874514bd))) (q (q (w 0x18d43cb8791038e 0x1dac7314e458606 0xc8c2aa824b0d52 0x18942fc81791c8a) (w 0xbac421879b1c52 0x20f42a382c31092 0xafc3df806505ee 0x28f44088835108e)) (q (w 0x183c2918ccc8aab 0x106425f842f147b 0x20e4423855508ba 0x1e7a2aac82f18aa) (w 0xc844174c559b1e 0x210c36b84c50a2e 0x119c2588e2d1bd2 0xb0c42488391cd2)))) (q (q (q (w 0x155441d8847106a 0x326c7038e748587 0x211c2f685f70a9e 0x20ec55a82c308c2) (w 0x12e465f4ccd8aaa 0x17dc2a78c9b199a 0x2ad416185ed08c2 0x20f442385551076)) (q (w 0x1dac3548dc28587 0xd9434e45558b6a 0x35b420f83151937 0x1e7c0cc8c9f0a36) (w 0x1942f6855504aa 0x15562a48ab50f7e 0xfc428d81990f3d 0x1e6c2aa4ccd87ba))) (q (q (w 0x210c66682bd1022 0x145c1e38d5c8aab 0x182c34e831f0a36 0x1384321863d1276) (w 0x20d42718554999b 0xc322aac5a708c2 0x11842ef8a87183a 0x2564320430d89c2)) (q (w 0x11842f6830d17fa 0x17b46668ddf09c2 0x155457f430d88c2 0x155623085ed0bee) (w 0x155441c8ab518f5 0xc8a2aac2bd107a 0xf4c0fb49599406 0xf4e1dd84d483ef))))) (q (q (q (q (w 0x280e2de82630b49 0x2ad6397894f1ba5 0xb0c2fd84970a06 0x17ec55a4aff87da) (w 0x2bec29f4ab58586 0x33362a38a5318f7 0x3576397894f15d5 0x140a57bc4cd15ed)) (q (w 0x35b624b89fb93f6 0x5bc3f283f317f1 0x363e71c883c97f3 0x1efc15e8811106a) (w 0x20e46e1c845057e 0x381e17283229ba7 0x346e3c48d1b0ef9 0x2d32714c2851151))) (q (q (w 0x374c3f18e2d89ea 0x190a722c8450bd6 0x30f2734cdd309ea 0x20d441b8549092e) (w 0x113a745c2c308ba 0x17ac32085df1866 0x5bc1f98e8b09ea 0xfa619c5851086)) (q (w 0x30cc3cf88670c1a 0xaf44088e69047a 0x20ec72285eb0fc6 0x1efc4228dd3061a) (w 0xfe189824b1cfe 0x2fbc68d8d6f106d 0x4f40a28545038e 0x91c0768169107a)))) (q (q (q (w 0x161416c82e518e6 0x190432183230bf2 0x1f8c18984f502f2 0x20ec72288430bd6) (w 0x21141618dd3061a 0xfe4228dfd007e 0x2dda09ec2551a75 0x1712186c305060e)) (q (w 0x2a6c2814a039406 0x21246778843156a 0x370c41c85ed007e 0x13cc6364a9b908a) (w 0x3643b78107156b 0x10645f7842f18ca 0xb0c2468497106e 0x1e5c52f87908edf))) (q (q (w 0x94c2d74a5f8c6a 0xfac3c28bf10eca 0xc1c58a8c230c32 0x1e6c2a28a5f060a) (w 0x20f40e38cef1086 0x1dbc54d84c9099e 0x20446e188390bda 0x17ec41f8831057a)) (q (w 0x2114161803f1092 0x1dbe15e88448b5f 0x1efa3c0c781120d 0x117423588391b1e) (w 0x1dbc40888450b5e 0xb64388879e8f37 0x24b439b861d1842 0x21242fd878f0f2a)))))))) (q (q (q (q (q (q (q (w 0x1e6c41b8497007e 0xc3254dc8450586 0x1e7c0b78933041e 0x20dc41f82d90e22) (w 0x1efc54d86370f36 0x211416185fb057e 0x3152619c03f1092 0x30cc6b683dd07de)) (q (w 0x17ec54d8c010b0a 0x17d43cd88370586 0x211415f87bf0b5e 0x21aa54dc03f1092) (w 0x14045f58b711732 0x4e40b44c3387ce 0xb946e8808918ab 0x1f8c13c81830e22))) (q (q (w 0x31b40b7879e98db 0xdc42a3835e9a77 0x36f449b86eb175a 0x2dc408f8a9101de) (w 0x1cec399868513c2 0xd7e03283ef0a16 0x34ec1af8c6d0f3d 0x2a6c26284c9099e)) (q (w 0x17d424b883f1062 0xfc4248d2d0b5e 0x1efc161879b106e 0x1dbc4088845057e) (w 0x18d42b387dc86e3 0x19ec496894f0c32 0x3642375c5fb0cfa 0x57409c8db307fe)))) (q (q (q (w 0x1f8c4b080791782 0x29023eec31f063a 0xd2c22c85e30422 0x3bc07989370cba) (w 0x53405e811b01da 0x17cc2fd80790fba 0xc6c03284fb08e2 0x133c26484c5063e)) (q (w 0x1bac61987e312c2 0x17d41b88303063a 0xafc3df82c3092e 0x20443cd8837108a) (w 0xfc42485af0ede 0xd7a32ec831107e 0x133c32e879f02de 0x204441f88310992))) (q (q (w 0xafc3df84970ede 0x20dc01f88491a5a 0xd7e42282c30f36 0x1cdc30c8cb50a05) (w 0x241c3c78795125a 0xdc4181831d06be 0xfc42485fb0bea 0x1e6c41b84970b5e)) (q (w 0x1c421afc8450586 0xd7c41a437185b2 0xb0c49c883c86bf 0xcec4e089368cbb) (w 0x1aa44f08a0b112e 0x19743cb87910daa 0x15ac5f58bf10d32 0x20fc41886190ad2))))) (q (q (q (q (w 0x1942a483ed0bf6 0x133c26482c3092e 0x2c544aa46eb95fe 0x197418283070c62) (w 0x133c375877d129e 0x20c424b8aff0992 0x15241f682c30bf6 0x94c2db42c39022)) (q (w 0x20e4746883c8cbb 0x20d4161883708ba 0x212415e82bf0f7e 0x210c2d78845007e) (w 0x152432e42c386be 0x133407b878086bf 0x2d7453e894a8b5f 0xb0c2aa883a8cbb))) (q (q (w 0xfe422803f1092 0x23aa161c33b1961 0x142a2aac2631682 0x26741b246eb992a) (w 0x39cc228476f9832 0x16c02a864e8f37 0x104c45482aa8f3f 0x373c32347bf8ba2)) (q (w 0xd5c1a789368c8f 0xf1c49d891a8fbb 0x106422747e38796 0x5a2408c5ed08ba) (w 0x2044261483182ee 0x100c5fa8389106b 0xf1c41a48378742 0x2c0a41ac3a10712)))) (q (q (q (w 0x37aa41cc38909b2 0xd2c29c483b8bde 0x20f620685cd089e 0x166427885ef13d1) (w 0x210e19c8a7e907f 0x140a2cac5950c6d 0x109a31bc4cf07be 0x2d12422c0c705f6)) (q (w 0x13144f3484981c2 0x23ae22a84530696 0x41c29080b30661 0x12ac50440b39022) (w 0x55e0ab809e8663 0x31d249dc4ab1c29 0x214051494b82de 0x219c1728a54933b))) (q (q (w 0x184537426184c2 0x28263058bfc9383 0x27a2520c3471749 0x18143208ca5048a) (w 0x31940598bee94ab 0xd8253fc41908ba 0x18c0b843618216 0x2bfe67f84309537)) (q (w 0xeae01783ab0691 0x360a581c4cd1751 0x2d160bb88670616 0xa425d4ce710235) (w 0xa4621584290732 0x201a39cc0170e71 0x6dc2c041a38346 0x1f2400187ca8b03)))))) (q (q (q (q (q (w 0x206c001881c900f 0x27bc5a381e0975b 0x30ce6ce85269833 0x31b645680031179) (w 0x327a63ac2cb1b95 0x10047294c9f8332 0x14242488cfc994b 0x10b265accfb0a0e)) (q (w 0x8cc6004845908a 0x4dc0b44cfb920e 0x34ee13080a699fb 0x3a6253ac18914e9) (w 0x107c18a4d6d832e 0x1f8e27887e2862b 0x2d22198c41b0661 0x13dc4b84b498952))) (q (q (w 0x15c62ab857092e3 0x31d21e4c3c91069 0x15643ae48358aae 0x31d60d18da68ebb) (w 0x2a5a51fc34d147d 0x63c1304a978a8e 0xca6194878c84c3 0x269a3c6c5431c2d)) (q (w 0x43c5d449a78a8e 0x30b61e78c2c9753 0x19924dbc0cb136d 0xcac3df466581e6) (w 0x15742ad895a8657 0x1f6406488468abb 0x256e00587388f7f 0x1bfa6b7c139026a)))) (q (q (q (w 0x36f2374cbaf0dd2 0x1bfe08f811d01e6 0x15432b8dbd0ac5 0x25ca2b1c6ff00b6) (w 0xbf40aa46ff81ee 0x2e540ee42fd8972 0xb3416582a8972b 0x15cc5a98b1a859b)) (q (w 0x12cc2338c449b07 0xb9403c8152988b 0x325a6c7c30f12c2 0x152c0ac4c9781b2) (w 0x11041dd84d69b23 0x248c48e8c611a4a 0x71c1ae4da781ee 0x3184220849b0926))) (q (q (w 0x24742148b670556 0x19f433d89871246 0x32413f80f7081e 0xaac0e3889286bb) (w 0x370e07b827f1246 0xa440ea8de718dd 0x370c35f870914ae 0xd74471811b00b2)) (q (w 0x103c43288950192 0x756001889d01ee 0x2064148c2bd109d 0x20640ea825086bb) (w 0x2bba128c89b109e 0x16b20d2c4e3034a 0x13746ca48e38ae2 0x119c25c8cbf0a2e))))) (q (q (q (q (w 0x22d400188a511ae 0x370e0a38de898df 0x119c3fe8c6f184e 0x22d400188a511ae) (w 0x1ff46e1851c8ffb 0x229446b84670972 0x235c61388b50006 0x1ff645a8003114a)) (q (w 0x177c2718a871935 0x118425c83a30c46 0x12e46634c6f86fe 0x381264dc7fd08c2) (w 0x326c6378d9509be 0x1ff63fe846114ba 0x17541bf8a8701b5 0x1ff446b40db8bbe))) (q (q (w 0x2f0e0ba8bc28ffb 0x13741464c6f89de 0x23640e38ae0851b 0x2ce66c888ef1672) (w 0x34da64dc7e30a35 0x25e43954a7d94fa 0xaf44304979881e 0x297a6e1c82b198f)) (q (w 0xab26e5c1c70b0e 0x1e6a6e7cae10d96 0x138c3cdc1fd034a 0x13ec07685b112be) (w 0x3a046c945b190c2 0x327c41c84191b3a 0x1a0c69b8b39115e 0xaac36886d30d4a)))) (q (q (q (w 0xad4423827f0b62 0x38e445f85ed08c2 0x71c4308ac50fb2 0x16c646c889d1b86) (w 0x330a41cc5451661 0x5bc3da495f8272 0x1a1439d8b028f6b 0x71c5954b038cf6)) (q (w 0x2b143df4b2b81ee 0x2ce66b586aa9663 0x23e2562cac50fb1 0x2cac5624cc39a42) (w 0x2cc4479888511ca 0x2364423882b11e6 0x271a385c8f30e16 0x191a423c0f7099a))) (q (q (w 0x1902323c60b0272 0x23ca442c60b09de 0x3522385c70b198e 0x104c49b49c78ba2) (w 0x2cc621684290822 0x240a663c20503c1 0x3c408f490380ca 0x21cc37d40f18232)) (q (w 0x22e426584c706fa 0x22e62668cfa8df7 0x14ea67dccf31801 0x2eaa6a4c58b0386) (w 0x2a7c1544bab869a 0x20ba54fc923123a 0xd0c21b403f807e 0x17446e38b5a8687))))))) (q (q (q (q (q (q (w 0x109a417c9a70b9e 0x279a6c9c497081e 0x34fa4f3c3df069a 0x34fe3a9837d0ade) (w 0x1a6a554c0791551 0xeac110485b90b6 0x317e06e8c5e9b87 0x371e11282290a7d)) (q (w 0x126428183970c31 0x374619c8896872f 0x149c29681b50aa5 0x37461f38dd09ba7) (w 0xde21afc56b06bd 0x3cc7044de780b6 0x28261c48a089bd7 0x395a6fec24b17bd))) (q (q (w 0x8262d685b50412 0x70436a86a91729 0x38166748c6a972b 0x292a178c2f1007d) (w 0x1fdc17243998732 0x2c8624c8b209497 0x87618a821d0021 0xb42704c6a91961)) (q (w 0xb463018285060a 0x5dc0b481411811 0x9846d54e158112 0x12ac5614e1785ca) (w 0xa8c27b81689587 0x50461882e49c8b 0x18dc5984c3182ee 0x395e18782e49ca7)))) (q (q (q (w 0x219c136896119f9 0x2c3e5878aea9cd3 0x38a21a1c4af0685 0x14dc2b04287850e) (w 0x38a615a803e8a6f 0x10a2738c4eb1411 0x36439c4e7f892e 0x3240cf4e8181ca)) (q (w 0xaac5d78e1c833f 0x3dc69282dd15ee 0x103c24b827f18c6 0x1c2438986630daa) (w 0x6725d7c0c919ca 0xc744b0830f0aee 0x1e8c33d8de0833b 0x1e9270ec4cd01ee))) (q (q (w 0x22340648497146a 0x159c70e888f0c1e 0x1e9c09b82d704f6 0xa3c191871117ee) (w 0x152c2fd88190fde 0x2a2c1cb8a4c85af 0x1cbc1ac84150c36 0x28cc518877d0d7e)) (q (w 0x223c26680f70f46 0x21940cf888d0c1e 0x71c2fd827f112a 0xb640ce82d6946b) (w 0x224c0e3854b146a 0x206471488990fde 0x16e413d42d78c5a 0x32bc30587c28b73))))) (q (q (q (q (w 0x2b6c2bb8311071e 0x1fbc59b85bf0b86 0xb9251ac54b0bd6 0x179458b4b378fde) (w 0x9bc5fb85b9145e 0x166c3f7828f0646 0x28d42cd8b370626 0x226416b889f0a96)) (q (w 0x1f0a16bc2bd1c52 0x12ec2df85c50796 0x390c2aa85730952 0x1fbc0ea888d0a96) (w 0xbdc17545b99032 0x16e4447860f0f87 0xb5c44e82bd0a96 0x207216bc8991c52))) (q (q (w 0x32b22dcc81b0c1e 0x1f1a3f7ca8b1396 0x2d3216bc2bf05ae 0xaf41284a2f898a) (w 0x119c230888d111e 0x32fc26e8e84946b 0x30442ec84b30cb6 0xaf42a58251111a)) (q (w 0xb5c3e38891146a 0x223a128c899057e 0x224444c82511b22 0x206a128c17905ae) (w 0xb5e40f881d175e 0x257a51ac90116e9 0x2c9c11a495f89ba 0xc1c11685930396)))) (q (q (q (w 0x2c5e16d8c62846b 0x38f20d3c193034d 0xaac15482cd0456 0x59c1eb8162859b) (w 0x157e141855e87af 0x2c62593c2f70e21 0x5e41318bf705ca 0x2c6624c8d5484c7)) (q (w 0x1592026c04d02d5 0x281414a4565818a 0x1e5c3c886630e32 0x281c2164a0599c6) (w 0xa5c05f8d0a940f 0x32b61e58402966f 0x23321a2c3450015 0x2a8c00b4ce38b62))) (q (q (w 0xe946564d0b9a2e 0x285650a89a4874b 0x2fba656c3fd0a39 0x304c5374d55897e) (w 0x19447580ed0e46 0x12b426089d091d7 0xc5d7870a93a3 0x126c2498da69827)) (q (w 0x200432e867b0356 0x1c2c20780b51a6e 0x197606480f70006 0x33960018ce50e15) (w 0x20b26d3ce590299 0xadc01f4dbb9b76 0x317c0348332856f 0x131c6e44e1d8256)))))) (q (q (q (q (q (w 0x106422e842e9b93 0x3a167558c4c9cb3 0x34941558e2b052d 0x9fc07b86d30d8e) (w 0x3a2e0458b6c9c57 0x27ee24885fd13f5 0x35544d780e5002d 0x234e22688d29d2b)) (q (w 0x68463b86e51661 0x2d44c38c0b065a 0xaa414382ac8343 0x1bcc0334287816a) (w 0x6346bb851680cf 0x2d416e8bd89817 0x2dee0828b7a97b3 0x5a220dc41b1901))) (q (q (w 0x2af263bc089062e 0x320663b814d00f2 0x20424adc01112b5 0x129c4ad4e99898a) (w 0x256a253c4b71be2 0x644656495b802a 0x21542308852995b 0xd344908baa9be3)) (q (w 0x94442749218996 0x3a7622e888e9757 0x1e5430c8eb70c69 0x3aec2fd80b50f0e) (w 0x3a7e384894f1376 0x256a74ece9d1119 0x18144048627090a 0x3a964c38b309d43)))) (q (q (q (w 0x12b625684c112b5 0x3aae36986830235 0x12ee25484bb12b5 0x249615589251a6d) (w 0x2d435788a910d6 0x2a245d44ead84fe 0x2ea60c381a49513 0x3abe40d81f31039)) (q (w 0x2dd2758c58d17e1 0xb6c1954c95992a 0x248c48c8a8b1cfe 0x19f433d89b1130e) (w 0xcae064827f1a6e 0x24063d289011c49 0x1c3c49b86f30fd5 0x18dc2818b310992))) (q (q (w 0xaf440d4eb587da 0x186c4e58c629d6f 0x105c24086529397 0x20040d6819b0652) (w 0x1abc3598e650d16 0xaac0e0891d016a 0xca613f80f71246 0x6ac54589d31a9d)) (q (w 0x256a240c54904a6 0x32b428b8cbf09b6 0x217415e88268ca7 0xb74106861a8d17) (w 0x9fc5458328841b 0x200675b88508653 0x146a70dce1b103d 0x4242294e65831a))))) (q (q (q (q (w 0x42c39044218842 0x17b457a4eb78212 0x138c36b881c95eb 0x35d47294eb9898a) (w 0x1da44c389c30e6e 0xfb42d687610ebe 0x208c4138e130b0e 0xbbc01f4e539042)) (q (w 0x25141cf85c49d7b 0x2f546cd8bf70aee 0xc4c44285dd0c1a 0x1f7c04984f51bfe) (w 0x19bc4854bd58bd6 0x37940e5833b0d8e 0xb6c16e8a1712f2 0x3abc207870b0192))) (q (q (w 0x208c40a881b175a 0x20741a980f704fe 0x1f7c51784449d5f 0x1c444b782e4945f) (w 0x34941558303037e 0x38a413c80f704fe 0x1b54342894b0f3a 0x17ac3ef8a2f0e3e)) (q (w 0x169c128882106a6 0x25be40f881d01ee 0xfc757854b1821 0x17ac410896f056a) (w 0x25be4c685a704a2 0x25be4b7854b17a9 0x914123832102d1 0x1694242848705d6)))) (q (q (q (w 0xe841e58d9b190a 0x15cc2aa85c50b7e 0x1f7c415854b053e 0x28d408f424592de) (w 0x1e7453b83ef02de 0x194416c819d0e22 0x263415a803f0192 0x169c12887df092e)) (q (w 0x152c122881f12de 0x73416c8b36848f 0x9fc519820d0e22 0xad44a5803f0f3a) (w 0x6743428663125a 0x158407b871f0e2e 0xafc26683530f7a 0x20542a582470b72))) (q (q (w 0x169c12888210fbe 0x207c4b7882d0bf6 0x12c414f4245848a 0x108c6c88eae848f) (w 0x9142d382511042 0xa7e15a803f131a 0xa345b98e231b35 0xa7c40d84671ca2)) (q (w 0x3ae44164245848a 0x3abc23381a709d2 0x10e44c682b5007e 0xa7e12288271042) (w 0x121623084a31021 0x3b42068c9f1511 0x2bd4228844f1b36 0x17b4230898d0192))))))))) (q (q (q (q (q (q (q (q (w 0x3a8a243c2b5007e 0x206c2438e73062a 0x2ea428b848d090a 0x17b423081fd09c6) (w 0x20640c3829f103a 0x17ac26d8a08853f 0x128e32c88de890f 0xb7c1ab80c91661)) (q (w 0x389412b81ed1b8e 0x1d9439b861d1a1e 0x1e544c3892d0e8a 0x161c3c787910f26) (w 0x150c611856b0bf6 0xfb424b84a3099e 0xb7c5f8893885bf 0x13245f486bd0db6))) (q (q (w 0x15ac2b484a3099e 0x206c3de84971846 0xfb440e845d08ca 0x205440c8e8d0a86) (w 0xa7c40f88211046 0xb8216fc245104e 0xb8631a82cb0db6 0x359c3878b830571)) (q (w 0xb8435b8339085a 0xae631a82cb0192 0x205415c820f1ca5 0x13243e985431046) (w 0x161c14f881f15d6 0x32412288271042 0x343c71d876a8573 0xbdc0bc83230496)))) (q (q (q (w 0x209c2a1829f103e 0x20ac15c8821048a 0x20842c386350606 0x38a415cc245104e) (w 0x1ef422e881b05be 0x207c746881d08ca 0x9144138821053e 0x82c6688d6685c3)) (q (w 0x1d9414c82970a76 0x1c2438786631386 0xfc06484290e26 0x171c2e48603056a) (w 0x161c41182e10b96 0x206c1f6854305be 0x207423287bd08ba 0x208414f881f1d1a))) (q (q (w 0x158a170c245104e 0x13fc26dc76b0d0a 0x1f4c57585ad151a 0x189c31585f90ace) (w 0x2054170848d05ee 0xb7c41585871046 0x117440d83ed0a86 0x3a3440e84650f7a)) (q (w 0x209c410829f103e 0x123464342e1848a 0x32408a8eb48b73 0xc0c0758a0b1aea) (w 0xbdc15a8323007e 0x142c31b84c902da 0x92c2b385b90a06 0x1d9439b8d0f0b5a))))) (q (q (q (q (w 0x1e4c3ca86d50e8a 0x1ef417087970f22 0x207422e84651036 0x208c746854307da) (w 0xa7c40f88210b0e 0xb7c4158245104e 0x4566c480eb9032 0x393a16fc5691c95)) (q (w 0x3dc630844519a6 0x20b438c87450626 0x117440e835301d6 0x2064709846b0f7a) (w 0xb8641082451036 0xfa32cc4c517ad 0xe3c2fc82b511a6 0x140c24884990626))) (q (q (w 0x16142c585890cb2 0x3ac41688230b5a 0x384c08a882b07da 0xa7c40f881b1032) (w 0x20544108245104e 0xb843b187330f06 0x13dc2ee8c32822b 0x2214321838f0bea)) (q (w 0x3ac41685eb0626 0x196640d81150ace 0x350407b851f189d 0x2e2415a85f505e6) (w 0x20741a980eb105a 0x208423587bd08ba 0x343c12581150ace 0x207c40c86590b0a)))) (q (q (q (w 0x384c1708763053e 0x1c6612288271036 0xad42fa82f30c91 0x1c642628b891be6) (w 0x19642c28d0f0496 0xb843b181150ace 0x91441388191c26 0x3ac416829f103e)) (q (w 0xad416b803e822b 0x108c14f82bf0f7a 0x454001882b0872 0x192652d882a85c3) (w 0x20740758a5b1059 0x1a6c43d465985c2 0x198c4b7c6550e33 0x325439d801f01de))) (q (q (w 0x3241f68b750cca 0x219a517c49704fe 0x1e7451ac0930c1a 0x28bc0b6816f0646) (w 0x20ac0cf831305b2 0x1ef415a803f0cb2 0xb8440e881908ca 0x2054075882d022a)) (q (w 0x91441388210fbe 0x2e22075c29f103e 0x21cc0ad4115946a 0x288c30c84110f0a) (w 0x104473f415b892e 0x128c3c78873130e 0x56c2b48be911be 0x1acc33886bb04ae)))))) (q (q (q (q (q (w 0x161c2fd8cd50d6a 0x205416b8115105a 0x108c41087df1046 0xb64064879d092e) (w 0x209c0cf82db05ba 0x45614f881f048a 0x38a20adc2ef0c5d 0xa7c40f816f022a)) (q (w 0x28bc40c4115931a 0x4544c682b5007e 0xa7c40f8821102a 0x206208ac245104e) (w 0x18643c387371452 0xb8625e8e5885af 0xd2c48d8d9d1b36 0x28a439989e105be))) (q (q (w 0x39c416b881907da 0x17dc2a088270832 0x24c216bc5eb1036 0x336462d86fb162a) (w 0x1b9c16b881d01ee 0x209c41188150d6a 0x1b5450742d79042 0x28a461e873b044e)) (q (w 0x162c0e5881907da 0x17dc2a0882705ae 0xb6c16e88210bd6 0x207426286fe85af) (w 0x1724177c0931be6 0xa7c40f82d70bf2 0xad401f898d048a 0x207a16bc11501d6)))) (q (q (q (w 0x17242fc829f05de 0xfb440c42ef931a 0xb5c17789fd0c5f 0x914413829f103e) (w 0x336473e8d1485af 0x2fc5f7881d01ee 0xa5414b8021017a 0x9fc4108823102a)) (q (w 0x47c1c2881885df 0x10c437e80bd0d82 0x1a0c39b840d0772 0x1afc36389c30eda) (w 0x1504411881505de 0x234a1c2c27f1042 0x1d2c3c483b91bde 0x363458446598e76))) (q (q (w 0x29fc40e46e78396 0xf8c53384c50996 0x196436a86e7134a 0x185c16e82db148e) (w 0x1f7c4118815070a 0x124424685411042 0x368c40e43858932 0x131448e865994fe)) (q (w 0x291c2d68a670ebe 0x205430b82dd05b6 0x124424688210fbe 0x1962373c3ed0932) (w 0x247439b8509098a 0x1b9c17786bf0d8e 0x1f7c2e6881907da 0x124424685411042))))) (q (q (q (q (w 0x18bc28446598932 0x80c1888805098a 0x1cdc6f783b9134a 0xbbc35f86c71386) (w 0xe142fc85ff0c2a 0x123424884990cb2 0x1f7c411881505ae 0x914413829f103e)) (q (w 0x17ac2fb8541131a 0x206c15a803f1042 0x14b216bc0eb022a 0x10bc55585e3037a) (w 0x22405183a3073e 0x98419182f305ca 0x375405242ef80f6 0x32bc53f816b1cd2))) (q (q (w 0xbbc6cd84f70116 0xad415f87df192e 0xbbe535831301d6 0x32bc0b48e690285) (w 0x12f46cd84f70116 0x1e741898a6b05de 0x263416b816d02de 0x206c14f881f0fbe)) (q (w 0x52c1914143822a 0x131431784a28297 0x1e74045814b1cd2 0x91441388210fbe) (w 0x50c416829f103e 0x12ac25e8d9b091a 0x1ef20a5c1151036 0xa7c40f816f057e)))) (q (q (q (w 0xb5c0b6814a85af 0x131441b8ab08297 0x209c41083dd0946 0x12344168611103e) (w 0x2a940458d9a85df 0x258443384bd0956 0x1e74177814b0616 0x91414f87df05ae)) (q (w 0x5b40a181151036 0xb5e74688188297 0x2ad453f42ef903a 0x2064746881d0617) (w 0x52c41388210fbe 0xa7c40f8143105a 0xc4608a881b048a 0x20841888e5905dd))) (q (q (w 0x914413829f103e 0x50c41681151036 0x37f453b414b8296 0x27943de8017187a) (w 0x5e4082810907da 0xd2c0fb88191c26 0x20442f684190276 0x131455883c90a42)) (q (w 0x12f42558bff1b36 0x161c40f8611091a 0x52c41685fb1042 0x3ac08a881b0286) (w 0x5e1228827053e 0x208440e8d531031 0xa7c40f8245104e 0x33c440c42ef905a))))))) (q (q (q (q (q (q (w 0x1f7c1778a7f098a 0x207c41685fb1042 0xa7c0a1814b002e 0x45440d8245104e) (w 0x396208ac649002f 0x3a520a1c4bb1b3a 0x2d240a183cf0216 0x17b441385f70832)) (q (w 0x1d146ba8b308297 0xae43c78791130e 0xbdc2b386250bf2 0x1504411848d1ca6) (w 0x3242f688190bee 0x20842c3814b1036 0x207c4138115105a 0xad401f8245053e))) (q (q (w 0x20ac15f87bd01d6 0x24da177c3b3002e 0xb34247831181de 0x295c48c8b310856) (w 0x25f43678d75107a 0x32413f898f0e8a 0x188c2fc82b8859b 0x1e442d685670b72)) (q (w 0x13cc17782cd0ec6 0x17dc2a088230766 0x206c2f6881907da 0x20b441085870296) (w 0xafc3de8827022a 0x5c41582b5007e 0x91414f881f01d6 0x140c2648cec8573)))) (q (q (q (w 0xfb439987630c6e 0x173461c8b30859b 0x263c3a284291aea 0xe4c2be85b9059a) (w 0x17dc2a08823102a 0x206c06485ed1032 0x20b441085870296 0xa7c40f8827022a)) (q (w 0x3ac15a803f048a 0x5c41582bf0f7a 0x45415c8d9a822b 0x107c2768d46822b) (w 0x3ac2f681150712 0x209c16b882081d7 0x207414f881f048a 0x3ac5d68d8901d6))) (q (q (w 0x27a200bc0171056 0x17bc278891b07a2 0x4561a38ad881d7 0x52e0c78279088d) (w 0xc4c27a81091501 0x394520424582f2 0xad65c98d68853f 0x33d215ccbf71711)) (q (w 0x31408d42cd89ee 0x32bc25342d780b6 0x13a40c9851b12f6 0x2fc448342ef8626) (w 0x24ec1798082870b 0xe0e1c181791586 0x2a9404f80451d45 0x2902022c1f700f2))))) (q (q (q (q (w 0x14cc01f43b996ca 0x39e073803e8793 0x2f921e8c4df1875 0x5c409444789ea) (w 0x146e06f8caa802f 0x14ce25e8341086d 0x2ca2dcc9d919b5 0x13ac3b740b381ca)) (q (w 0x11c46ef46158712 0x11a407083428c5f 0x163c5c185b48687 0x1966651895a8c93) (w 0x363a159c2b3007d 0x25841368aa502ba 0x9b61fe8d6482bb 0x290a367c7e31ad9))) (q (q (w 0xfa373c7130f12 0xa8401f42f985f2 0x38e071803e8543 0xfa158c2b1007d) (w 0xba401f42898512 0x6de0db803e85d3 0xb1a0ddc1bb007d 0xa3c16242c7851e)) (q (w 0x6f614781bc858b 0xfa180c28f0601 0x298c01f46ff9356 0x2ee05d803e8e6f) (w 0xfa3b7c87f007d 0x1ac401f478597ce 0xf0e1e1803e8d63 0xfa205c28f0815)))) (q (q (q (w 0x2ca401f426584ca 0x120e241803e8f3b 0x36823deca69007d 0x2af401f47df851e) (w 0x204e1478da8900b 0xfa13dc28f04f5 0xa3c3df48159912 0x16062c0803e8f7f)) (q (w 0xfa147c28f0ab9 0xbf401f455d987e 0x2066640803e85fb 0xfa074c0e9007d) (w 0x118c30a403f82b6 0x206e0d68bd882b7 0x31d240fc0f31af1 0x1952410c0ed09d2))) (q (q (w 0x16ac359837706a2 0x187431085ff1d1e 0x16ae0d5829c86a3 0x2bb412a82bd1039) (w 0xff42a185870f56 0x223c26288c107ba 0x12bc28b897b0a3a 0x1eaa411c467116a)) (q (w 0x32b440e83dd1a56 0x22d42c382bd0a3a 0x20ae48c8e28904f 0x22840b18145085d) (w 0x198c155891901da 0x32e429d874b0daa 0x147c1c782d90b0a 0x2d4c19185f50bc6)))))) (q (q (q (q (q (w 0x6a4125852f0a5a 0x15142d38a9715c2 0x71c714827f0626 0x22d446082bd103a) (w 0x12ac25e895a828b 0x169c2778a0882c7 0x367467c852c905b 0x323c2d38163105a)) (q (w 0xa5445080bd0352 0xb645258919052e 0x38a413f88c11336 0x1bdc0768cce905b) (w 0x190c65c87eb02d6 0x311427b81791166 0xc8a27bc5a70626 0x20b64608313105a))) (q (q (w 0x1942a2833709ed 0x20740e38e2904fe 0x13de45a88c1057a 0xaac4108c491165) (w 0x1a7c35489230ed6 0x2da4125821315c2 0x9fc2a188c10b4e 0xaf440e81c71c52)) (q (w 0x14aa109c567116a 0x10dc67c81a90bea 0x22846318295017a 0x3052410c27f1232) (w 0x2a5c07781ad118e 0x248c35287890556 0x208435f86c50cc6 0x32dc24083ad0752)))) (q (q (q (w 0xb9417b8223117e 0x22dc2b3821305b2 0x9fc2d3886d0fee 0xaf440e81c71c52) (w 0x33c1c54213916a 0x14ea1c5c27f0556 0x3a8432043ad8b9a 0x1814386863f1636)) (q (w 0x12063fb88c11336 0xaf440e89991c51 0x152c48f8b1a8e1b 0x21ce5cf838a906f) (w 0x1d1c1d6c3ad0851 0x21cc36686d1130e 0x120445d85450b0e 0x82c38681a91b06))) (q (q (w 0x228441580c914ae 0x21b445b848d097e 0xaf440e81c71c52 0x38f2386c2f7116a) (w 0x1e5c14b82991d76 0x184413f88b70daa 0x161c3fb849f0446 0x22d471488371176)) (q (w 0x21ce17b89671182 0x31e43d587c51165 0x3cc0bc89351066 0xc0c18280ed01de) (w 0x1fdc45b8a0f0556 0x259c460827f10da 0x1f1617b862b0ace 0x2f40648e051141))))) (q (q (q (q (w 0x2f1c2a287c510e6 0x20dc24f857d1176 0x1c3431586270c0e 0x20740e38e290fee) (w 0x1c3617b88b5057a 0x22ec3e283190fd5 0x127c2058e1300ca 0x10c45e388b31d3a)) (q (w 0x31ac2ef86070eee 0x3244508eb3097e 0x71c71487f7017a 0xcdc45a82bd103a) (w 0x1dde3f588b28633 0x228474e8de900ca 0x161c29d85cd0856 0x175445d85f70a8a))) (q (q (w 0x18ac313840b0a46 0x261c19b881d116a 0x1b443a386f30d9a 0x12fc21688a08857) (w 0xbdc240842b091a 0xaf440e81c71c52 0x261c18c8337116a 0xea44ad442b8d9a)) (q (w 0x25243028c51110a 0xe2a240c8c11336 0x7740ef825300b2 0xa7436286a503bb) (w 0x2d042408305126a 0x21b43fb88b705b2 0x3cc0778a0f0606 0x15140e3842b0556)))) (q (q (q (w 0x9fc18c840b1176 0xaf440e88b51c52 0x8043e28bc68633 0x189c2bf86070c12) (w 0x151418c86750c56 0x10ac3fb840b1176 0xaf440e81c71c52 0x12fc4504319916a)) (q (w 0x223a205ce2914ae 0x120636286a5152e 0x22d415e881d0816 0xc1449a440b8632) (w 0x221431f8bc68a47 0x102c29188c11336 0x3bc0798319074e 0x10ac50782ab0606))) (q (q (w 0x38a413f886d116e 0x22d415e881d038e 0x2f1c17b88088633 0x266c189863f110a) (w 0x26c4386440b9182 0x1c32215c3190d9a 0x15140ee43198632 0x1b143528a9704a2)) (q (w 0x3bc07989350632 0x10ac50782ab060a 0x9fc43688b70816 0xaf440e81c71c52) (w 0x120440e41dd916a 0x5ca18cc8b5057a 0x102e08f861d092e 0x228419f88230eed)))))))) (q (q (q (q (q (q (w 0x324205442b8726 0x1bcc16582cf0856 0x192c37086910d06 0xb345e3888f10d6) (w 0x78412a87ab0306 0x1a943318789155a 0x221407685450d8a 0x148c4cd88c10606)) (q (w 0x6b445b886d141e 0xaac07780f30632 0x71c13f86bf1246 0x1b1c45a82bd103a) (w 0x1aac71481dd117e 0x1a942a28aad03c2 0xc640d6886b0d8a 0x22d40e3827f0556))) (q (q (w 0xaf440e86bf1246 0xb2e45b886d1c52 0x92c2e2839f0a5d 0x1945e381e10aea) (w 0x9442a58c910a8e 0x266c44282cb1176 0xc640d485231182 0xaac18180ef01e6)) (q (w 0x1b1449186a5141e 0x9fc43688b70d7e 0xaf440e81c71c52 0x2b6c5e342cb916a) (w 0x23044428c910b36 0xc8c3578a4b060a 0x2a2c45b8303044e 0xb2c0bc82bd103a)))) (q (q (q (w 0x38a413f81dd117e 0x171c4ac42cf8496 0x159c2bb853b12c2 0xf742e185c50b0a) (w 0x9442a381c70fee 0x5e445a82bd103a 0x22ec2a581dd117e 0x1b443a386cd125a)) (q (w 0xb444cb861e8633 0x1abc2cb82d90bfe 0x14ec4b082290646 0x14ac297851f0aee) (w 0x2e9c19b839b069e 0x1bcc3a3831906f2 0x34bc36686d1125a 0x1a1c3a78757059e))) (q (q (w 0x22dc0d481ad10d6 0x2a2c0e3886d0fee 0x94403288b50a8e 0x5e407782bd103a) (w 0x9fc0ee88bf0596 0x92c45d854b1c52 0x248c4e18582859f 0x2a5c14c869f018a)) (q (w 0x21b445b82cf0cce 0x22fc13f82cb1516 0x9442a38e2903ba 0x3bc45a82bd103a) (w 0x8b41f78098859f 0x1c4460a88b30f56 0xb6406281111822 0x295c14a82991142))))) (q (q (q (q (w 0x2a2c43688b70cce 0x77445f827f0596 0x1a9c33680ef1176 0x1a7c4918a0f0606) (w 0x9442a3806503c2 0x22d415e881d038e 0x367429740999c52 0x2f1c274857508e2)) (q (w 0x23044428c91169a 0xc0c04c81a90a46 0x78434f8923141e 0x1fdc45b8cef059e) (w 0x38a40e3810f10da 0x94403288b50a8e 0x3cc07782bd103a 0x305204cc8bb0a96))) (q (q (w 0x148c1828299018a 0x71c13f8a0f019e 0x2282116c0f301de 0x246414b861f1532) (w 0x14a4191856705b2 0x2a5c0f081a90496 0x1b34368892d0d4a 0x266c0ce85fb045a)) (q (w 0x175c2ec85eb0be6 0x1fdc45b854b0132 0x22ec54581c710da 0x94403288b50a8e) (w 0xb2c0bc82bd103a 0x38a413f81dd117e 0xc8c5c4819c8133 0x5b45c6822305ca)))) (q (q (q (w 0x3044459811d1296 0x152c54587f7116e 0x1a940f0824b1176 0x22842a380650da2) (w 0xaac36986831a6e 0xb2c04c81c704fe 0x38a445a81dd117e 0xa5615e881d04a2)) (q (w 0xb3e14b8a990c3d 0x159c16782930235 0x17cc4cd85290bf6 0x22ec2a585d70bb2) (w 0x2a5c0d486cd125a 0x228403286d10d4a 0xaac36986831a6e 0xb2c04c81c704fe))) (q (q (w 0x38a445a81dd117e 0xb3e15e881d04a2 0xc643268357174d 0x252c05f82590d76) (w 0xa5445981ed0236 0x92c45082cf1822 0x2a5c0f08d37035a 0x1b4c35286f30d06)) (q (w 0x152c04c82ab0da2 0x22ec128854700ca 0x2a2c45a81c710da 0x77445f827f0596) (w 0x26671482bd103a 0xcdc1a8848d1041 0x7843f58293049e 0x24b435286f3152e)))))) (q (q (q (q (w 0x21b445b86cd0da2 0x151413f8a8b038e 0x2fc0628065116a 0x1d2c60d838e83db) (w 0x9ec14585dd0a3e 0x5e4109882d0496 0x8b418181111182 0x22dc0f68a0f0556)) (q (w 0xb2c54581c710da 0x38a413f81dd117e 0x19445a80990a8a 0x27da13dc2bd103a) (w 0x1aac3578ae10b16 0x3aac15542958a8a 0x6b414a886b059f 0x9ec631829905b6))) (q (q (w 0x119c03288b307da 0x21b445b85f51d3a 0xb2c54588b5038e 0x20740ee88bf04fe) (w 0x108c04c8e29057a 0x1a0c0f6811a84f7 0x71c13f82ab0da6 0x230218cc065116a)) (q (w 0x196c32984c511be 0x63c18c88b30966 0xb2c57082550f56 0x2642d381dd117e) (w 0x1e5c36886a504f6 0x38a413f82ab0daa 0x22d415e881d038e 0x21ac14a4319911e)))) (q (q (w 0x318c14c82db035a 0xfb413f8a8b038e 0x1cec354814486a3 0x8b4514821309ee) (w 0x22cc1a881ed0222 0x22dc24681630966 0x207454588b510da 0x5e404c85a7057a)) (w 0x77445f82cb0632 0xa2ce2904fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,25389877416324768745963524),(5,119860593524869),(6,1121515068900688019),(8,119860593524871),(10,119860593524883),(11,16711483432),(13,10920940888539839766533),(15,13023815693936053395461),(21,116561924366473),(25,1044959372592316565),(30,13208337187768711176199),(31,137451907014708),(34,896313094481117329),(36,113260906021007),(37,8191250689517230932103),(38,8191250689517230866567),(39,7305658333200229924999),(51,15680241409547749892113),(64,74961518311344329976971412),(70,837764099563708551),(73,1148555360644817089),(76,9187442425138002968601),(80,8301732974134400450693),(84,3099161103420054618116),(85,38388006882171852031696969),(86,155037179535383),(87,12544200348019135275027),(88,126033542186047456325828627),(89,9187478466036428456085),(90,67),(92,67103500285672163697148052),(93,14429610036),(102,139104999923900),(103,1396185707030372393),(104,122609976475774),(105,122060555886739),(107,1116998822943662096),(109,1130525566757953741),(113,10000310324),(115,14295408692),(116,990910679573217332),(117,9408979007059281985743),(120,1012719580152844817852717539348),(126,25994340200031293565616132),(127,136349710737540),(129,136354543149262),(131,1121518367436087431),(138,972895731307413637),(147,1139543211641258146),(151,257519336601526065335468851208),(157,9076798002144061571207),(158,89464680084040121072164881),(161,76473745650157774423367886),(162,616560940611818921538628427801),(165,8892267504963391987848),(171,53198639719288235845845128),(172,136904768757975),(173,9408947486809961193625),(174,66498594793639010098217105),(175,8302025743299115630788),(177,131956228137166),(202,4169428084752600719427),(205,51509734987502575367690101888523583492),(206,9372031484510950908066),(207,4612122914324513988633),(208,567611759686275942131999975524979404349446),(209,1966243),(210,1013428677844246688),(211,1013431976446304449),(215,1315075283132653572),(216,1315079681447600132),(219,11611185204),(221,11074052148),(222,774711505958502453),(231,252559716987521837668862312452),(234,3210116314379764178969),(235,1139547611097202740),(236,1639371844329504829),(238,9335174015264945258521),(246,28411372729336796026270880770619618246019497795605),(247,1806001728584532012),(249,3210116313280722411545),(251,1630351),(252,17613609726801040847736056702350442500),(254,1013428677844271297),(255,11474370266987869290534),(256,102266259734690),(260,61146779990770191806619566153929130000),(262,114859316620756203868667949),(264,1144046812073926821),(266,8338919220998489505940),(267,123709353918617),(269,8117418667880270217364),(270,74357239914028594649202823),(278,422001312835929908040057018256196070744087),(279,14093884496541143916583),(280,33853833920188962826395664),(282,1052357243690982083009507115055),(283,869298093920936096),(284,7047444454062500708488),(288,16711360619),(289,999917878961578119),(290,140202162528403),(291,9335174030110500757672),(294,14610298719827592028177),(296,136902150586440),(304,8117436684477937098892),(305,8892321541560777064596),(306,9408924942419719495732),(310,8302016734450324480084),(312,1013422626436186257),(317,75263639121826087269220377),(323,93695662009124756369096708),(324,12550823988),(325,1072087508416955247032837283848),(326,1013430327178862752),(327,229255355711541),(328,16711491656),(330,539026046698397445879069875882000646455321),(333,37782326446705681499455508),(335,120960709206149),(336,846774597487591476),(337,140200551743650),(343,1860038328989687878),(344,12953395252),(345,12953264180),(346,911217564834492595091093708822),(347,16711491636),(348,9408924951217557684386),(349,12953264168),(352,1108005919353659542),(353,49187358565163374123765973602665807880),(354,136352328122421),(355,136350717378613),(357,11401209351520415039513),(358,9408771827179080302737),(359,1844845557902167146504),(360,1878070867628875802),(361,8302034716959037333646),(362,76774980764684476340158606),(363,10330505473188882989061),(367,54504919637412299927881258994663759942),(368,1121514519011107012),(370,106115557081250),(372,12685107252),(373,1139547611097366716),(374,139100905914530),(375,1148549861476073665),(376,139101174472756),(378,1139543211641413805),(380,12684992564),(381,32039670540121858879045636),(382,9335065899184054960180),(384,9298023808194401632309),(388,4649056922774018572332),(389,9187469458837174001826),(390,4685950410921437724716),(392,2150158272886700121074966758350854),(394,9076811514592278274183),(396,75263528436847043087114262),(402,12987070831177568526416),(404,68627642574071256218776735125933989913),(405,20771337609743357579680856009420750852),(406,27381252195),(407,887298196832829572),(408,137453853434069),(409,950348591616016516),(410,124804368744580),(414,99135754568056224505733137),(415,1459212463857246212),(417,1013427027905290373),(418,119860593467525),(420,116561924366468),(424,28135300469020033547903986242016620991610100047892),(430,16710697000),(431,111225787599515054718165033),(432,9076798001593970188423),(433,572019281995890755),(434,13826056326),(435,14362927238),(440,1085473625820241981),(441,38387453493361538668937248),(446,15053020595190753755202),(448,8302034753247350628505),(449,8080633277118218895492),(450,63473212974266446517258737537123893292),(451,932334193106534532),(453,421971238626495623837709533752032242114564),(454,1540298698364862486),(456,119860593524899),(458,12101532537847171063878),(459,114860939934234693262360653),(460,1711436586065436741),(461,1639371844329447468),(466,1080995317242536077),(469,14228693133),(470,7261944470583309496451026114625556),(472,8707854109071898083473),(474,8701468188776658409987367395074069),(476,968391031698653317),(479,38387564205347329960124464),(480,1121517267924459673),(481,1139548159443738676),(482,128452427041132916653998094),(484,123709488275508),(487,9076770979996205965462),(488,8892344074404938571983),(489,262472306053458114634186285122),(491,932349587209011350),(498,12986944728737727643665),(516,131956429430928),(525,120411020501140),(528,1108007568621101203),(545,279805582112943788293202976836),(547,9408947495605785428130),(548,136904768684247),(550,14020088513050473570349),(552,999917878962077846),(555,3121521),(577,16980336692),(578,9187491980683735900320),(579,1148554810285105371),(580,9408956502255955804353),(581,8892253978219376681096),(591,139102986289314),(592,168797668150216573936684183442075429158916),(593,314474553079777631738687881296),(595,131956496638158),(598,139104328851662),(605,1139542661952872654),(618,262472306053458114634320543810),(619,2150173131189928839054456693186604),(621,123626279135568335693152281),(626,1148554259522642124),(635,338956798622807768409908860324096367992857),(636,42207532655818064223487422742362464392),(648,41875083675052245073449614340533616776),(653,972894631594926233),(656,1121518367436087446),(664,136352395419820),(665,118761551667348),(667,846789374361613980964590247961),(670,31435871731111196553953302),(682,1139543209829343394),(686,1085495068713132084),(687,15385134050510213914643),(688,12618144956902162350105),(689,123622995615123215392964633),(690,2150158270771006118239077379776518),(695,1639371844329504812),(696,4575283464424686731308),(704,1017926228882333748),(714,945896811412547764048678862926),(720,139654084813006),(721,131957436039342),(722,139654017433774),(724,9150008446758565519382),(725,11363464594522804396052),(727,4686035998007800348697),(728,138555177050236),(729,262474421489161483201370275844),(732,8052371654595078839085860039049237),(733,9335065931074456166606),(745,16980590797),(756,1121520016569286852),(760,1148541614803255489),(768,1878069771338743868),(775,136904768676053),(778,1148553159608303831),(791,77078208564471987105857688),(795,12987079838376689000521),(796,1711436584522055740),(801,140203706269886),(802,108313439240333),(803,77078097879502846044913824),(804,945897415875457571913156132911),(805,1751936540138848260),(806,1769950938648330244),(807,1787965337157812228),(808,4612100396326377136148),(809,77077876451018867406536849),(810,1823994134176776196),(811,1842008532686258180),(812,9335133486168512512188),(813,1013431976714764481),(814,262472305758287684308327276569),(815,10330568516987066195975),(816,9372080965826292457557),(817,3547445),(818,3800358069446904061959),(819,1387177408666705956),(821,3481873),(823,1751958533056086060),(824,1769972931565568044),(825,12618144964598743687187),(827,1318928),(828,869296994543542434),(831,3449113),(833,3514649),(834,3547417),(837,136905304703016),(838,3350811),(841,1301598570319036460),(842,3350817),(844,3252517),(846,9187491980683735875782),(849,2892073),(850,3481897),(852,3547433),(853,14610330271413866733609),(854,14499618272979467206722),(855,1783483730447679532),(856,9335043399328933773364),(857,1819512527466643500),(858,1842030525603495980),(859,14942340130748496445506),(864,2213847997219260776468),(865,129757942939685),(868,2150190453584585897409895756611588),(869,2548009),(871,77077323008161510090875033),(874,3547447),(875,4685981958111276752969),(876,864770298191618057),(878,869298093987987519),(879,9335174018565024686228),(881,3252549),(882,119688268305299409180672066),(883,15938549880221713530900),(884,69294386217543248529812264674453372978),(885,29319845686869884097708052),(888,314470925933311835585707646984),(889,3481929),(890,15827774833589406449672),(892,1139543211171651746),(893,8276094665860639745236720230613024),(894,14610298737421724516418),(895,139104999931956),(896,1945622115810689074),(897,80273342496840),(898,12987070831176427577376),(899,954843394345042004),(901,138546787311701),(904,1085473625820594321),(906,314474553079800153585719427120),(908,122112871358262059798306820),(910,3137895),(912,105562915258500),(913,240188780329932554224498057238),(914,13208364209916567142441),(915,15938450802129557405769),(917,12618036865013211799574),(918,1396172512890789910),(923,103915527094324),(924,131951194325124),(926,963850593599782998),(927,80273342496870),(928,1139543212446990500),(930,3449191),(931,3481959),(938,2271904730338006202848682145497134),(940,684627416702812184),(942,33854018585804027250196524),(946,3481969),(947,1008886589873487968),(950,1860053722890649650),(951,9334921800489593086004),(952,4169450589554852831249),(953,309519165997544756919897989124),(954,51177427936563469212387987540404125700),(956,136354073264332),(957,2576128492271751832375075084115988),(959,14056927951404959334448),(960,4686035996358532907030),(962,77078097884006443658788916),(965,14130714927699797540944),(966,314470925933311839435676106760),(973,557140121105163047491131932822),(974,139104395993140),(975,14647043593583743614985),(977,1860038328989302806),(978,10330613552982870097937),(986,9297807599672186118169),(988,93701159931590116928561193),(990,16980287540),(991,9297843628468399939605),(993,1139547611097366721),(1001,14093884496543895789647),(1006,262474421489152474352848510994),(1007,8264825944947502260245),(1008,9335137996365679403184),(1009,1148536666665394383),(1010,10330613552982870114321),(1012,123709488152729),(1013,99136086640987943144554504),(1014,139104395829441),(1015,37783433282871452972195881),(1016,169877902245910),(1017,11437445244293854076953),(1018,1148550409084174481),(1020,9408960992110882447510),(1022,16980385894),(1023,14020088513048997437500),(1024,136903425425448),(1025,27808430103891370167140360),(1026,1148513574035144756),(1027,1139528367697231896),(1028,140204712763580),(1030,77076990962235442539315332),(1031,7637744768020833730696),(1032,1121518367436087494),(1033,8855121764102300934165),(1034,8855504620655411175476),(1035,257520848017045989605989679112),(1036,5172564151134109654576670102921268),(1037,309517048606306346713332621330),(1039,1261030437329993735),(1042,33853944816841031409844268),(1043,186344475560193128422634106781120003583126385080385622),(1045,11364315851820875874329),(1047,31435871731112847163596822),(1048,999903581216841870),(1049,626464157919780223449618972817),(1050,490926998093725742),(1052,111225861386506744732450857),(1053,9408979006508989161634),(1054,7261711771709979369254528056352851),(1055,1148557009375387855),(1056,10330559500991047294984),(1057,12544222866021097775177),(1058,6896281736338326593711902633959430),(1059,38387564200849228427501593),(1060,7969952822022145908869),(1062,1148557009710989502),(1069,161084896190480),(1075,869296994543485073),(1077,1787965337627713540),(1079,1720444883154198590),(1083,1130522268155822230),(1084,99136086636478846428848196),(1085,93098061391700600899706884),(1089,136349240836228),(1090,140204243116222),(1091,37480722203628425615786028),(1093,8377266591295115421459993787416598),(1099,99135754491495030840434713),(1108,262463237744544753136515039236),(1116,14093884498192760496175),(1135,14093884498193834369118),(1137,61147003104704681136526135748672733228),(1139,21104030014093391959346481739516624959),(1141,334873742567327671813788356026367459196953),(1148,12618036868861838114889),(1149,99136086609449551411879953),(1150,1139548160517644476),(1151,38387564205356127059689510),(1152,34155733486817281222803473),(1153,240188780772654411993527296020),(1154,309514329740841444447195701270),(1155,1720444885033271358),(1156,93998668456996079970009126),(1157,117277168079803543099482116),(1158,114860497212371975625351241),(1159,1720444882952806462),(1160,28412966809682178847457300),(1161,28412966809682178847457288),(1162,16980336855),(1163,11363577188362316300313),(1164,1387155418501259289),(1166,3383639),(1168,31435650370187261385031688),(1169,3383607),(1170,210471871530302688052409212950),(1171,154485544861718),(1172,2287634973514098982932),(1173,3136225744846726570006),(1174,3416445),(1175,7637821338010592051336),(1177,38388006945224996063715360),(1178,51510160965148391581751650419803832326),(1179,262470492295739760873408970758),(1180,14093884498193834369086),(1181,986405427121127564),(1182,139105000104156),(1183,124826276857169123925016614),(1184,1544804497485185046),(1185,1080943082923106385),(1186,1121528813534683332),(1187,170428463489046),(1188,140204713017564),(1189,10330613570575056158737),(1190,1148536666665402521),(1191,3383679),(1192,3137917),(1193,14942245541958624911366),(1194,309521886228302930912586989648),(1195,1253416),(1197,131956026753228),(1198,139104798736604),(1199,137454054760658),(1200,106115691282594),(1201,119302649348120),(1202,8302007724501015724182),(1204,31133234447846165530722324),(1205,16644317280),(1206,16711360552),(1207,6247192627680624563893411040509956),(1208,9408807865323961450646),(1209,29319919527919614859411478),(1210,3137889),(1211,1724931989905735712),(1212,31133049971391631775154196),(1215,999917878962151559),(1216,1148555360443490497),(1217,2941271),(1218,3210012724991264759828),(1219,3416405),(1220,29319919527918515348176916),(1221,15637938216),(1222,327704),(1223,3449173),(1224,115465033918161135642271766),(1225,136347026006089),(1226,140204713017532),(1230,7674638256168252833927),(1231,3023207),(1232,139104395952316),(1233,8117414159882596286597),(1234,262470492037476332793191841836),(1235,3800421132487279058966),(1236,1148541612990840974),(1238,3023129),(1239,139102718173331),(1240,3416373),(1241,596753900130835802982527934599),(1242,16107700329),(1243,25692699261630871540932613),(1244,29319845709414273399390228),(1245,3514709),(1246,9297843613625530097688),(1247,10805780576),(1248,257515709381291294091886379025),(1249,3383655),(1250,12544276913065118244884),(1251,1396172514904227881),(1252,139102986657980),(1253,4612235516959581970452),(1254,1391681012522254396),(1255,127558517137613),(1256,1139532215988371540),(1257,2531625),(1258,102770058275970783923052564),(1259,999903580410617879),(1260,463918595878305799),(1261,140202699489382),(1262,1121520017039032473),(1263,136899398631448),(1264,3449161),(1265,2892105),(1267,257520848090864494397089906696),(1269,3137847),(1270,4686022485557972975654),(1271,83572547723273),(1272,37783433354953239219109968),(1273,1711498158918287452),(1274,940937797626638517488289628182),(1276,13614165527149926465572),(1277,4612122919274396909628),(1278,37783433305410893599178784),(1279,169328817643556),(1280,11990861078954968186946),(1281,76775681939149549966311617),(1282,2576175537922622588514282166984740),(1283,1481734860644581396),(1285,170428463259667),(1286,99136086609449551411879943),(1287,170428463489062),(1288,314474552489432276285918773270),(1289,3514711),(1290,95043827675928402801898306081223493289915441576509481),(1291,3210102802481169088534),(1292,2292169806059954773563903186337800),(1293,549710061984541633888419692678),(1294,32039744336098754963087385),(1295,13577744987886713684072),(1296,37782916796576829731733536),(1297,37783433354950489835978772),(1298,869291495843684413),(1299,1540282755446382662),(1300,12987016787981905764384),(1301,37783433305411993916112928),(1302,12987079838376621940768),(1304,3468379744108309430294),(1305,3468379737511440990233),(1307,3514697),(1308,139103321833634),(1309,279803768724151286813908172808),(1310,9335174015816044159169),(1311,3579060206902842753046),(1314,999903583431557270),(1315,279808000370424893023302664236),(1316,16710697012),(1318,277331515939624790701357154348),(1319,1531305793096949828),(1320,99136086609449551411879944),(1321,99136086609449551411879961),(1322,9408979023552426246306),(1323,1387155418031357977),(1324,140204712845502),(1325,140204712845505),(1326,1139534415481471191),(1327,38387896273771601955635238),(1328,15200680126069894455316),(1330,1121514519011033236),(1331,279807698323500492044639010848),(1333,17114554581),(1334,11363577184513824161817),(1335,257515709381291294091886379016),(1336,8707709976289488437393),(1337,79172421296209),(1338,990895282383364229),(1340,29319845686869884097691656),(1341,695760387853865008838862061590),(1342,103064062397431580375326742),(1343,9187478468785342161058),(1345,8043753310768959439053),(1346,2433305),(1347,1130525566757953671),(1349,11363757328498919055401),(1350,123314344747336099095494722),(1351,136903559659572),(1352,1261030437799796743),(1353,9150274191577006022788),(1354,1076479072627450006),(1355,10920936402532599889945),(1357,10625653371771702935561),(1358,1044959372659425413),(1359,1860034479557951510),(1360,990898033511268492),(1361,990909028627644563),(1362,7674638263316085088398),(1363,29319919505397767626555414),(1364,8892267487368991350926),(1365,120960776315013),(1367,999903581619470359),(1369,594278926303732231058777817224),(1370,122609976647877),(1371,16711360564),(1372,279805582297442755326731616278),(1373,16106987561),(1375,139654687866904),(1376,855771899660853271),(1377,986405429000274068),(1378,138555176222744),(1379,1950092726867640342),(1380,12102005439999112716358),(1381,999903581149773966),(1382,279805582297442758076450619465),(1383,1121531562716471449),(1384,105564391800885),(1385,15570935971),(1386,68010194893611054185111712),(1387,13614165527149926465544),(1388,972895731307806868),(1389,1085498367650930864),(1390,1337586683192967176),(1391,279796513545776008663348224020),(1392,89464679944432381115809817),(1393,3210102804130436554759),(1394,13208364209916567248966),(1395,124825649627337670324174870),(1396,99136086640974748803276808),(1397,14093884496544566927454),(1398,314474553079809160784370073648),(1399,1013428677844271264),(1400,8117414164280642797713),(1401,12581147876616525348872),(1402,9187491979034535583942),(1403,38386973855493776128262164),(1404,12618036865012607426579),(1405,2941257),(1406,1148555359034204353),(1407,8117526774611486359576),(1408,314474552969101674194794111049),(1409,10367642179909597126688),(1410,124825428261900238379884585),(1411,21104030014092485154287791127778426921),(1413,314466089898014508338383159316),(1414,262470492369558262365773406226),(1415,945894393560867997995703713862),(1416,8892344072205848141984),(1417,1013430327178879136),(1418,309519165997544756919495245870),(1419,1387177408666705940),(1420,2576175538225075449395465035399212),(1421,139105000104124),(1422,1080980467325198420),(1423,1080981565830127687),(1424,2576175538829722858170914072797232),(1425,1044959369370869893),(1426,54502810489672950186440450513119158293),(1427,1139543209829449873),(1429,2150190459932442673652468245798932),(1430,15348186522466875359270),(1431,1148555360443285615),(1432,841831266642862133021270769670),(1433,8855121781692070961176),(1434,8781650092566125265041),(1436,2292174754797539066595951394349060),(1437,1080943082251624489),(1438,8855391997672062066729),(1439,1080943080238358569),(1440,1139516821281816738),(1441,103669226315049890379669511),(1442,7121240438656440869006),(1443,1080969473349263401),(1444,1139538813527982293),(1445,1720444885033402430),(1446,9408947495606255362210),(1447,11438129878859730870294),(1448,8191210140627239051399),(1449,138004548583588),(1450,38387564205347329960124424),(1451,9408947485157673500834),(1452,15237582624166085640233),(1453,13208337187768711561257),(1454,10330568534579856220180),(1455,9408979024651333779644),(1456,136354408882380),(1457,2292184664666116030800542027661329),(1459,1396163716596441095),(1460,1148524020469465248),(1461,8191322747111268819079),(1462,6494033124651959435400),(1463,12987016787981905797152),(1464,10330505466592283009046),(1465,8892344072205713907872),(1467,3910984495093021786156),(1468,208915598762076),(1469,972895730905170073),(1470,1711436584052031547),(1471,9408965508355497582782),(1472,136353871487108),(1473,1720444884831576111),(1474,1013431976446238880),(1475,874052166588616535034426499080),(1476,140200686092464),(1477,76773910835514902993420304),(1478,33853833920188962826453008),(1479,106113677393944),(1480,12654934865555545899046),(1482,15975348769684663377956),(1483,31133234447846165530746900),(1484,10330559509787811454981),(1485,1135029716073300092),(1486,170437120507942),(1487,170428396429350),(1488,210015244607582),(1489,210015244501051),(1490,990910129817288852),(1491,99135754491495030974652441),(1493,16711024712),(1495,4612122915425703338009),(1496,136354543165644),(1497,15680200863405396246536),(1498,972895723387936791),(1499,68623971425745345577507974570825662468),(1500,14093884496543492988990),(1501,1720444884026376251),(1502,34714098371530974360876913147404806476809793323014),(1503,12581147889260707692582),(1504,8892262985418631422092),(1505,999919526551429270),(1506,76473450268042321884119185),(1508,257520848090887012944982867976),(1509,9076798001594171441302),(1510,108202698242201285109817351),(1511,139104865722574),(1512,9335115471767049961634),(1513,9150557956290641444996),(1516,309517048606306346713332465668),(1517,13577312605488242360365),(1518,999917878961037335),(1519,7674638256168252850309),(1520,11363433067675876753413),(1521,2941239),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1526,1004420928631717972),(1527,1121517267924459668),(1528,314468809833471633322033012780),(1529,122609976574144),(1530,1080987069898653895),(1531,1085473625552068770),(1532,34155733495824480477560849),(1533,29319919473846178935898120),(1534,9408965512754752110798),(1536,1720444885033402462),(1537,8117490733720645304465),(1538,1148557009375371469),(1539,7674638264415596716172),(1540,8892267488468502978700),(1541,8302034751047656276121),(1542,6493974569610130817159),(1543,140204444549336),(1544,1121531562716569813),(1545,436896998315434009),(1546,421967749342159459622477478531062644752388),(1547,1117012568382750917),(1548,732933045890356351110408904742),(1550,16040648838),(1551,12987016787982040137801),(1552,12986944728737324933137),(1553,314474553079800153585719410768),(1554,3837386685926659637273),(1555,1139547610023633044),(1556,15680241429891131244592),(1557,14020088505352483135548),(1558,609131789255712080813857357972),(1559,1540298698834763798),(1560,58337681410423267391578253),(1562,74356907868128918732193926),(1563,886403455692537632954362961961),(1564,13208377720165357969481),(1565,8892344075504718643407),(1566,279807698175895011507852148768),(1568,1540282755445891091),(1569,9076770979996407218326),(1570,140204444491989),(1571,12618036868861838041110),(1573,140204712829121),(1574,465523892125557326400555437718122614956036),(1576,1148555360443424943),(1577,314473646385435442613838397520),(1578,999919526551486606),(1579,15200585535083281694728),(1580,1139540463198052540),(1581,4612122917624860639254),(1582,37783101264009320020279328),(1583,7969714099905612619909),(1584,1540278906820018201),(1585,169328817643540),(1586,990910679573217413),(1587,9150670551779957735584),(1588,1117016417411662028),(1589,139104999874753),(1590,139104865665236),(1591,1148538314254655638),(1592,140203907596463),(1593,1148539962515521686),(1594,9408920463559774961814),(1595,9408839372927153684625),(1596,8301967182757513920662),(1597,12138453053641413148710),(1598,15385147560759206117436),(1599,3023159),(1601,9408965514404019552462),(1605,279807698175895012607363776544),(1606,140203706294462),(1609,140204712665261),(1610,309514329408777521576945041428),(1611,120960776315027),(1612,1148557009711145135),(1613,77077323035183658147897504),(1614,257515709381291294091886362632),(1615,8302007728900203356305),(1616,15385147574503101579341),(1618,1085491220154384529),(1619,15348159470078624301064),(1620,76473413523137769741950997),(1623,140201759989950),(1624,732948758678933967724783665156),(1625,139104060465345),(1626,479138343962291102634094280808997119688736),(1628,16108085391),(1629,1013431976714698945),(1630,869298092913451057),(1631,1013430876934627488),(1632,1013428677710028948),(1633,65803722637912206327439342975991750722),(1634,9408852905719624155286),(1635,89464347776934416285474824),(1636,279805884528888644087987830792),(1637,1085491220154261664),(1638,2292184663154700393794776561139737),(1640,13577312602188096593959),(1642,572024229797994543),(1643,1387137825576951828),(1645,14647097636781151133702),(1646,15237506058024618049574),(1647,14094316844858177626215),(1648,1459217412196442116),(1649,138555176222816),(1650,1531277205459083284),(1651,37480722203628425615786033),(1652,1130524467044843668),(1653,139104395894972),(1654,61147003104704681136571173945312116802),(1657,2576128491667288936085707345477676),(1658,8191286718314249896081),(1659,140204712886445),(1661,519972560685200637016364630313066043916332),(1662,999903583431557262),(1663,119311306506264),(1664,1121515609998917656),(1665,136349710721158),(1666,8276094660117651752209828521984032),(1667,108202698242201285311119367),(1668,136355548766289),(1669,66498779238544705485586545),(1670,1148557009912447198),(1672,136905774579814),(1673,1008926177124515936),(1675,8117526762517664243845),(1676,124833028351989302738337814),(1677,14056914437307206254614),(1678,8302025743298779947161),(1679,262472305979671137239970709570),(1680,119687567288493311217205314),(1681,62568921720526574835605640),(1682,1396163717401845785),(1683,12101532538946816909380),(1684,2535563670948496279326199803977774),(1686,4686035998007800537161),(1687,1396172513494868009),(1688,8707908154466382413956),(1689,1860038328989302809),(1690,1148557009845215445),(1691,84627943648308485461057558),(1692,111225344864161882050240585),(1693,544756488549360165234882478216),(1694,9335137989767804338345),(1695,67798335410198960808242130852264820780),(1697,9335043388883439091857),(1698,2576128492272046993798198600974340),(1700,108203030288100962167283753),(1701,140202832945215),(1702,8892402629996657107120),(1703,89464347903039054343864345),(1704,1148557009710866625),(1706,1139547609352544404),(1707,1387199398966370324),(1708,12987079838376689066064),(1709,106390158108042179981795401),(1710,13023973340269412933726),(1711,139104060448961),(1712,8117454704923626340485),(1713,13208422760010325221414),(1715,4575269945379467411500),(1717,1787976885251268612),(1718,9408852905719489896601),(1719,1080977173958058118),(1720,111225344837124888237309997),(1721,9076798001593164652694),(1723,123709890871488),(1725,1400689311288639550),(1726,945862663279975253389777682526),(1727,10367579129515149434912),(1728,13577884560991651110985),(1730,140204712886465),(1731,89464532510089730620424200),(1733,1711436585126035507),(1736,136905372737751),(1737,12544348973408069525572),(1738,119860593524838),(1739,16107446384),(1740,1139548158973821090),(1742,119861063303365),(1743,139104395894977),(1746,9408920463560982921366),(1747,5111721884058794669231065699352716),(1749,6494042131851214160008),(1750,1950115267661439017),(1751,139103053660352),(1752,140202699489472),(1753,7674714834405489254542),(1754,9187491980683265704089),(1755,111225344837137533896097839),(1756,99135754514013029111234565),(1757,139654687866920),(1758,15089819494548301324294),(1759,2150145887743171664255145149112326),(1760,1139543211641438377),(1761,71334445664062866655125668),(1762,72844901930781155439952032),(1764,1540284404982276118),(1765,38387896287282400837746729),(1766,314474553079782138635239276582),(1767,279796514062316369574277357590),(1768,812120101421570639296444309529),(1769,9150666054228046807173),(1771,74962293160178114966855832),(1772,1117016417277452433),(1773,111527465611576749402406934),(1774,1950163648924524585),(1775,140204444623064),(1776,10330613578272711319569),(1777,1116971878934913049),(1778,1062184593451192374615928389652),(1779,99135754491495030840303621),(1780,1139547610023633084),(1781,1261048029516038151),(1782,136349105725449),(1784,1121515617112555606),(1785,1148555360644874433),(1786,16980090932),(1787,74961592098329422049050774),(1788,1927609368179474524),(1789,7231902889799566033029),(1791,140203907473601),(1792,3837386685926659661849),(1793,172884213875458018691234231915361341915180),(1795,7121298993149788831904),(1796,1072144329443128163047143702532),(1797,8302025742199201210521),(1798,631424986976148924756183482518),(1799,136349844816004),(1800,3023157),(1801,16107503721),(1802,72845971923003323599675537),(1803,544751954929962657785800917128),(1804,2535563671855448907461402672087084),(1805,136904230830120),(1806,4381522934052738583677898633396369),(1807,767560909431247135197869998102),(1808,51510140682745134901314672666249207830),(1810,12987016787981905371153),(1811,1148539963320828054),(1812,16711688244),(1813,1059714759403766823952855539732),(1814,9408947495605785600162),(1815,1261089810957910024),(1816,1873567272162541630),(1817,136347025940561),(1818,1139547060267884750),(1819,12618036865012607639574),(1820,463918595274252313),(1823,4575269946479180365861),(1824,123314344747334449559576642),(1825,9335137996365343760552),(1826,77076658727187332730142862),(1827,8191286718313780134033),(1828,1010191112170163810792387452994),(1830,15089733919008555704326),(1834,124825649627337670324174911),(1835,106115691421858),(1836,1121517267924459716),(1837,1657456611449176161),(1838,136905372664023),(1839,139104395993281),(1840,8117549295912521187534),(1841,111225344864155832655675433),(1842,1013431976446263449),(1843,135802438254779),(1844,67102504229050576308150414),(1845,279796513287508077533527703569),(1846,139103322087617),(1847,8892393607403165769904),(1848,1148553161017614551),(1849,119860794851527),(1850,1013430876934693024),(1851,1139534415212847257),(1852,139103322177751),(1853,419248647526212502388084480795719975976966),(1854,468430991934038023),(1855,12544348973407935283220),(1856,131955690741894),(1857,68010121106633660036661453),(1858,465523892125557326400481637227177852452868),(1859,999917878962077875),(1860,609133602681357510002217107588),(1861,7637744775168665985160),(1862,4685981958111478079561),(1864,500914421643819640010504582637496452988972),(1865,12618144960200965808201),(1867,1335320),(1868,1121514519011049567),(1869,1531274456545263635),(1870,1121515609998917704),(1871,844313494799597097622094692430),(1874,1032474032692810695355735900166),(1875,983009018693486852242999009300),(1876,119996218102232281767944212),(1878,144293848102692641370713890090665956753412),(1880,2576145827664243249198766473338924),(1883,118210386124932),(1885,210015244632123),(1886,12953559092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc11684f71b39 0xd4405e81ed0836 0x2a2c45a886d116e 0x22fc16582bd103a) (w 0x264714827f03ba 0x7b60a2831904f6 0x131446088270021 0x196c26e82ef197e)) (q (w 0x2aac39e81ed1166 0x5e44478145192e 0x169c0ee88bf04f6 0x207445a80990a8a) (w 0xfc414a4145857a 0x1a443558adf02e6 0x2a2c0e3886b06a2 0x6b416d80c904fe))) (q (q (w 0x71c13f892514ae 0x514450882b111e 0x207445a886d116e 0x77445f82cb057a) (w 0x2f8204cc0991c52 0xc141c54145818a 0x7760d681ab141e 0x1b1449186a5152e)) (q (w 0xc45a41ed8d7e 0x2bc44024213914a 0xba4150422d8e6e 0x1064730427b8512) (w 0x17bc5e5429588b6 0x206463b87368597 0xbbe5ac872e85d3 0x187218cc17b1995)))) (q (q (q (w 0xc38543519a3e 0xe3e2708c9a8717 0x2db2205c9bb0859 0x7d60fa87b301ae) (w 0x10ae4d8898713a9 0x10a221bc1ab1b0d 0x198c4dd87891856 0xe841c044718d8e)) (q (w 0x11621c0c4e11ada 0x175449e4481820a 0x26415f87ca89ef 0x22f22c1c8530a47) (w 0x1d1c6b1458b8a46 0xbb22cbc6d114be 0x188c31284ad18a2 0x165c69745c38c0a))) (q (q (w 0x160c45e4597838e 0x173c6a487748be7 0xa7414b81ab035a 0x18961278db68c3f) (w 0x1b0231fc7b50fb1 0x6dc297466d81ee 0xb645c446758aee 0x1aee6e08e428d23)) (q (w 0xfcc2db89ad0f49 0x197c72645b784aa 0x60c69d40f181e2 0x3c607886fa8cbf) (w 0x24744e18ae5087d 0x10fe265858906b2 0x253c48e84cd1321 0x1c2e0db82a08df7))))) (q (q (q (q (w 0x300a386c3531ca9 0x13c46ce474f897a 0x3ae07581428eaf 0x295200bc0171051) (w 0x245c6fa47778bd6 0x18cc6be85cb05b2 0x1dc07181548b97 0xc961f683248f6b)) (q (w 0x1ac23e2c3e10b59 0xc541b246b18376 0xc562f6846115ea 0xdba3e5ccd11ac5) (w 0x206619c87f787ce 0x113c28980db1ce5 0x8946b140db8bbe 0x9f415042259706))) (q (q (w 0xc561c48314903b 0xe9e1d583a71b4d 0xa82410ccdb1661 0x337c41e4823949e) (w 0xfa413c5870b92 0x312c636403f8c12 0x12c40c38cbe9053 0x37646f6878c9057)) (q (w 0x1be463488ed07ba 0x22f447a80f711ae 0xdfc625889b1016 0x119c22d84b10712) (w 0x311c45e43899056 0xc846f4478d9136 0x1f5c2588467197e 0xe262588e0b0712)))) (q (q (q (w 0xaac415cbdd0a7d 0x78434f89231386 0x1f5459987db0b0e 0x137c3dd8d911076) (w 0x17dc2a087cf038e 0x118464f89ef0bda 0x9fc40387d7131a 0xafc63647bb8712)) (q (w 0x1eee1c487bb1cee 0xc00b8e391119 0xe246368523057a 0x61c4b248078f76) (w 0x34bc155830301da 0x2cf4570869f1246 0x20b60e3827f1156 0x10340768a7d0851))) (q (q (w 0xf1c246869d08a2 0x137c0c381fd0a2e 0x20b434ec0c908c2 0x295a416c461193e) (w 0x26c4491883783ba 0x2cfc0f086a10d3e 0x20b4446889f112a 0x5c4f7883b038e)) (q (w 0xaf464f81a31c26 0xe2405a84611b22 0x1462416c7bb021e 0x92241ec3f70972) (w 0x127c11b825b061e 0x14641e683cb05ee 0x13ec4b5880b0972 0x20b43dd810f058e)))))) (q (q (q (q (q (w 0x5a11bc80709be 0x22d444982bd0d3a 0x229446b80030f76 0x56211bc389046e) (w 0xc447889b0a82 0xa441238e1282b3 0x56444642479136 0x29742dd4159848e)) (q (w 0xd141a4424788b6 0x155435d86070fc2 0x15cc4058e350c46 0x8dc12385411b22) (w 0xe264c988ec8523 0x384a1e6c29102b2 0xa441e685bb857a 0x5642dd83888523))) (q (q (w 0x38d469e8e428713 0x12946ca43cd98da 0x5c7218547096a 0x15041e682bd0a82) (w 0x8dc0ac82910712 0xa4626c877882b3 0xe2617b857d18b1 0xf742c28ddb0b59)) (q (w 0xf3627285190c86 0x131404484070a31 0x168447a82490dae 0x23b4190831b079a) (w 0xd4c61281bf01ee 0x5c33c88d71136 0x226c3eb88d71c72 0x188c2b3858b02b2)))) (q (q (q (w 0x181c3138b4105ce 0x12c411b838912b6 0xa320acce5f0346 0x189c0ac84670642) (w 0x8dc1c4895b0c0e 0x8dc12384b11cbe 0x256c25289c882b3 0x397c11b82f71cda)) (q (w 0x5a123c2b3046f 0x38a445642e78562 0x15f44ad4321846e 0xc8411b87bc8713) (w 0x175426f80da8643 0x8dc1788658879b 0xe442718e88894b 0x15e410e800b002a))) (q (q (w 0x17542ef83cd094a 0x8dc17883c30c56 0x10a210ec4b914ba 0x8dc1584391904e) (w 0x46c5428ae08563 0x11643fe80ed038e 0x137c12a8519078e 0x17542ef895b11da)) (q (w 0x1bfc241879d0afa 0x1f5c03284b91abe 0x8dc714889b048e 0x38a43d982b1002e) (w 0x1ac40414247846e 0x12e46af83af043e 0x8dc12380bd05fa 0x8dc71484fb12d6))))) (q (q (q (q (w 0x66426f883c843f 0x181c1c44199843e 0x38d41e1862b1342 0x8dc71482f10332) (w 0x8dc7148c6c8333 0x6660cc83210846 0x1c9210fc0f71221 0x8bc507423786a6)) (q (w 0x8be1838923129e 0xee2123cd2d0715 0x17f43ff42b181ca 0x187c3648d0685fb) (w 0x173c1408283035a 0xa0e2a38297053a 0xa7607780f30c95 0xe45880031181))) (q (q (w 0xc8614e86631215 0x2d42858c950e76 0xe9c0aa43898192 0x19456e8a96875f) (w 0xcdc20586c68773 0x18d21e1c52f1232 0x29cc4a143cd8f16 0x120e5f18b5a8817)) (q (w 0x2d42252cd930715 0x5a25ac88301fe 0x1c7439244e5857a 0x14662c3854511be) (w 0x162e25b83fb1a39 0x3623281010019 0x5a080ce831b29 0x38c150454f8a9e)))) (q (q (q (w 0x13cc2768d128b43 0x187e0428e0e8b77 0x1b3a31ac26f0441 0x1264611465988c6) (w 0x8405446798ad2 0x2a66bd89468043 0x1a7627584f112b5 0x2742358cb530c51)) (q (w 0x152c44146bb897e 0xaf43f346cf8e72 0x183c39e42bd865e 0x152c15e80171c72) (w 0x1c0c74b873f0e72 0x152c5698349065e 0xaf6441832f0e72 0x16ea197c4f312fd))) (q (q (w 0x62462f434989c6 0x1bfe2f78e708b77 0x52a30ac5ef0c29 0x118c1c0414b87fe) (w 0x1c7617f8bc48703 0x56a39ec5451a91 0x17bc223415b8bde 0x1cfe2ab8824888f)) (q (w 0xe2a312c5450c49 0x151c58240ab8156 0x1d562ac87548f17 0x342a3cec5571499) (w 0x5e473447bb82ee 0x1f9e26589e68fc3 0x194a3fece571861 0x8a411241918322))))))) (q (q (q (q (q (q (w 0x8a626683b4844b 0x385a1dac4ef0c8d 0x62470e46478306 0xba60bb82e88ca7) (w 0x170a116c1770459 0x6b40cd45c38346 0x1ffe2a48a188337 0x36a07ec0b501f9)) (q (w 0x154400b40db8baa 0x99e13380168aa3 0x5a134c269002d 0x96c00b426b84d6) (w 0x9ce139801684b7 0x5a13ac275002d 0x9dc00b454d8a9a 0x97e12f801684ef))) (q (q (w 0x5a12ec25d002d 0x1ac00b406f80de 0x79e0f3801680d7 0x5a0e8c1d1002d) (w 0x6d400b41b38366 0x7960f28016836b 0x5a15bc2b7002d 0x74c0de401783d2)) (q (w 0x7a60e982c8837b 0x1c2164c1d30aa5 0x74c039407183a6 0xb1e0e982c680e7) (w 0xb122a9c1d315a1 0x2e841c241d383a6 0xe162728720858b 0x38a439048079106)))) (q (q (q (w 0x14ac10c8807037a 0xaf419a88830a4e 0x8640de46cf8d9e 0xe142a585270a56) (w 0xcd415e87391106 0xaf636a8b4e8433 0x73a017c02f19d1 0x106020835305ae)) (q (w 0x31408d801d0531 0x73e23a8450803b 0xb5e4a98e9b0ca9 0x33630382f70199) (w 0x269219ac0891061 0x126426784fd0c92 0xafc42b43858bf6 0x1d2458746498f9e))) (q (q (w 0x7dc24047218f2a 0x13d4706816b0bbe 0x12060ba81050bde 0xf42148c4df0521) (w 0xd0429743d188c2 0x10640af48078aea 0x9d42a685c482bf 0x1ecc6f68ae89017)) (q (w 0x15d440548259136 0x9844ce480b87f6 0x1f162c487c4905b 0x6f2418c25d180d) (w 0x11fc3b6483d805a 0x8ac1dd8b1504fe 0x24e4575853b0a72 0xb6c4a789c30b0e))))) (q (q (q (q (w 0x9c039422b8c26 0x320c54a863c8777 0x11fe2f584f5020a 0x1fe429cca831a25) (w 0x14e2309c4190c2a 0x2032278c41909e2 0x2cc56c8109068e 0x17ac3fd84f10276)) (q (w 0x232c30984190c2a 0x3ae20c80ea89e3 0x270c3c4863916b5 0x2dfa29cc6bf0cc6) (w 0x2d6c2c285cf173a 0x71c49189c30e4a 0x184e61a8c428b9f 0x270c5ac83d30e49))) (q (q (w 0x15142c388c510e2 0x16b41db890887a7 0x29b470c861703ba 0x1afc3af844d1232) (w 0x126c24983d30efa 0x9fc0e388c510e2 0x165c18285fb19aa 0x14621dbc5450b0e)) (q (w 0x42c26284550696 0xf4e20c85ed020e 0x270c4a788270ed9 0x18e61a58e9888ab) (w 0x1db61a4834105c1 0x391a0ffc34b03fd 0x7dc0b547f989e6 0xf546a647fb88a2)))) (q (q (q (w 0x120e2418d2e87ab 0x1b3a406c54b100d 0x209e6aa89af01ca 0x3732309c4190c25) (w 0x234367486d8a86 0x59c0b58135026e 0x232c15f8854811b 0x21fe12d820090e7)) (q (w 0x3032010c02118c5 0x9a403c888f80d6 0x22de1e38e6e916b 0x1b3a45fc5ef1c59) (w 0x23060058011002a 0x6f2463c19910a1 0x9ac2e248d3806a 0x3992485c54d0aee))) (q (q (w 0x1efc1dc491187ea 0x245e46c88af0fb2 0x111248dce3911b1 0x862020cc410082) (w 0x2e00580150022 0x2a008c1931995 0x2e1c0865902b6 0x1f1a00ac1931c0d)) (q (w 0x23020adc7cf046e 0x116c0d2828d1622 0x10540a28c4c834b 0x230211bc8f90ba2) (w 0x23021c0c28d09ce 0x65c5888b130b16 0x1e413482208b17 0x81c6b846598366)))))) (q (q (q (q (q (w 0x2a1c60e844e840f 0x17bc32086430bbe 0xb6405e83ae923f 0xcdc1d58c7d085a) (w 0x23021d7c497130e 0x21c4ad49258ba6 0x21e4ce80a500f6 0x21c1fe83f712b5)) (q (w 0x177c0fb8cc49263 0x17bc2708e0d02d6 0x24542bc88c09287 0x256604588c0928f) (w 0x4c004800f0d9d 0x3e18984808013 0x4e18984f5123d 0xc8c306826710fd))) (q (q (w 0x120618982678c82 0x124424c86171d21 0x31bc16688c090ff 0x15fc32c496582fa) (w 0xcdc2f288228cb3 0x1882411c52f0a52 0x1b9417e86fd0ad2 0x20ec37f892485fb)) (q (w 0x2302492c1a30c0a 0x68c41d86ff1012 0x8841d184029013 0x100e03c80a7101e) (w 0x230241dc8730f99 0x9a4053487387f6 0x3a2a4b3c17700f2 0xd5c506497b84d2)))) (q (q (q (w 0x238e52388e292fb 0x11442ef834b0b9d 0x300a229c5ef08a6 0x336c3ba45cf8312) (w 0x25fe10383088eeb 0x34dc57080ef17b1 0x264443586aa9323 0xa824c8c0b51a6e)) (q (w 0x4ea4cbc0e31346 0x114a4ccc73908ea 0x1c2a229c857020a 0xe3c46042f985f2) (w 0x15fc538470b970a 0x2dba4cdcdf5036e 0x1a5c65849a38932 0x26ae00d829d0226))) (q (q (w 0xba22d9c3970b65 0x129a174c4ef0272 0x44c07e44ef8116 0x15c49b403b8076) (w 0x44e13f8a8a81fb 0x18624d6c2db16f9 0x1e428849c98e7e 0xa8c1348aa48a23)) (q (w 0x190431e808b0796 0x1ce20d1c1a317fa 0x21fa320c06b00de 0x12a446047398eca) (w 0x53c09a82188953 0x12f403d806b00de 0x223a10cc2770916 0xac446086cf00f6))))) (q (q (q (q (w 0x11c0218ab28563 0x7dc02683648087 0x1360708114808f 0x173a070c009117d) (w 0x624245436581be 0xd7c43f82828313 0x292141cb1707da 0x27460bb848b12b2)) (q (w 0x122c4e883f91181 0x1c744b0448b84ee 0x2454593848b03ca 0x14ba0f2c00904e6) (w 0x15dc0d986350756 0x2cfc20585b48e3b 0x20f435849d59132 0x5542ee83ab042a))) (q (q (w 0x3f41bb42158c52 0x7240ef40fd86de 0x13cc565436f80ae 0x22408285cf12b6) (w 0x173e00489151a86 0x4142e787f90959 0x4dc1eb45cf85ee 0x24543f68dc51182)) (q (w 0xf5e004817905ee 0x398a314ca8b0e7d 0xa623fcc58f049e 0x1a7241ec2971c7e) (w 0x1dde3bb86050ba6 0x238a1b1c36310e9 0x253c2e548e397b6 0x1cec39785670cc6)))) (q (q (q (w 0x133c1f1850914ce 0x251c4a445cb8b0e 0x5dc245483f907e 0x23024a3c0510917) (w 0x17742ce895b939e 0x24542cec5c50b7e 0x279612f8573127a 0x22c24f3c0090eed)) (q (w 0x1b3a3bbc0090eee 0x150c3e349e98212 0x264c44d49f78f9e 0x11262a884489413) (w 0x283667f80df0861 0x283e20c84390fae 0x1234004830b1cb1 0x6cc6e1852e8617))) (q (q (w 0x149a135c26b0aee 0x24f42ee874111a6 0x7c43a0c54b0ae6 0x17da469c009024e) (w 0xc544394a198a9e 0xf461e889dd145f 0x144c3f180db1905 0x196206dc48709c2)) (q (w 0x13c367465985fe 0x2acc0528077078e 0x5ac09a86410472 0x22412e817702ca) (w 0x1b3c0188402809f 0x54c44781350c82 0xbfc0f881771a86 0xc6004807904d2)))))))) (q (q (q (q (q (q (q (w 0x16f2052c4611cf1 0x1ec2ba8c090b4a 0x2c5211cc17707fe 0x161c38a8aed07c2) (w 0xfdc1fe88c085ff 0x36e23080da878f 0x36c2898c3b145d 0x5a06dc46109c2)) (q (w 0x21821fbc1b51646 0x273a1fec855092e 0x15e431185c50bba 0x1d042a8825f17e6) (w 0x24246812703e2 0xbd617a87408807 0x123420188d309c9 0x15e61fe88508807))) (q (q (w 0x314435824d0515 0x30845fd87230e76 0x280c3d483dd02de 0xc1446085750472) (w 0x71c4f684ed09e6 0x1314316854b04fe 0x17ec0328869114e 0x169c1288547115e)) (q (w 0x117421c8d01114a 0xe7c36189168517 0x15d411c8a030c7e 0x152c27684f31182) (w 0x1174316828b092e 0x2a5a11cc5a704a2 0x14bc0d48a5713a6 0x13cc2ba8a03073e)))) (q (q (q (w 0x230c451854b0692 0x94431682390f9a 0x117420185790b4e 0x100c2bc84e51cba) (w 0x167211cce5d08ba 0x2792145c93d0ae6 0x49c0f887410aa2 0x7b2093c009091a)) (q (w 0x27ac3e941ed838e 0x2c5c14c89a503ba 0x17ec66a81c704fe 0x1f4c3ce44038226) (w 0x1b5449687970c36 0xb644ff81dd0d9a 0x100c05e82630646 0x5e40ce81ed0226))) (q (q (w 0x944316854b038e 0x17ec43488a70b4e 0x228c24c84910012 0x123468088af114a) (w 0x92c5d944ed8af2 0x16760ee83230da2 0x29b416c8179033a 0x7b414b80650a8e)) (q (w 0x239446c827f038e 0x18b424b87bf0fb2 0x16722dec009016a 0x2464536819d05b2) (w 0x9fc0e381ed02f2 0x1f3446180650a8e 0x152c05a85bd118a 0x242d382510c5a))))) (q (q (q (q (w 0x15e4272857909da 0x8e453f8e5d024e 0x49e004848d0872 0x150c3908a3714a5) (w 0x322c2e58ce68473 0xfb42c3861114ce 0xc1c41e44ed8a86 0x16f613f81ed0b2e)) (q (w 0x188e42588590c22 0x172c54684db19d9 0x12542478611091a 0x136e2a183ed0b0e) (w 0x172e2a186f50e41 0x13e0b5823f009d 0x215c2c380c90c45 0x8fe42789b510ba))) (q (q (w 0x295c311ce1119d9 0x14bc2e581a9069e 0x20c404f839f00a2 0x1ec5e8825d0112) (w 0x5b40b787a10cb2 0x13145f9857d09da 0x215c2c3884b0c22 0x242a7884f07da)) (q (w 0x13e044804e813f 0x2f4416a857d12b1 0x2432c8915009e 0xb5612e8daa809f) (w 0x3adc03b806f093e 0x5b40b787a1009e 0x123411f809f09b6 0x18b442b884b10b2)))) (q (q (q (w 0x213c4da8495091e 0x1f04004885510ba 0x3b45b1404f90a2 0x20cc43b85670f52) (w 0xbdc0bc86270c56 0x3334181834b0012 0x123444681c70b2e 0x8ec560409f8a8a)) (q (w 0xc8c3d48b6318a6 0xc3c41985f90ace 0x127c0bc86270c56 0xfb4004854505ee) (w 0x22ac58e809f1d3a 0x27e2468439114a 0x7b4187859d0531 0xbdc24f827f038e))) (q (q (w 0x235446e8d9700ca 0x8fe00480b51132 0x1e9c47584ff18a5 0x20cc2db8a730f5e) (w 0xc3c2ef85f90ace 0x127c0bc86270c56 0x17dc2a0848d05ee 0x123411f80090bda)) (q (w 0x3242f685f70a82 0x5ac22583da89b7 0x8ec11e840909e6 0x15f419188331182) (w 0x127c0bc862b061e 0x8ee00482f7019a 0x13c04f84db091a 0x13c27281270616)))))) (q (q (q (q (q (w 0x165a04fc1270616 0xf321edc5870606 0x27e441c43cd8b0e 0x165c5f882530356) (w 0x10262c38545038e 0x15f446083b309ca 0x3343e887cf016a 0x125417b862b0ace)) (q (w 0x27c3e487d5091e 0x49c185804f091a 0x47c04889d6813f 0xd2410089611a6e) (w 0x15f42bf86831182 0x18ac36986070c12 0x295c16c81dd0c4e 0x224403281ed1232))) (q (q (w 0x1f7c43888c5038e 0x243e688c31146 0xc2c027809f09ca 0x213a027c127091a) (w 0x1d143b2898b0506 0x1e5c3c887930cc6 0x131405e854115d6 0x17ec53f8bef0c1e)) (q (w 0x218442e88570af2 0x123442a88591096 0x242439640918012 0x23bc24b88aa813f) (w 0x236424b88a4819b 0x295c54b888c8507 0xd260e38e5b03ba 0x126458a88a70811)))) (q (q (q (w 0x165c1838305092e 0x20f2204c5870a8a 0x112e45788e50192 0x44c0a288a71829) (w 0x1cb4077844b092e 0x9fc5ac89090d7e 0x165c1838305038e 0x188a26dc5870a8a)) (q (w 0x1024457844b092a 0x136c26484fd099e 0x2d413f8597060e 0x102614185450b0e) (w 0x20f2225c9bd0f91 0xdcc39d83070cc6 0x238a1b9c27f0a12 0x253c3b282351d76))) (q (q (w 0x1afc36289231386 0xb744d244db8b0e 0xe12276cc63162e 0x253c3b28ebb17b6) (w 0x393427686bf0d8a 0x9fc2c385430cca 0x17ec66a84ff09fa 0x133c264849906fa)) (q (w 0x112c20484e4870b 0xb742d54409819a 0x230c21c83b68b3b 0x95c04b8376876f) (w 0x1ae41f0834f078a 0x161c17f866f134a 0x237c3c889e10f26 0x335c3bf40978a86))))) (q (q (q (q (w 0x139212bc56b089a 0x25a17fc8c9076e 0x1e5c3318257162e 0x150c2fd858711be) (w 0x228c17f8ce2812f 0x24418584090f9a 0x218a027c127009e 0x218a048c83f05ea)) (q (w 0x3614478412793ce 0x28f472c4257891a 0x1edc4338b8a85eb 0x39aa17fc00905ee) (w 0x236a17fc2ff02de 0x7c40fd82ff038e 0x12344f3889f093e 0xbd43bb80c90012))) (q (q (w 0x1234048812704ae 0x49c41f8dba8123 0x246246809109ca 0x2443e08d850fb5) (w 0x13ac3ab4091891a 0x15e4093ca7f1cb2 0x7c6004848d10c6 0x22fc0fdc6611161)) (q (w 0x32e432142578012 0xc4c0bc8da485eb 0x2fb416780ed05ff 0xd3c1ab8564876f) (w 0x161436a87b8878b 0xf145298ccd0dee 0x124403283b717da 0x22bc453888d0932)))) (q (q (q (w 0x71c13f80cd03f6 0x2e6c17f40cd8506 0x227403282cf01da 0x7ec06680c9092e) (w 0x2d414181c704fe 0x1a02066c30b04ae 0x1b0408c82db0e72 0x7c406684e483f7)) (q (w 0x112c09387da819b 0x13c2468091019a 0x117427840918012 0x177c0238458819b) (w 0x24c27a831312e2 0x19416780ed02f2 0x17b413f81c71122 0x13943e680c91186))) (q (q (w 0x215446780cd1146 0x1162027c04f0122 0x13c1634091916e 0x5e41878322819b) (w 0xbdc24f825b024f 0x7c6246800910be 0xc44b08d230561 0x2a8c48a82730c82)) (q (w 0x95e004817905ee 0x3a043678d611749 0xbfe012833e8507 0x33602780cd03e1) (w 0x59a0f8cd8511e9 0xc2e09a8aa31cae 0x2204476838511ad 0x241a1c2c89b11c2))))))) (q (q (q (q (q (q (w 0x253c2268c011d62 0x17ec398872f125a 0x17ec66a8096876f 0x1e444f08b24812f) (w 0x235c50488df012e 0x123444d83ed0a12 0x12441db8497115a 0x23b447088810932)) (q (w 0xc2a1c2c8f3070a 0xc2e00481790212 0x1f5c06682c70709 0x3aa21c2c04f1196) (w 0x393427686c70d06 0x226c46b866519aa 0x2384440837d0bf6 0xb745f843c584fe))) (q (q (w 0x2faa204c6c11252 0x238427f84cf078a 0xf1624884991102 0x112e1ef89770fa5) (w 0x1b1c3418ea70811 0xdf437e8e4d09da 0x17ec3328cd50896 0x4e4158440984fe)) (q (w 0xb9470a833507f2 0x5e413a819d0646 0x18b418580090a9a 0x15d41ff83b08563) (w 0x1ecc1588b61156a 0x226c46b840902de 0x191a158c88111c2 0x5e468b807700de)))) (q (q (q (w 0x1ff40a743b18012 0x5e406c81351546 0xac4456414f8012 0x12341e288f31196) (w 0x125c248849910be 0x2692158c8cb11e6 0x248c58b859d019e 0x47c33e867b1362)) (q (w 0x1b3c03280391c9a 0x22041be829f1136 0x13fc267830b11c2 0x126442f848d098a) (w 0xf1624b88ad0922 0x100c0a2830503f1 0x7b466a89ed0226 0x7e613f85fb038e))) (q (q (w 0x5e41ff807b1059 0x7e446b44038012 0x226c44088e10072 0xc2c55a8ba483f3) (w 0xa7c0fc86cf01b2 0x22b41c282b1078a 0x23cc24c8491092e 0x232c42f87d7019a)) (q (w 0x22b206cc04f091a 0x3344798497053e 0x7e6246804f1196 0x2e04367804b0595) (w 0x13d4189824502f2 0xbfc06282988097 0x7e402542b1867e 0x125c45680d911ea))))) (q (q (q (q (w 0x217c46580cd11e6 0x1e4202404f809e 0x16fc11088070796 0xbcc2bb81b31216) (w 0x37b2066c54d04ea 0xa5206cc0510296 0x39ca0fcc4d909be 0xd045438bd312be)) (q (w 0xa7c218815f1d02 0x57e28a845b0832 0x116c42f8193091a 0x21ea110c48d03f2) (w 0x1abc33182958d32 0x16b416d82dd0ed6 0xa7e06485fb1396 0x17540b281f708b1))) (q (q (w 0xb2e20f895f0272 0x1d8c19d89e11a4d 0x82214fc5ad053e 0x1d9475d8825012a) (w 0x1afc362894f0de6 0xd3c14f86171232 0x161c66a809709aa 0x3242fd888111c2)) (q (w 0x10e446b849b0926 0x23b40cc88f309f6 0x23d411088ad10be 0x135404b88d6853f) (w 0x13ec21c829f07c2 0x324476888111c2 0x884456849b0926 0x217c0cc88f311ea)))) (q (q (q (w 0x282447640979136 0x25e02787d7012e 0x374a110c33b1bcd 0x32bc20383450746) (w 0x1bfc57e83130bba 0xa7c5c08942853f 0x64c37f8dd90626 0x123404b84e11976)) (q (w 0x57a04bc04f10be 0xb1c04b415f88b6 0xa7e2c78e02812f 0x17745c0804907ed) (w 0x257c165819d02d2 0x107c0c982750272 0x242a680110ef2 0x123465d8ca507ea))) (q (q (w 0x12604b885f009e 0x25c024880b0521 0x217c45f804f10be 0x1261638009012e) (w 0x118404bc5ed1431 0x196a148c04f0092 0x13c024848d08c2 0xa442a9804f09c6)) (q (w 0x11a027c9570093 0x2ad45e988f507b6 0x235c52d817f065e 0x43c67f88ed1412) (w 0x35436783410872 0x33fc57f8c65085e 0x123421c88ad0832 0x23cc42f8049021e)))))) (q (q (q (q (q (w 0x1ecc2b3877081ab 0x2f421285cf042a 0x226c1f684db107a 0x123c21188e1016a) (w 0x1240c582f7092a 0x165c183830304fe 0x23d447685870a8a 0x217c47980d51b0a)) (q (w 0x235c465804f091a 0x123417b89a081ab 0x35647980d510be 0x125c45684191419) (w 0x123421c88cb01aa 0x162a06ac049021e 0x118c73a421588c6 0x12406a848d032e))) (q (q (w 0x13f449f40d590be 0x16d2148c6bf09b6 0x194c51b8b470ed2 0x213c61683ed0fd6) (w 0x21742a285ed001a 0x1440878649057e 0x109400484650256 0x12341e08851017a)) (q (w 0x192415f885d0b0e 0x20f217fc105021e 0x165c18382ff0522 0x161c0ba827f038e) (w 0x21742a289e710c6 0x21640878649016a 0x214424a848f0c22 0x397415f848d0782)))) (q (q (q (w 0x215402783c10af2 0x35415f8465091a 0x2b54023404f8092 0x165c18184e30fd2) (w 0xf4442e85450b0e 0x36c431896d137e 0xafc324804f09f6 0x12408780d508ca)) (q (w 0x1f2c4d24049891a 0x270c3b28c39148e 0x171c2fe85ff0ad6 0x27f4510872f0e6a) (w 0x226c1f68a2918ba 0x205a027c88111c2 0x37b40b78e25170e 0xa0c08582570f66))) (q (q (w 0x5e47198aa31136 0xbdc47680491412 0xc4206ac8cb097e 0x26e437584c9099e) (w 0x9fc06483730cca 0x1dc037892e84af 0x5e4045816b1702 0x9c0ab428384e6)) (q (w 0x11440aa81531702 0xa0c3bc804700f6 0x3572013c27302f2 0x13144c485030b92) (w 0x1ecc0188961004e 0x161c48a825702de 0xbdc30888e10092 0x235c06a88ad0192))))) (q (q (q (q (w 0x232c476889b07da 0x35423a81f10012 0x7c19040318fae 0x32428586eb0e76) (w 0x2fd423a8bd2808f 0x25840fa8aa500de 0x1ecc139808b0506 0x38cc279804702de)) (q (w 0x23b4440804902f2 0x1f5c46580d5115a 0x2401884c1179e 0x253c41e890e8063) (w 0x1cec397822f0cc6 0x9fc4c485030b92 0x24e44a889ac81ab 0x133c5f88153934a))) (q (q (w 0x308c251856b0992 0x23840248d090cf2 0x17ec4768cd51102 0x55e46b88ed1412) (w 0x1b3a0f8c01f0711 0x53e1d88b81029e 0x232c018815711e5 0x13c16c826682af)) (q (w 0x23b427a831302f2 0x95e02480090bde 0x12c1d8828302c5 0x5bc3d984f50626) (w 0x235c4768a0904ae 0xfb40f88a2884af 0x23b412b88ad1136 0xe8405341f18092)))) (q (q (q (w 0x1de403d8475004e 0xed413982830c82 0x1ecc27a8313048a 0xb640f8816d02de) (w 0x23cc12b88ad033e 0x17bc3eb88cb0062 0x1f72013c15711ea 0x73a018c4130822)) (q (w 0x24a42bd80ed116e 0x1ecc181896102de 0x79419187790192 0x5e448a8b61115a) (w 0x9d446587d70df2 0x2401387ed05ee 0x55e4e68c62814f 0x73e25e84ab1181))) (q (q (w 0x2fa4435801f0e09 0x1acc3578b0b1256 0x17ec0ab82db05ba 0x1bc0b081f483cb) (w 0x5e45b08bd308a2 0x1be00487b312c2 0x1bc0a581e715b5 0x11403c8bc10b4a)) (q (w 0x11d40f2816f0f66 0xc0c4b080cd115a 0x9d44408323024e 0x235c66a82d902f2) (w 0x22fc47a85fb02ae 0x1243eb88cb004e 0x226c47080a711e6 0x2140a740458012))))))))) (q (q (q (q (q (q (q (q (w 0xa0c4608c550956 0x53a037c17916c2 0x21aa066c4bd0806 0x7e4828507003e) (w 0x7a037c0cd00dd 0x7e35786b317d2 0x49e16d82dd0d5d 0x28ac4fe83e717d5)) (q (w 0x3354332864f024e 0x49a0a7c5fb04fe 0x53c46b416190d6 0x23d444088e10092) (w 0x796004889b117e 0x2b0c03c8bc10ef1 0x3340378e5712c2 0x22b40f2816f0f66))) (q (q (w 0x2f406480c5017e 0x9d446587d7008a 0x5e405388f3004e 0x9e163885f0012) (w 0x274045816304c1 0x140a022c009168a 0x1cc469b8a53176a 0x1be1f6867d0dde)) (q (w 0x1e7204ec5ef1301 0x1cec2ce86190e0a 0x19f434289b1125a 0x240c08f84c9099e) (w 0x782053c5fb00ca 0x1a944d680cd971a 0x151c36686d1125a 0x1fbc0e3872d19aa)))) (q (q (q (w 0x1e720f2c5fb04fe 0x10b430c84110672 0x79e4c3892d0852 0xa409b86350401) (w 0x30241dd8073029a 0xffc03d8575133a 0xa600482790296 0x177c45b83d5089d)) (q (w 0x268458d8bcf0baa 0x2417b85730aaa 0x95e2e68cdc83e3 0x12cc0c981f902bd) (w 0xcec14a415f804e 0x261c117842d024e 0x55c33e867b1362 0x882130c5fb0192))) (q (q (w 0x25bc110c33b140e 0x37b41f8811b01de 0x3246f588810f66 0xb5a133c89b115a) (w 0x26ec359842d0676 0x32435f86c7045e 0x46442d887a8507 0x46613f80c9003a)) (q (w 0x1c240b9822f0d25 0xcec02d842d023e 0xa0c08c80ef12de 0x99a02dc0c91bd6) (w 0x13ec02d80951326 0xb741308deb0506 0x17ec064815705b6 0x217c0cc88f31136))))) (q (q (q (q (w 0x1244708881004e 0x1b3202dc8ad0fae 0x173411540959d4a 0x261c49684290c32) (w 0x1b9c2fd867d0cf6 0x16c47a41198d0a 0x16e42f815f11da 0x138432882d90901)) (q (w 0x22b4064805b0bde 0x23cc3eb804902be 0x9c42f81930332 0x104c756405b8012) (w 0x261c11781450852 0x32433e867b1362 0x1b2c4c8415f84fe 0xa0c52b8145126a))) (q (q (w 0x57c69b8deb01de 0x194416e82db04fe 0x10aa0afc5fb0192 0xb1c02d417385b2) (w 0x806004820080b7 0xbb2115c00912c1 0x2439b422f8012 0xa4600482e484cf)) (q (w 0x2d5a14ac0091681 0x243b742e58012 0xbfe004886685db 0xe1a185c0090665) (w 0x243c243118012 0xcce0048bf68643 0x2e2132c00904c9 0x245a640b98012)))) (q (q (q (w 0xd060048804867f 0x127a1b9c0091471 0x246cc43858012 0xe260048d42870f) (w 0x20ca1d0c0091b65 0x2415143a38012 0xec6004865e8547 0x15521dac0091689)) (q (w 0x2452a43bb8012 0xf160048a7e8783 0x98a0cec0090339 0x2432342638012) (w 0xf4600487e08797 0x1ff21eac0091c89 0x2472b43db8012 0x576004815c87ef))) (q (q (w 0xae2201c009088d 0x2411642b98012 0x236004808c845b 0x52059c0090165) (w 0x2417440158012 0x153438e85308013 0x22b4064865105b2 0x101607088f485d3)) (q (w 0x194416c82e90645 0x64c0d288ad0192 0x9c0cc88f30092 0x1f5c42f805b04ea) (w 0x2b5c7314027858e 0x16e2a48587038e 0xf3c16084bb1cc1 0xbbc28141a58832)))))) (q (q (q (q (q (w 0x33c63f87f88583 0xba60828026858f 0x136c4dd89c50b59 0x10ac26486c70ec2) (w 0x9fc2c380d5052e 0xf3e4ab802685df 0x1026031825500b5 0x35c04482910645)) (q (w 0x59c09b84090f66 0xb0418184c502d6 0xfb42a180490b2e 0x9c42f818b0b0e) (w 0x23b446588f505d2 0xba646b83cf1136 0xba4013800f10bd 0x1f4c4ba8636801f))) (q (q (w 0x17542ef809085d3 0x15cc58d8b610ef2 0xbdc3f689150776 0x49c1b788208123) (w 0x79c352861d0526 0x1b343688987125a 0x95c376436f8a8e 0x2fa419c833d025e)) (q (w 0xfbc03185470c62 0x2f241cd89f084af 0x151c03183ef04ae 0x2f0c3bc42578bf6) (w 0x9e40c48d2316c2 0x19bc3a682570f66 0x34bc18183050d66 0x1fbc1748cd506de)))) (q (q (q (w 0x9fc04888f30bf6 0x22040248129038e 0x22b40c585a711c2 0x235c013810508be) (w 0xeee1e7885f1136 0x7dc73983a11c8d 0x21245bd832f00e2 0x12ac25e877916c2)) (q (w 0x10640828a0f0256 0x1c60c5810f01be 0x2d8449983930add 0x95c0b887fb098a) (w 0x1acc337868f0e9a 0x34bc18183050ce2 0x1fbc66a82e906de 0x41404888f30bf6))) (q (q (w 0x43c47088810092 0x22b40e3818b0b4e 0xf3c46b827f00e2 0x226c42f80270776) (w 0x232c007885f080a 0x1c603d83b0801f 0xc0c08284e30ff5 0x23d447685870b2e)) (q (w 0x634231800b042a 0xf3c2a38027001e 0xf3c0e9889b11ae 0x26b448689a48017) (w 0x2c52007c987125a 0x4a40c4402785b6 0x2fa426d87188123 0x8220c4c4c904fe))))) (q (q (q (q (w 0x253c3b282351d76 0x1c2438786d51386 0x62419c842d0e26 0x9fc02380d502de) (w 0x3241f682210b0e 0x21644258611008f 0x21444da885d10ae 0x1174272884f0f82)) (q (w 0x1246dd84611c36 0x33540a941898016 0xba42b584c917e2 0x17ec33c8c230946) (w 0x2234457854307da 0x229443488a71156 0x7de272885682a7 0x7dc2a188e5008d))) (q (q (w 0x21ec6f58282808f 0xa6c16d82098192 0x15ac5f4869b035e 0x19e461181190aae) (w 0x88402385fb0946 0xfb406481f70a86 0xd5c0e6886c808f 0x15ac74f8bf11042)) (q (w 0x308c17484c917d6 0x161c2fd84a30cf2 0x1f443e789f70fb2 0x54c1f68363008e) (w 0x7a023c35d08ba 0x55c66a82db05ba 0x11c345401f8bf6 0x11e0c4800b0092)))) (q (q (q (w 0x82466a8699024d 0x386a08cc2db0bf6 0x36ec0058461008e 0x32f42cb40478016) (w 0xd220a9c2f700b6 0x1b5435486630eca 0x626514873b0e6a 0x6240b6815310a1)) (q (w 0x2c7443488a51576 0x54e455888d00ca 0x189412781c315ad 0x278415888968313) (w 0xa043c487830cc6 0x1b8c0c48b15135a 0x308c17484c917d6 0x22bc2fd84a30cf2))) (q (q (w 0x223403283ed02a6 0x229443488a71156 0x165a0a9cabb0f92 0x73613f81ed107a) (w 0x32cc497802b0a4d 0xc8c115857f00f2 0x1304279808b07a2 0xbdc11d85f5095a)) (q (w 0x118422e88570f5e 0xce426488868057 0x18dc2818bdb0b5a 0x1bbc3988761112e) (w 0xa9429d420987da 0xf3434289c31a6e 0x6ac443876b0ebe 0x104453682e919da))))))) (q (q (q (q (q (q (w 0xce42e885c90b9a 0x26c44c3842d0852 0x184401585870412 0x24041f683631576) (w 0x3240328a3b02da 0x2362015c45d02a6 0x73210ac8d102be 0x8540c4858711ca)) (q (w 0x73603283ed0192 0x194417484c9004d 0x7342fd84a31846 0x19401582150312) (w 0x11740a98abb0192 0x2f6a013c3ed06c6 0x20f46b386c50eca 0xbbc2cb82c7060a))) (q (q (w 0x1f442c383ed04fe 0x54c55d87cf0c22 0x1aaa015c3ed06c6 0xc8c66d83031776) (w 0x253c4f0818f12fa 0x1cbc399824b1666 0x1f441f6850b187a 0x22c1e842358b0e)) (q (w 0x8ec19184ad0503 0xb043cc8303098a 0x161c1f684090b2e 0xbdc11a816d05ee) (w 0xfb41b18abb0f82 0x1184013802b0f9e 0x30f214dc45d02a6 0x269412781891536)))) (q (q (q (w 0x1a3c1f6865105b6 0x161c3e883630d5a 0x13242fd82e90cf2 0xfb42518c230ad6) (w 0x72463d42b18f9e 0xac466d835712fa 0x726251867917d6 0x1f3c2c3829b0fb2)) (q (w 0xfb41b180270fa2 0x9e22e81531576 0x12b419184f30501 0xbdc2cb823b0606) (w 0x5dc4498abb08c2 0x213c06489010f4e 0x54c3e388930b0e 0x2112140c02708ba))) (q (q (w 0x14c02c89870ee6 0x269431281890ec2 0x19e461184cf0992 0x219400f40538946) (w 0x7e44980c9112a 0x104402cc73d1349 0x261c3a284290b9a 0x140446f878f0f22)) (q (w 0x14c1f183eb003e 0x22740cf82db05ba 0x225444980c90502 0x2aec01387c710ca) (w 0x782013c45d02a6 0x2520e1c1c3044a 0x133c04ac1dd01e6 0x71c06a8a57059e))))) (q (q (q (q (w 0x1844032827f03da 0x3b41d0816a83bb 0x12b416784f30116 0x63c11f827f038e) (w 0x21740ee83dd0816 0x21f446e889900ca 0x35120eecabb11aa 0x2e9c282841306ae)) (q (w 0x261c379873b0852 0xce433e86810d0a 0x8840328803023e 0xecc04a82ce844b) (w 0x9fc0f681c714ae 0x17345e64095895a 0x261c4e184291662 0xda433e867b07be))) (q (q (w 0x194401811f044a 0xbec3ce8a22844b 0x140c19c83570992 0xba41108897174e) (w 0x1cfc51142818bf6 0x241c60084110466 0xa041f38501058a 0x79c37787310f1e)) (q (w 0x67c17482db05ba 0x8940ee88ef0bf6 0x21f446e88991026 0x54c01387d511aa) (w 0x10b2013cabb08ba 0x21c42de41dd95e6 0x230c2c380c9118a 0x1f34308845d1146)))) (q (q (q (w 0x118446488911576 0xc45d34233804e 0x1a044c386f30852 0xc603281dd0cfa) (w 0xd5c01e8afb01f9 0x2bc59885cd0822 0x71c41b403d8852 0x2332057c6630daa)) (q (w 0x228c464823302be 0x1f3443888c51122 0x9e230845d004e 0xf40b58ddd0e25) (w 0x12b41d984f30116 0x34dc07684610476 0x2aec018811f02da 0x67a07ec0c900ca))) (q (q (w 0x222446d818902c2 0x1edc07e88f711d2 0xc44318d370f4a 0x32403283ed0442) (w 0x23a4478889f1162 0x9c3ed88db119e 0x117402480471576 0x29b2013c00b08c2)) (q (w 0x81c2e8869b035e 0x10ac3b2842905ae 0x1541b68663130e 0xcec39d87310e6a) (w 0x26e45148a79064e 0x15fc151404787da 0x17b452c85c300ab 0x6be013800b01fb)))))) (q (q (q (q (q (w 0x6cc75b82a30119 0x159c4aa41b5836a 0x1724208852f148e 0x10b421483370672) (w 0x3bc70f8a0a840f 0x1a143318deb12de 0x6d410387130daa 0x262c16d82dd04fe)) (q (w 0x3444da819f0442 0x212c42c885710c2 0x18b4023816d09ca 0x2c22e80271002) (w 0x1a2c1f681af0092 0x32440040478016 0x11e005845d008e 0x11c00584e50f81))) (q (q (w 0x37c2023c00b06ba 0x2c21c804709ca 0x14a401a8706808f 0x5ac2b3810b0a4e) (w 0x190c2c28cb912aa 0x5e42fa85dd0bf2 0x2fb404e8313048a 0x117445588af07da)) (q (w 0x389c17f40358c5a 0x5e407684f51712 0x240416c832b0f5e 0x23641f686510442) (w 0x6be06488d111aa 0x2374018836916b5 0x270c21485cd1afe 0x200c33e867b130e)))) (q (q (q (w 0x168a0dac065023e 0xc4c639864312e2 0xb3c076820789ea 0x5b4064827f038e) (w 0x3240d781b500ca 0xebc2934035806a 0x1cb44aa86cd0ace 0x190c2fa80ed0b0a)) (q (w 0x5e410385dd0bf2 0xfb404e84f50626 0x1f3c3ea8d010fb2 0x118422e8439006a) (w 0x34da01ac0fd1576 0x2184018819f02c2 0x8840c4884b10b2 0x19442880c910ae))) (q (q (w 0x1f040d7c85d07da 0x2aec22e80fd006a 0x2e2430682fe806b 0x213c16c87a7013a) (w 0x3f444e819f1202 0x1f1c44688990192 0x81a01ac45d006a 0x71c16780ed02f2)) (q (w 0x37c404ec8c304fe 0x224445180650fbe 0x9c02380350f9a 0x12421c845d08c2) (w 0x42c0d240278016 0x32a45f74035904e 0x25c0054047817a 0x17b401a4097804e))))) (q (q (q (q (w 0x3960728114806b 0x41c05981150eb1 0x42e2f684f50842 0x1cec52986390a05) (w 0xfb434086850de6 0x8ce2f681a4836b 0x108411dc32f0621 0x10cc5f784bb156a)) (q (w 0x3b408d80bd022a 0x1942f681b50466 0x249c40f42338832 0x1bf441e8b3110d6) (w 0x13244d889870672 0x1bc11081dd099e 0x2294163827f01aa 0xfb403288d111b6))) (q (q (w 0x2cc445840d5816a 0x15642c38589130e 0xd2c5298ccd0dde 0xb3c07680f308a2) (w 0x916032827f038e 0x360413f883d1a5d 0x1cd436a86630eca 0x91426285030e76)) (q (w 0xfb403280d50312 0x54c45840d58c22 0x54c06480d482a7 0x35607e8abb0466) (w 0x71c16780ed0349 0x235403285ed04fe 0x18540754047808e 0x217404a823e81d7)))) (q (q (q (w 0x237443e88d500ca 0x3f447840958192 0x2aec02388ab012a 0x278c281404781aa) (w 0x14841a584c514a6 0x2561f685ed1886 0x2f24262810713d1 0x2f408a8433066e)) (q (w 0x6d404a80ed0236 0x2aec20c83ed00ca 0x35610a88da812b 0x1b24523834f1999) (w 0x24b45bc8b17001e 0xa640d584130822 0x26c44c384290ba2 0x73447b400f8192))) (q (q (w 0xce406a8189001e 0x32411081dd064e 0x19455d815300de 0x6ba007c3ed008e) (w 0x11c55d800f0026 0x5140b0400f812a 0x7b46318cd503ca 0x5bc2fd806504fe)) (q (w 0x235404ac0a700df 0xc4206ac8dd10fa 0x2ad40b181070842 0x2f408a843317de) (w 0x35620c85ed01aa 0x23c40a9c01310b9 0x89206ac8ef01aa 0x3240a988f100de)))))))) (q (q (q (q (q (q (w 0x237447780d51156 0x11c00788d510fa 0x7fc396400f9576 0x69427980ed1022) (w 0x183c0e38b490286 0x1f3c3ea85870bda 0x11c07587da808f 0x27a023c00f1576)) (q (w 0x1acc3098be901da 0xb1c2cb830507a6 0x1f4405a85ed038e 0xfb43e786790b0e) (w 0x2aec3ed8c230ad6 0x1f643ea83ed0f9e 0x3c085800f008e 0x6ac02b87fe808f))) (q (q (w 0x19c432683390496 0x1a3c34a837d0646 0x133c2648303060a 0xb042cb816d02e2) (w 0xbdc11a8409058e 0xac06180cb0f82 0x1f4405a8abb0b0e 0x1f243ea83ed0f9e)) (q (w 0x154a015c00f008e 0x3c01587db124a 0x2d42c381c88057 0x15e1f687cf0fa2) (w 0x15c3ed80130f81 0x11c3e4802b0fb2 0x25c55d800f0faa 0x3e013800b0092)))) (q (q (q (w 0xae007835d0015 0xd600580270069 0x1c4c3a587970721 0xd444680c9015e) (w 0x1f1c01385ed0092 0x2264449889510ca 0x2c0158abb001e 0xd407e889e806b)) (q (w 0x1c0a01ac00f0016 0x184c7408109022a 0x226444985ed07a6 0x1e5a023c89f113a) (w 0x7c28088df015e 0xb6c16e805307d6 0x227c023888d033e 0x2aec449889510ca))) (q (q (w 0x4c44e88990f8e 0x3c0158035109e 0x3e013800b0092 0x4e27184b30789) (w 0x10843b38e810229 0x7e2f6876d020e 0x137c0fc84af1181 0x9c009801e8057)) (q (w 0xeb2009c00b001e 0x2bc0e387130e96 0x228c2c387df003f 0x231446188c9119e) (w 0x2a01acabb10e2 0x25c0098035014a 0x2292023c049001e 0x2d446888db02be))))) (q (q (q (q (w 0x15e61486d080a7 0xf74136872d167a 0x61c577814510d6 0x9fc45381ed0d5e) (w 0x1be2c38597060a 0x155c2ad845514c1 0x1fbc03780c9003e 0x161c2fd827f19aa)) (q (w 0x1e6a037c0b51576 0xb3c07684e3030e 0x22c4064827f038e 0x1942f6805300de) (w 0x21640af4053862a 0x14c43180b510a2 0x5140778eac80a7 0xb3c2c98113162e))) (q (q (w 0x9fc0e3801f03da 0x23c445580c900ca 0x14c46a887d11ba 0x12401a804719c6) (w 0x25c55d800f004e 0x1cb2009c0130016 0xf1c0768b3300ae 0x138c57787fb07ba)) (q (w 0x2aec2cb8303171e 0x1f542c387cd062a 0x4c3ed87c10f9e 0x2c04b800f004e) (w 0xac0c384848027 0xae448884f062a 0xb640fe8a1f0645 0x61c2cb861d0606)))) (q (q (q (w 0x22743b587890bf6 0x219455d821d015e 0x22642c387c7112a 0xac446884f1126) (w 0x1240098891113e 0x2c04b800f004e 0x3c01384f10027 0x1f7c04e88548057)) (q (w 0x1f34032802b1146 0xae0098097001e 0x247c2a9831f0e15 0x224201ac61509c2) (w 0x25c00980350056 0x2a007c027001e 0xb02009c00f12da 0x4140be87fb098a))) (q (q (w 0x165c20483030f42 0x161c1f68abb08ca 0xafc43182bf10ae 0x1fea013c2bf10aa) (w 0xae08284e30302 0x119442b85970606 0x218c15f88570b0e 0x3c0098abb057e)) (q (w 0x3c00980270016 0x2172013c0490016 0x3c0138035857e 0x181423f40278016) (w 0x146c34e404788ca 0x106402686cf020e 0x18946df404d88ca 0x39fc4d6811312fa)))))) (q (q (q (w 0x1afc37687090ebe 0x2534229840d0efa 0x2184026885101a2 0x2d40068465008e) (w 0x216442b862d1576 0x3615f885507da 0x13840c6838f1815 0xd415f8465001a)) (q (w 0x2c0078049004e 0xafc427400d8026 0x2c007800d0027 0x3e4c382d6801b) (w 0x2cc414583b31b5d 0x24546f589bb04be 0xa5c33e86c7045e 0xbac06482d90856))) (q (q (w 0x1544224845d10a2 0x9fc272884f10b2 0xe4c2b38d30804f 0x6a43c38d3f0c32) (w 0xa0c4108a571376 0x4646f586b50032 0x98416d82dd024e 0x212c42880c9033e)) (w 0x17ec1748cd510b2 0x35909e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1144053407936053374),(2,25389877416324768745963524),(4,1148538311436017716),(5,16644759605),(6,16107888693),(7,1032564399897826882286254080004),(8,1085491220154261697),(9,16711360584),(10,1013416031782568110),(11,8560081975006121230376),(13,10920940888539839766533),(14,93097618525725993520513029),(15,1416247061962520352203813607723207342568972308),(16,762596453855854156518502096902),(19,626472924402972397794062827545),(20,596749063505098519399546101801),(21,1013428677844123801),(23,9261256434028138045573),(24,382494994799704625304445704581106295316500),(25,1044959372592316565),(26,2587175034380749314611668517889980092566011929),(29,3172943575015552524292),(30,31058091874351789450603093204943544541641686835220),(31,139101174456372),(32,3813808560819881709149160973381030672651722774),(33,594278926303732231059180494983),(34,8855396528215966269585),(36,14429167669),(37,9408956488511254962308),(39,5030347100871427401012342979788832),(42,140204713025727),(44,3991987215781190081523141863065974379204935721),(45,314470925933356871581981548552),(51,15680241409547749892113),(53,79723788034088),(56,8117504253867590819976),(57,684622468900487209),(64,74961518311344329976971412),(67,594277112988789785409853915271),(70,8191210147224979947652),(72,8892308037358897537169),(73,1148555360644817089),(74,11602063195353064818041053460716127041939103227924),(76,1121513967912140825),(80,8301732974134400450693),(82,139104932864215),(83,1416267479901314601242658790228177182959804436),(84,4686022485557973000214),(85,4685896383670572982345),(86,155037179535383),(87,8782597827191486412068097249058841),(88,126033542186047456325828627),(89,1121518367436087445),(90,67),(92,8191345245317726650516),(93,14429610036),(102,402912933776525056609226295581475596271624),(103,1396185707030372393),(104,122609976475774),(105,122060555886739),(107,1116998822943662096),(108,9150670540783027953673),(109,1148554809278431447),(112,140203907539137),(113,10000310324),(114,118761685950597),(115,14295408692),(116,990910679573217332),(120,3925312291963820732886496538083335138504343577),(127,136349710737540),(128,68010121106633660036661350),(129,136354543149262),(137,1387177408263987241),(138,972895731307413637),(147,14610384314609596538926),(151,257519336601526065335468851208),(157,9076798002144061571207),(158,89464680084040121072164881),(162,11363433067675876794373),(165,1085480223091335304),(167,11602063187185789429733268229183965044634946781188),(171,4612235508163488948244),(172,9335065928324133093429),(173,108204469161160858294099992),(174,8117504247270386958481),(177,131956228137166),(185,15385435788386578636820),(196,34155991790795351010910216),(200,9408920465212264087697),(202,4169428084752600719427),(204,16980385985),(205,6287809446716622969688733140688914),(206,1144046812074090687),(208,567611759686275942131999975524979404349446),(209,631424986976148924754170093608),(211,1013431976446304449),(216,1315079681447600132),(217,11611185192),(219,11611185204),(221,11074052148),(222,774709854475821097),(225,7748766923128263027132948168384520),(231,14832804046),(232,96218475716648),(233,136352327180329),(234,3210116314379764178969),(235,1139547611097202740),(236,1639371844329504829),(238,257519336601517054287587475464),(242,1416267479901497170169515175437945275844526088),(243,567611759686290794390156833034557498687508),(244,136352327991337),(247,1806001728584532012),(248,9335169526510269423809),(249,3210116313280722411545),(250,74960522038530166714597392),(251,16710942760),(253,93546427804270399044435383900377514068403545780174868),(256,12483674284),(259,9408920459712893550742),(260,38000458836722414137413810232973058384695002472473),(262,114859316620756203868667949),(264,1144046812073926821),(265,139102583947366),(267,123709353918617),(268,596751481799333499039818096680),(269,8117418667880270217364),(271,3468379737510031597588),(272,257519336601517054284701794309),(274,11601851327384144453445919559189149838409380077588),(276,1062190941012775680964485652501),(277,12953575596),(278,9408830365177337749556),(280,33853833920188962826395664),(283,31243031957005462884253126987209399862195376168985),(284,2576145825246059586588930862293017),(285,972895730904744068),(288,16711360619),(289,999917878961578119),(291,572010484829167689),(294,14610298719827592028177),(296,136902150586440),(299,166625616127626838878929178409833922495746285761415702990916206609),(301,106114751782952),(302,97318524297256),(305,1085488469428805780),(306,1148550408010080308),(307,12685000756),(308,97318390079528),(309,8892375595202404261928),(312,1013422626436186257),(313,106114751537192),(314,132504104607784),(315,132503030603816),(317,102815344263220),(323,93695662009124756369096708),(324,12550823988),(326,1013430327178862752),(327,229255355711541),(328,12953559214),(330,139101174472878),(334,1751936540608749572),(335,21104030014093996422269803700605632556),(336,846774597487591476),(337,17114325164),(343,1860038328989687878),(345,12953264180),(346,911217564834492595091093708822),(347,16710533160),(348,1148550409084174522),(349,12953264168),(350,15976028920992280567830),(352,314470925933356883129806749737),(353,49187358565163374123765973602665807880),(355,38387564173814434242093097),(356,136355549880361),(357,8302034752697527435414),(358,9408771827179080302737),(359,1844845557902167146504),(360,1878070867628875802),(361,8302034716959037333646),(362,6457081081462711713832),(363,1002834193910409017964586123268),(367,54504919637412299927881258994663759942),(368,1121514519011107012),(370,1148553159809286316),(371,12952436776),(372,38387896242242555535286345),(373,1139547611097366716),(374,1139516821348687924),(376,139101174472756),(378,1148549861274534031),(380,97868145918004),(382,8032775075259019681438149892390972),(383,106115355779217),(384,9298023808194401632309),(388,4649056922774018572332),(389,116008275722372),(390,4685950410921437724716),(396,132506252460237),(400,9408947495606255329332),(402,106390084321065885277790281),(404,68627642574071256218776735125933989913),(406,27381252195),(408,137453853434069),(409,132504104681649),(410,999903582626201745),(414,99135754568056224505733137),(415,1148553161084747969),(416,140199410892852),(417,1013427027905290373),(418,119860593467525),(424,517249969381977047726216280651070498684988),(430,16710697000),(431,111225787599515054718165033),(432,9076798001593970188423),(434,8117526771865392193681),(435,14362927238),(439,1906518000087153888260640454919097535933563884396825903145),(440,1085473625820241981),(441,16980385966),(446,15053020595190753755202),(448,8302039254647753506976),(449,8080633277118218895492),(450,16980345006),(451,139104999874734),(452,1139531663681945745),(453,8322211925),(454,1540298698364862486),(455,9408852906269715587232),(458,12101532537847171063878),(459,114860939934234693262360653),(460,1711436586065436741),(461,1639371844329447468),(465,76472675527316921807798417),(466,1080995317242536077),(467,623989487800145829798079627412),(469,14228693133),(474,869292044929081486),(475,58654761489548242540906641309271867445),(476,31132533264378840922398740),(479,38387564205347329960124464),(480,1148557009710989532),(481,4787223120209375824447420449890324),(483,123709689569425),(484,123709488275508),(485,8117436691073865973896),(490,9408771817283475685518),(491,9335137987017682960534),(493,869298641998848141),(498,12986944728737727643665),(507,12953575613),(510,1135030264285339733),(513,140203907539116),(514,1117025213169016958),(525,120411020501140),(528,1108007568621101203),(533,15384998935372755279892),(539,89464532510094128935411720),(543,124825760307802113252712527),(545,279805582112943788293202976836),(549,314473646016451016044577366048),(550,14020088513050473570349),(552,999917878962077846),(555,3121521),(568,93394131737687874129592340),(577,31435871780650793260458025),(579,1148554810285105371),(580,9408956502255955804353),(581,1085487366695616552),(592,168797668150216573936684183442075429158916),(593,314474553079777631738687881296),(594,1531277205459083332),(595,131956496638158),(596,1139532216055480524),(602,614085361879020636341609308292),(619,2150173131189928839054456693186604),(626,16711688232),(631,1080987620459290767),(635,139104798777564),(636,42207532655818064223487422742362464392),(648,41875083675052245073508167732960567432),(652,38388006967746292735328297),(656,1121518367436087446),(657,136903560536150),(665,118761551667348),(667,846789374361613980964590247961),(668,765084727047614655724807225385),(670,31435871731111196553953302),(679,16712015912),(680,136905372803112),(681,105563317248041),(686,1085495068713132084),(687,15385134050510213914643),(688,12618144956902162350105),(689,123622995615123215392964633),(696,4575283464424686731308),(700,1135030265628328029),(704,1017926228882333748),(705,16711860310),(714,945896811412547764048678862926),(720,846774597487468596),(721,131957436039342),(724,9150008446758565519382),(727,4686035998007800348697),(728,138555177050236),(729,34714588987925342034605839717266166789459553697796),(732,8052371654595078839085860039049237),(733,972861642219069573),(745,16980590797),(756,1121520016569286852),(760,1148541614803255489),(761,1753174),(768,1878069771338743868),(775,136904768676053),(783,1116977929470992516),(788,51177813416251232398275582572271878185),(791,77078208564471987105857688),(794,72846488364282292471103628),(795,12987079838376689000521),(800,1080944184649654312),(801,140203706269886),(802,108313439240333),(804,16710942744),(805,1751936540138848260),(806,1769950938648330244),(807,1787965337157812228),(808,4612100396326377136148),(810,1823994134176776196),(811,1842008532686258180),(813,1013431976714764481),(814,262472305758287684308327276569),(817,3547445),(818,3800358069446904061959),(819,1387177408666705956),(821,3481873),(822,3210003713942310035476),(825,12618144964598743687187),(826,1085495066699866164),(827,1318928),(828,314474553079782138637051363405),(831,3449113),(833,3514649),(834,3547417),(837,136905304703016),(838,3350811),(840,140200685994045),(844,3252517),(849,2892073),(850,3481897),(852,3547433),(853,14610330271413866733609),(855,1783483730447679532),(856,9335115471768526487716),(857,1819512527466643500),(858,1842030525603495980),(859,14942340130748496445506),(861,139103053660244),(871,9798992004),(874,3547447),(875,4685981958111276752969),(876,864770298191618057),(878,869298093987987519),(879,9335174018565024686228),(882,119688268305299409180672066),(883,15938549880221713530900),(884,69294386217543248529812264674453372978),(888,314470925933311835585707646984),(889,3481929),(893,15237582622516415488022),(894,14610298737421724516418),(896,1945622115810689074),(898,12987070831176427577376),(902,124825649627337670324199487),(904,1085473625820594321),(913,240188780329932554224498057238),(914,13208364209916567142441),(915,15938450802129557405769),(917,12618036865013211799574),(918,1396172512890789910),(931,3481959),(935,7859236316688711581841),(938,277332120254960645426268094510),(942,33854018585804027250196524),(946,3481969),(952,4169450589554852831249),(954,540419576098433886984191124404908700254212),(956,136354073264332),(957,2576128492271751832375075084115988),(960,4686035996358532907030),(965,15237474527328594370601),(966,12618689956779578343446),(974,33853944744784538091667500),(975,14647043593583743614985),(977,1860038328989302806),(978,10330613552982870097937),(986,8117414157132810461236),(989,8117526762516657520753),(990,16980287540),(993,1139547611097366721),(994,111225344855152483705151561),(1007,8264825944947502260245),(1010,10330613552982870114321),(1011,31435650370187261385113608),(1013,99136086640987943144554504),(1015,37783433282871452972195881),(1016,169877902245910),(1017,11437445244293854076953),(1018,1148550409084174481),(1019,99135754568058423864770628),(1021,8191327264456804925590),(1024,136903425425448),(1025,27808430103891370167140360),(1027,1085495067840979108),(1028,9408979020253421379772),(1029,1085491219013312552),(1030,1121528812662268068),(1031,7637744768020833730696),(1034,8855504620655411175476),(1035,257520848017045989605989679112),(1036,99135754568062822179741766),(1037,309517048606306346713332621330),(1038,846766899831668787),(1039,1261030437329993735),(1041,841870561897551867150017929268),(1042,99141067442040627991724057),(1044,1148557009845141697),(1045,7261652348774667575209982240800791),(1047,31435871731112847163596822),(1050,490926998093725742),(1053,15033171992),(1056,10330559500991047294984),(1057,12544222866021097775177),(1059,38387564200849228427501593),(1062,1148557009710989502),(1077,1787965337627713540),(1078,314474553079777618542937489446),(1079,1720444883154198590),(1081,1085491219885859022),(1084,99136086636478846428848196),(1087,4103507276490550193379988303330092996650025004),(1089,136349240836228),(1090,140204243116222),(1093,8377266591295115421459993787416598),(1095,6493974569610130808872),(1099,99135754491495030840434713),(1108,262463237744544753136515039236),(1114,779210706197209128),(1116,14093884498192760496175),(1120,14631420108),(1123,139103322144852),(1135,14093884498193834369118),(1139,21104030014093391959346481739516624959),(1141,334873742567327671813788356026367459196953),(1148,12618036868861838114889),(1149,99136086609449551411879953),(1150,1139548160517644476),(1151,38387564205356127059689510),(1152,34155733486817281222803473),(1155,1720444885033271358),(1160,8892344075504450134169),(1161,28412966809682178847457288),(1164,1387155418501259289),(1165,9297717507337063047193),(1166,3383639),(1168,31435650370187261385031688),(1169,3383607),(1174,3416445),(1176,594279228977908992485100683399),(1178,51510160965148391581751650419803832326),(1179,262470492295739760873408970758),(1180,14093884498193834369086),(1181,986405427121127564),(1182,139105000104156),(1184,1544804497485185046),(1186,1121528813534683332),(1187,1085487366694830089),(1188,140204713017564),(1189,10330613570575056158737),(1191,3383679),(1193,14942245541958624911366),(1194,309521886228302930912586989648),(1195,1253416),(1197,1044959372995338446),(1198,139104798736604),(1199,137454054760658),(1201,119302649348120),(1202,9408758316379728429201),(1203,936843839980765224),(1204,31133234447846165530722324),(1205,16644317280),(1206,16711360552),(1209,29319919527919614859411478),(1212,31133049971391631775154196),(1213,7637731257221951586344),(1215,7464238729189780214117109602951214),(1217,2941271),(1218,3210012724991264759828),(1219,3416405),(1221,15637938216),(1222,327704),(1223,3449173),(1225,136347026006089),(1226,140204713017532),(1227,8117414167029421744180),(1228,337600986614774311036076198192107031249028),(1229,1139507474359001140),(1231,3023207),(1232,139104395952316),(1233,12987070839973862809632),(1234,262470492037476332793191841836),(1235,3800421132487279058966),(1236,1148541612990840974),(1237,6003850754158260474279089695547413),(1238,1711436584052023349),(1239,139102718173331),(1240,3416373),(1241,596753900130835802982527934599),(1242,16107700329),(1243,25692699261630871540932613),(1245,3514709),(1248,257515709381291294091886379025),(1249,3383655),(1251,1396172514904227881),(1252,7707625171273826089460332090474540),(1256,8892312542607792283784),(1258,911196409776374506444714213417),(1260,463918595878305799),(1261,140202699489382),(1262,1121520017039032473),(1263,136899398631448),(1264,3449161),(1267,9408979025202901647575),(1269,3137847),(1270,4686022485557972975654),(1271,83572547723273),(1273,1711498158918287452),(1274,940937797626638517488289628182),(1277,4612122919274396909628),(1278,37783433305410893599178784),(1279,169328817643556),(1280,11990861078954968186946),(1282,2576175537922622588514282166984740),(1288,314474552489432276285918773270),(1289,3514711),(1290,95043827675928402801898306081223493289915441576509481),(1291,3210102802481169088534),(1292,136905708208168),(1293,549710061984541633888419692678),(1294,32039744336098754963087385),(1298,869291495843684413),(1299,1540282755446382662),(1300,12987016787981905764384),(1302,12987079838376621940768),(1304,3468379744108309430294),(1305,3468379737511440990233),(1307,3514697),(1311,3579060206902842753046),(1314,999903583431557270),(1316,16710697012),(1320,99136086609449551411879944),(1321,99136086609449551411879961),(1327,38387896273771601955635238),(1330,1121514519011033236),(1333,17114554581),(1335,257515709381291294091886379016),(1336,8707709976289488437393),(1338,990895282383364229),(1341,695760387853865008838862061590),(1351,136903559659572),(1352,1261030437799796743),(1353,9150274191577006022788),(1355,10920936402532599889945),(1358,1044959372659425413),(1359,1860034479557951510),(1360,990898033511268492),(1363,29319919505397767626555414),(1364,8892267487368991350926),(1367,999903581619470359),(1370,122609976647877),(1371,16711360564),(1372,279805582297442755326731616278),(1373,16106987561),(1375,139654687866904),(1377,986405429000274068),(1378,138555176222744),(1379,1950092726867640342),(1380,12102005439999112716358),(1382,279805582297442758076450619465),(1383,1121531562716471449),(1392,89464679944432381115809817),(1393,3210102804130436554759),(1395,124825649627337670324174870),(1403,38386973855493776128262164),(1404,12618036865012607426579),(1406,1148555359034204353),(1408,314474552969101674194794111049),(1409,10367642179909597126688),(1411,21104030014092485154287791127778426921),(1414,262470492369558262365773406226),(1418,309519165997544756919495245870),(1420,2576175538225075449395465035399212),(1423,1080981565830127687),(1424,2576175538829722858170914072797232),(1429,2150190459932442673652468245798932),(1430,15348186522466875359270),(1431,1148555360443285615),(1432,841831266642862133021270769670),(1434,8781650092566125265041),(1436,2292174754797539066595951394349060),(1437,1080943082251624489),(1439,1080943080238358569),(1441,103669226315049890379669511),(1445,1720444885033402430),(1449,138004548583588),(1450,38387564205347329960124424),(1454,10330568534579856220180),(1455,9408979024651333779644),(1456,136354408882380),(1459,1396163716596441095),(1460,1148524020469465248),(1461,8191322747111268819079),(1464,10330505466592283009046),(1465,8892344072205713907872),(1467,3910984495093021786156),(1471,9408965508355497582782),(1472,136353871487108),(1476,140200686092464),(1480,12654934865555545899046),(1482,15975348769684663377956),(1483,31133234447846165530746900),(1484,10330559509787811454981),(1487,170428396429350),(1489,210015244501051),(1493,16711024712),(1495,4612122915425703338009),(1496,136354543165644),(1499,68623971425745345577507974570825662468),(1500,14093884496543492988990),(1502,34714098371530974360876913147404806476809793323014),(1503,12581147889260707692582),(1505,999919526551429270),(1508,257520848090887012944982867976),(1519,7674638256168252850309),(1524,122408425186410819356295234),(1525,119688342092277903713206338),(1528,314468809833471633322033012780),(1529,122609976574144),(1532,34155733495824480477560849),(1533,29319919473846178935898120),(1536,1720444885033402462),(1538,1148557009375371469),(1543,140204444549336),(1544,1121531562716569813),(1545,436896998315434009),(1546,421967749342159459622477478531062644752388),(1547,1117012568382750917),(1548,732933045890356351110408904742),(1550,16040648838),(1551,12987016787982040137801),(1553,314474553079800153585719410768),(1554,3837386685926659637273),(1555,1139547610023633044),(1559,1540298698834763798),(1563,886403455692537632954362961961),(1570,140204444491989),(1573,140204712829121),(1579,15200585535083281694728),(1581,4612122917624860639254),(1584,1540278906820018201),(1585,169328817643540),(1587,9150670551779957735584),(1588,1117016417411662028),(1589,139104999874753),(1590,139104865665236),(1592,140203907596463),(1593,1148539962515521686),(1594,9408920463559774961814),(1596,8301967182757513920662),(1606,140203706294462),(1609,140204712665261),(1612,1148557009711145135),(1614,257515709381291294091886362632),(1616,15385147574503101579341),(1619,15348159470078624301064),(1623,140201759989950),(1624,732948758678933967724783665156),(1626,479138343962291102634094280808997119688736),(1628,16108085391),(1631,1013430876934627488),(1632,1013428677710028948),(1633,65803722637912206327439342975991750722),(1635,89464347776934416285474824),(1636,279805884528888644087987830792),(1638,2292184663154700393794776561139737),(1642,572024229797994543),(1645,14647097636781151133702),(1648,1459217412196442116),(1649,138555176222816),(1650,1531277205459083284),(1652,1130524467044843668),(1653,139104395894972),(1657,2576128491667288936085707345477676),(1658,8191286718314249896081),(1659,140204712886445),(1661,519972560685200637016364630313066043916332),(1662,999903583431557262),(1665,136349710721158),(1666,8276094660117651752209828521984032),(1670,1148557009912447198),(1672,136905774579814),(1676,124833028351989302738337814),(1677,14056914437307206254614),(1679,262472305979671137239970709570),(1680,119687567288493311217205314),(1682,1396163717401845785),(1684,2535563670948496279326199803977774),(1687,1396172513494868009),(1689,1860038328989302809),(1690,1148557009845215445),(1692,111225344864161882050240585),(1701,140202832945215),(1703,89464347903039054343864345),(1704,1148557009710866625),(1707,1387199398966370324),(1708,12987079838376689066064),(1709,106390158108042179981795401),(1717,1787976885251268612),(1719,1080977173958058118),(1721,9076798001593164652694),(1723,123709890871488),(1728,13577884560991651110985),(1730,140204712886465),(1733,1711436585126035507),(1736,136905372737751),(1742,119861063303365),(1743,139104395894977),(1750,1950115267661439017),(1752,140202699489472),(1754,9187491980683265704089),(1756,99135754514013029111234565),(1758,15089819494548301324294),(1764,1540284404982276118),(1765,38387896287282400837746729),(1767,279796514062316369574277357590),(1768,812120101421570639296444309529),(1771,74962293160178114966855832),(1775,140204444623064),(1776,10330613578272711319569),(1777,1116971878934913049),(1778,1062184593451192374615928389652),(1780,1139547610023633084),(1782,136349105725449),(1785,1148555360644874433),(1786,16980090932),(1787,74961592098329422049050774),(1788,1927609368179474524),(1789,7231902889799566033029),(1791,140203907473601),(1792,3837386685926659661849),(1796,1072144329443128163047143702532),(1797,8302025742199201210521),(1804,2535563671855448907461402672087084),(1805,136904230830120),(1808,51510140682745134901314672666249207830),(1810,12987016787981905371153),(1812,16711688244),(1813,1059714759403766823952855539732),(1815,1261089810957910024),(1816,1873567272162541630),(1819,12618036865012607639574),(1820,463918595274252313),(1824,123314344747334449559576642),(1827,8191286718313780134033),(1828,1010191112170163810792387452994),(1830,15089733919008555704326),(1834,124825649627337670324174911),(1837,1657456611449176161),(1838,136905372664023),(1843,135802438254779),(1853,419248647526212502388084480795719975976966),(1854,468430991934038023),(1856,131955690741894),(1858,465523892125557326400481637227177852452868),(1859,999917878962077875),(1862,4685981958111478079561),(1865,12618144960200965808201),(1874,1032474032692810695355735900166),(1883,118210386124932),(1886,12953559092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596745 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299475b8ab50a41 0x2fca023c45d022a 0x11c0598ab505c2 0x169c0138861006a) (w 0x218c27288570aa2 0x13943e0885509ca 0x2c00680491b22 0x6cc16c83c2804f)) (q (w 0x100c064826b0aee 0x183c27287c110a2 0x2c02480270aa2 0x2d404a4027801a) (w 0x2c2a5800c806b 0xb6438887ae808f 0x2364053865102de 0x2294064819d0f86))) (q (q (w 0x2d42d3825111b6 0x22bc0ce83d6809b 0x1c4c59840538c1e 0x2d400f80af0b22) (w 0x19416780f30a8e 0x1d0a00fc1c704fe 0x239429d82eb02e6 0x23da02bc5590ab6)) (q (w 0x14c02b801f0f86 0x19416780ed0a8e 0x71c13f85a704a2 0x22c2029c60f009a) (w 0x2cb201ac8a7006a 0x7ac2ac855b03ce 0x2d400f85fb06f6 0x1af202bc1c70a8e)))) (q (q (q (w 0x89c12c81ad05ae 0x2a5c0f089bb086e 0x1b1c2388d2f0f4a 0x2464366867d0d42) (w 0x3cc2a380b50856 0x71c13f8065059e 0xfbc01887a480df 0x1bc16c87110f6e)) (q (w 0xd402b88e9033a 0x169c128854700a6 0x79201ac60f009a 0x22bc0a7816f0222) (w 0x2fc45388b10f86 0x13401a80c9018a 0x183c2d3825100ca 0x95c3cc4035816a))) (q (q (w 0x1acc35a87110ea6 0x1f442d382d905b6 0x1aa412b80cc809b 0x32c3c487530076) (w 0x187435986b50186 0x1cb402683050ca2 0xba40ce836f1a5e 0x1f642fd87ef19aa)) (q (w 0x1f242a381c70f86 0xd43e887cf0fb6 0x183c2d382510872 0x12402380b504fe) (w 0xd6005800d004e 0x231445187df003d 0x9446c888c3119e 0x1f3200fc60f0b4e))))) (q (q (q (q (w 0xd42a5801f1b22 0x9c006800b0092 0x7c2a98026803f 0x182c4ad85c4803f) (w 0x24c13785770bba 0x7c2a584031bfe 0x9c2a9800b001a 0x9e2328e5c803f)) (q (w 0xd624185c713d9 0x2c0068027003d 0x23b474688d68017 0x2c44d88bd11ea) (w 0x1bb41ca8d1e801b 0x1b5c573847909a6 0x235c4c9858706a6 0x3dc44d88e11102))) (q (q (w 0x23d4211800b117a 0xa7c67d401f91da 0x1e1c3ca86c7041a 0x126c18383051bca) (w 0x7c4568a1d0192 0x17ec47688e11102 0x23d4465819911e6 0x2c45e80f704fe)) (q (w 0x7e42f800d0fae 0x66446b8e8d1195 0x2852013c00b117a 0x17ec26684910932) (w 0x34944f58b4a8077 0x217c013889a808f 0x9e47a88ed11e6 0x3dc18381c11b9d)))) (q (q (q (w 0x163c0234049849e 0xb6c2698cf317e2 0x3dc573404785ba 0x161c2fd861d0efa) (w 0x22f444d83531326 0xfa4611404d8016 0x17ec66a8047162a 0x13416d84d309a2)) (q (w 0x220444d86d71326 0x1f5c00588bd11c2 0x23d4013801f11ae 0x20a4479401f91da) (w 0x9e005885f003e 0x39343cf835514dd 0x3484336837d017e 0x3dc1f684ff147e))) (q (q (w 0x1a0c15a8040809b 0x248c48e8d330eca 0x261435f86c50d8e 0x3932020c0f718c6) (w 0x1ca422280411686 0x347c24e834d07c2 0x22f407b88e11102 0x9fc71040418016)) (q (w 0x74742405381ee 0x1b4c4d886831426 0x126402980578d9a 0x1be16e80f704fe) (w 0x1aa408d82931a9d 0x14a049c0650d0a 0x25616e873b0daa 0x131c24c8d290099)))))) (q (q (q (q (q (w 0x284c1c6404d8996 0x25e07b81571c56 0xddc2b486010ddd 0x25c726811706fa) (w 0xd4c4708881009e 0x150c00588bd1cfa 0x27d2027c89b07da 0x1b34369892d1426)) (q (w 0xb6c16e8053162a 0x131c265804d009e 0x72c07b88e11102 0x2c45e8353184a) (w 0x223a026c89b0a86 0x43419188250282 0x5a412d86ed016e 0x32e42d18ae71352))) (q (q (w 0x17c46468caf0b0a 0x150c1a9896b0626 0x1f5c71c80f711da 0x2c45e88d71136) (w 0x12cc42f801f1196 0x235c02688cb098a 0x23b400f862d004e 0x45c715404d8fae)) (q (w 0xd4c1f68ab906ee 0x102027c0f70a86 0x188430d839508f6 0xb6463180bf1cf6) (w 0x9cc0c7804f0646 0x1bcc69288250606 0x284c36a8663125a 0x1e3438f87170e36)))) (q (q (q (w 0x18b44708881009a 0xd4c013885f003e 0x39f471c80f704fe 0x150c3eb800b117a) (w 0x108c44d88ed11ae 0x185c3e28e18803f 0x25a43b482db05ba 0x22b40648de503e6)) (q (w 0x3dc61281cb003e 0x9c3eb88e11102 0x150c00588bd06a6 0x7e44d88ed11ae) (w 0x13f41be8e4d03f5 0x124407b84cb09fe 0x7a013ce7d0932 0x3052020c85f1b3e))) (q (q (w 0x83400e85350abe 0x17ec13f82ab1746 0x22e400ecc01125a 0x1b5434286630f2a) (w 0x1e3438f87171426 0x1f5c4708881099a 0x22f446b804111e6 0x289463140418016)) (q (w 0x19f433d89b1153e 0xfd4634404d8236 0x202c634405386fe 0x22f444d8e39003e) (w 0xcc204bc7d70016 0x1de41c1893b005e 0x2f404b83fb1762 0x9d41a98ded009a))))) (q (q (q (q (w 0x22f444d87d71c72 0x7c25980530016 0xbc2008096805f 0x25ac00f88d70966) (w 0x23d442f80411196 0x244c10c8de2805f 0x323426280bd1196 0x3642cd8c71009a)) (q (w 0x29ac5c487790522 0x1f5c71c827502f2 0x226c00588bd06a6 0xbc189801f1bfe) (w 0x2892017c85f11ae 0x1974692891904ea 0x2ebc36986c712d6 0x7c47088811bca))) (q (q (w 0xe2c3eb80c910be 0xbc456800b117a 0x446fb401f9136 0x22f407b801e805f) (w 0xa5a00fc7d70016 0x19ec4d8891d1c6e 0x3412020c11b0cfa 0x247439d8e4d1b92)) (q (w 0x19ec3428b0306b6 0x7a026c11d1226 0x269c46b409792ae 0x2c45e889b04fe) (w 0x11f4099409d812e 0x1a2432a84170162 0x14f204fc1ef0d66 0x10a053c27f038e)))) (q (q (q (w 0x30bc30e40438b3e 0x1cc4397892d123a 0x115c1af40af983e 0x76c50240b1889a) (w 0x16341a68b55077e 0x27ec24c80b117e2 0x13342fd8781015e 0x29a059c54907da)) (q (w 0x2c45e88d706a6 0x23d205bc8ed0a92 0x18a2061c4971422 0x1afc397861b072e) (w 0x12643f740cb8efa 0x11141de87550eba 0x32c48e86fb1b92 0x17ec3c08307060a))) (q (q (w 0x33843b840cd84fe 0x192c35886e10ace 0xb600c802d068e 0x20e2be857f0105) (w 0x1bbc1ce82d10ae1 0x19143f587710406 0x20c47e8ce9066e 0x22043d98063005a)) (q (w 0x15241c580fb01f2 0x55444d8097058e 0x5fc06f8151025a 0xbdc00f88bd013a) (w 0x2c63684bf10be 0x24d40f1402d91e6 0x1cc436a86a905a2 0x18c12a8d5b0e76))))))) (q (q (q (q (q (q (w 0x238444087b3005a 0x226c2a480fb01f2 0x37c0a8812d012e 0x7c45e809d02fe) (w 0x31b425f885f05ee 0x13e2016c8f30016 0xb40228389061e 0x3b427d84bf01be)) (q (w 0x7c42f809d02fe 0x23b400588f318da 0xcdc5e4408391ea 0x3562188433091a) (w 0xb4034806d0615 0x4a409180d5083a 0x23d4266808300a2 0x22f44798c6d003e))) (q (q (w 0x23b42a483ed0016 0x31d2016c0971136 0xb4034cc931a6a 0x217c04e817f01da) (w 0x2c4798c6d003e 0x1c4427c8294805b 0x71c01a408384f2 0xd613f83530a8e)) (q (w 0x2c4798d9f18d9 0x1e3a016c85f005a 0x1a3448380ad05a2 0x2b61be8bf1134a) (w 0x2d5405685691641 0x27ec2a4806304aa 0x2d5206ac3ed099a 0x1a3c056864d00ba)))) (q (q (q (w 0x14246ac81710932 0x15241f680fb01f2 0x126430e40ad899a 0x2b439883b7125a) (w 0xb1c4fd80b101aa 0x2b61f684cd0bf6 0x2ef40e085ff0335 0x198c49681e103c6)) (q (w 0x1bdc37786d50d52 0x9fc265843d11f6 0x18c2a480fb01f2 0x1bb447d40d584aa) (w 0x35446b83530f16 0x23b444d88e11102 0xf2a06ac00b117a 0x1d3c299807b0252))) (q (q (w 0xb3406f896502c6 0x5fc07680d50f66 0xaba06ac01f0626 0xc944fd872f161a) (w 0x14409783391a42 0x194405e8cdb0256 0x22b4237840f092e 0x152405688f501aa)) (q (w 0x238444088ed07da 0x3e404b80ed021e 0x217c04e817f01f6 0x22f444d802d003e) (w 0x315a056c4fb0016 0x18c1a985470f16 0x36646b80d587de 0xd466a83050195))))) (q (q (q (q (w 0x17ec266827f0f16 0x169c47a88d70197 0x3ae00588bd1136 0x35429980910f65) (w 0xa4463884c511ae 0x29ac131877916d2 0x123424b88ad01be 0x37fc45e889b02fe)) (q (w 0xdf41cd87f68123 0x192c32b86210e9a 0x1d240d6892d146e 0x1c9408989ff0e86) (w 0x235c2c285470a72 0x131c265843d0c86 0x3e44708881098a 0x22f418985a701f6))) (q (q (w 0x195c72040fd8016 0x187400d85030bfa 0x1df434f872f18c6 0x151c0e3878b0a72) (w 0x24407e88d706a6 0x3e4470888101d6 0x22f444d801f01f6 0x27404b80ad0016)) (q (w 0x77a00dc02d10be 0x1bdc35486630042 0x3ec1a981c706ee 0xb630b803a8043) (w 0x1c44181803511ad 0xee47a800b117a 0xec048c0d90f65 0x226c266801b05b2)))) (q (q (q (w 0x2c45e88f512ae 0x36006801f10be 0x33a01dc5a91135 0x232056c8b913d6) (w 0x3b405b40cf8456 0x31b400f817f00d2 0x23cc00f89570016 0x37fc44d800d10be)) (q (w 0x2c4798c6d16be 0x3400d82d910be 0x34c53a84b480d3 0x59c2dd861e81b3) (w 0x2dc44d40eb82d6 0x206c0f140b7812e 0x23ec37b86a903c2 0x3ee2a4806304aa))) (q (q (w 0x3ac16681cf08dd 0x10f407d87b301b2 0x131405b80ed01f2 0x22f444d82d911c2) (w 0x1a40c584fb0016 0x7c04b88ed0036 0x2de42f800d0626 0x2c04b803b1179)) (q (w 0x1d7c43f403b816e 0xb6c44088d70f16 0x22f400d806905ba 0x25c2a483ed0016) (w 0x36605b88ed1136 0x78c0f081c10335 0x3ae2a4806304aa 0x78207dc16306c9)))))) (q (q (q (q (q (w 0x35ac454836b0d56 0x103c4db8a27084e 0xb344b280fb115a 0x261c48e80eb0f66) (w 0x1cc439786d50d52 0x3e406c8c1f0e76 0xc4c05b803b01da 0x3416c88e11102)) (q (w 0x1a40c582dd05b6 0x152400588bd0036 0x9fc476889b012e 0xcfa01dc01f10be) (w 0x131418982b91cce 0x1a43fa809080d3 0x226c006803b0576 0x217c00f800b117a))) (q (q (w 0x2a4a006c01b05b2 0x12fc1c4401b80da 0x147465f8c168077 0x4e405c4091851a) (w 0x2e62a48c36816f 0x11a42598091042d 0x6847184091832e 0xfc45aa80b117e2)) (q (w 0x103c2fd854900c6 0x2ae05584930dae 0x1ecc49880850769 0x2ec426e83930156) (w 0x65c4708881098a 0x23b40cc88f3003e 0x232c13f840f15c6 0x25c00588bd001a)))) (q (q (q (w 0x4fc047816481b3 0x49406c8517094e 0x7c0cb81231a06 0x329a06cc00d1196) (w 0x2d5437881a90342 0x1fc0318255006e 0x2241a28d6f0f66 0x5ac09b820118f2)) (q (w 0x15240678bc302ce 0x2b8c2fd801f032e 0x2c45e827f081e 0x232c0cc88f311c2) (w 0xde04b88ed001a 0xe4c05580710f65 0x13145d8850f0a1a 0x66447988e11102))) (q (q (w 0x232c13f840f15c6 0x25c00588bd001a 0x1ecc033870e80e3 0xd142468e47084e) (w 0x1f46fd8aa1066e 0x4d417988830372 0x103c5e18167006e 0x1c404b800b117a)) (q (w 0x232c00f81970256 0x241a01bc8ed001a 0x1e3c1438377087a 0x1bc40d086cd0dde) (w 0x18c12a83f116aa 0x26dc57185fb0a92 0x1eca033c27f081e 0xc7410180670a22))))) (q (q (q (q (w 0xdc181831b0456 0x7c0cb88e10256 0x34465819911e6 0x2c45e88ed012e) (w 0x3aa01bc8ad01b2 0x1d8418285b50ce6 0x19c36686a10e2e 0xfc437880b10342)) (q (w 0x103c57185fb04aa 0x19e2a48b5504fe 0x2ec416984ef01a5 0x1ecc00d813504e2) (w 0x7c470805100ce 0x23b404b800d1196 0x20200dc00b117a 0x18c033407f894e))) (q (q (w 0x1fc04781f500cf 0x1c400380cf05e6 0x36400d812b006e 0x226c4708091115a) (w 0x664479801f032e 0x23b404b800d1196 0x23d40e9800b117a 0x4942444007812e)) (q (w 0xa441ec807e8037 0x26a46398c75191a 0x74c00d84e90626 0x232c04b818d000e) (w 0x69a003c01f001a 0x7c23483431762 0xa4200dc00d1196 0x5345d883f7066a)))) (q (q (q (w 0x1b403b80a104e2 0x22b403387b301ba 0x22f447080ff0036 0x7c0cb800b012e) (w 0x34465819911e6 0x23d409084888037 0x1c44d88ed0036 0x74c00f800d1196)) (q (w 0x106c3bc4007812e 0x6342348b731c16 0x25c0e980df0966 0x7c00688cb000e) (w 0x2ec405b87788037 0x1abc16c8774806f 0x44c18183050646 0x1c7c36a86630552))) (q (q (w 0x9fc51884410382 0x1e5a033c38b081e 0x161431d88d71b5a 0xfec04b85750b82) (w 0xc14036c00d1196 0x217c00884c50bf6 0x232c00588bd0716 0x1c3434f4071801a)) (q (w 0x16142a081e111ae 0x1b42e085c5054a 0x25c00588bd0aea 0x93400688cb07f6) (w 0x35ac03185fb00e2 0x217c00884c500ce 0x2b8c00f838b031a 0x103c4db888111c2)))))))) (q (q (q (q (q (q (q (w 0x232c04b800b117a 0x98c01b827f001a 0x232c00f885f00a6 0xc745224011801a) (w 0x3a4c49b40638666 0x103c5df8b91084e 0x31e400a406786a6 0x269c07c80670606)) (q (w 0x18c46b8547038e 0x1234081850d0766 0x6342078ae311c2 0x344658097003e) (w 0x5600588bd04fe 0x4401b814b0f65 0x4a4092801500a6 0x7c42f800d1196))) (q (q (w 0x40c5d889108023 0x560c68c67096e 0x23d400a81210021 0x232c44d8007003e) (w 0x4600d88ad001a 0x13a41898dff005d 0x634003809d01da 0x4400f800d1196)) (q (w 0x1922003c09703a6 0x3a343d3400d81ee 0x1ec43d787b70f5a 0x3a3442740118f56) (w 0x218c00ac85d10ae 0x7e12087d08037 0xbe3e482bf10a1 0x1a0c3968b5d1125)))) (q (q (q (w 0x318c35f86c71246 0xafc0ac403781ee 0xbd2036c4fb19c6 0x3b44d484e90626) (w 0x253c72a893880e3 0x352c392407f8b0e 0x20649189c31a5e 0x23e42e82bf0fa9)) (q (w 0x71c63180f70fe1 0x1f144d2409184fe 0xb6c16e81cb0ed2 0x379424d84930c2e) (w 0x3dc5cb81f3142e 0x150c1a9840f04fe 0x139400d8854812f 0xa8c597409d8b06))) (q (q (w 0x17ac445875f0b5a 0x3dc302835307da 0x252467b8567131a 0x213c43089b5097e) (w 0x7dc04e84e510aa 0x200400580070b06 0x2c00385830716 0xc0c1d18010813b)) (q (w 0x5e400680a917f2 0x312c2fc88db099a 0x192417b84bf18d6 0x2c2c188c311b2) (w 0x227a008c007013a 0x312c71c8891108e 0x28448d889c8143 0x1c04e800b0b06))))) (q (q (q (q (w 0x312c55f40a18022 0x20ec3e38ac51d1a 0x160c15f80110142 0x1b7a008c00b000e) (w 0x38e43e080df08d6 0x213c42b8861097e 0x2c00385830022 0x211c1094011813a)) (q (w 0x36146a886ba8143 0xbc05080030bd6 0x4445788a310a2 0x1c2c1838b013a) (w 0x38e427240038016 0x235444c885d011e 0x1c2c180030023 0x97400b40038016))) (q (q (w 0x21a04ec54f070a 0x97416a8643074a 0xc0417282a30f76 0x10d2050c17714d6) (w 0x223c4608e81073e 0x1e44b38269101e 0x68c2ef860d0142 0x922050c17714d6)) (q (w 0x97416a8087074a 0x5dc1518cfd0402 0x2160bb88b5010a 0x21e4488e391185) (w 0x101c29286410139 0x32fc28e85d30bd2 0x7442ea85d912ba 0x37a41b98a19028e)))) (q (q (q (w 0x3a0423389af0972 0x37c2a9409d984e 0x16c4613809d00da 0xe2c00185b1118e) (w 0xe003800b0b06 0x2c00384e510a5 0x2c291800680db 0x2ae0fb8006813b)) (q (w 0x2de31684e50035 0x16b416f83991401 0xd4c2c385fb10f2 0x1b5c26984d10a86) (w 0x34e3af86ed0efa 0x34c1f4804706a1 0xd4c2fd807f0efa 0x1b5c26984d10a86))) (q (q (w 0x1c05b8e1a808f 0x5bc4e040b780da 0x4d410d830081a7 0x1ac3208e810f76) (w 0x18440d180a10c1a 0x28600385eb0006 0x25ec1518a1b07a9 0x2a7a042c08b010a)) (q (w 0x4d437681690606 0x214028864106ee 0x58c05040858116 0x6fc3d08677010a) (w 0xd4c1f6853d01a6 0x6c4da884f14d6 0x2c13f80f709ca 0x131400381f7021e)))))) (q (q (q (q (q (w 0x1394003401b80da 0x1d946c0804e810b 0x111438d8a130de6 0x213c2a1835301ee) (w 0x2dc0fb801b010a 0x386c003800300da 0x3934724401b800e 0x87c3328a3f154e)) (q (w 0x1a027c27f01ee 0x214a00dc01b0d16 0x268a036c00b013a 0x19ec34286e90e76) (w 0x47413f843b0cfa 0x37cc2fc800d14de 0x131426384cd11b6 0x1f9c42b83ed10ea))) (q (q (w 0x3dc391409d80ca 0xa4204ec3ed013a 0x2e2409a810d0086 0x32e417f816902d6) (w 0xc4c6f986430c1a 0x5e426284cd11b6 0x34059404390ae 0xca2050c8d110ea)) (q (w 0x356c39d872f0cc6 0x2c405082db005a 0x234443a85fb16aa 0x193a016c06507da) (w 0x2fc02b86fd16ce 0x2bc01b8499018a 0xfb4468887513f6 0x1ba02bc27f1126)))) (q (q (q (w 0x15c04a8c1f0922 0x10c016800d1242 0x2c04e816f0f5e 0x234443a8abb021e) (w 0x1c001889300ca 0x51407a864e805b 0x2c5430c8d8b071a 0x3c427f89ad0d5e)) (q (w 0x8da021c0b5098e 0x10c0ca8c1f0932 0x1cd457c8d8106be 0x24b448e843f0ed2) (w 0x28dc37986850cc6 0x62437b86ef0dda 0xd4c1f6806514a6 0xbfc34840439576))) (q (q (w 0x1d9401389d50c3a 0x1cb468d86d1089a 0x190c2c280f7038e 0x37cc18985f90c1a) (w 0x131443288951576 0x213c02184cd113e 0x10542d940278086 0x2fc3be872f0b92)) (q (w 0x2443d18a31018a 0x225413f80f7038e 0x9c0218abb1c02 0x1d1c1cb805880af) (w 0x1cbc2e485cd082a 0x34cc51886d10efa 0x9fc07b81c70e5a 0x10c432889506b2))))) (q (q (q (q (w 0x15c16e82db004e 0x10e55d8e00804f 0xc003802d004e 0x22ca013c01b00da) (w 0x6c0058027010e 0x2c7c02188d4804f 0x9c00588bb11aa 0x9e4c6801b8036)) (q (w 0x2aba009c0130f8d 0x190c13f89a71972 0x1f3c26281790626 0xf6c1e5402d8f82) (w 0x29445c4816300a2 0x1bb43cc8045059a 0x269c3c580d501da 0xc4c0bc835304fe))) (q (q (w 0xb43e08e8d0fb6 0xb63e78e8d0fb6 0x108c003846b12c6 0x2c00d883b0be6) (w 0xb43e34043804e 0x2c00d883b0be6 0x36b437b402d804e 0x29440c482dd0612)) (q (w 0x3b409580510042 0x7c0ba827f134e 0x54324835307da 0xb415f80df109e) (w 0x20ec00185f30846 0x2aec021800b0036 0x1c0478007004e 0xf744e040158036)))) (q (q (q (w 0x644289816d0f42 0xd4c02388630a2e 0x216442789b501ee 0x2c32d885310ae) (w 0x119c27d84230006 0x2d400a84b3000e 0x262c60788628037 0x7dc23386d709ca)) (q (w 0xd74003801500da 0x263400d84c5000e 0x2c04c88528043 0x24c01b4027800e) (w 0x103459d80bd0e02 0x4041e38cc1065a 0xc1426e83810d6a 0x17ec02480a90162))) (q (q (w 0x6c262827f1576 0x9c468889301ee 0xf7465f80210006 0x12cc42b81930a3a) (w 0xb600a800708ce 0x540168c4511b5 0x2cfc0f0402d800e 0x237c44f819113de)) (q (w 0x1b4436a86a50f2e 0xb40e387f31c72 0xc00d84c5004e 0x2aec00a84b308ce) (w 0x6e08780070042 0x135c58a875f1a71 0x134c4e18253060a 0x2e4583886d09a2))))))) (q (q (q (q (q (q (w 0x17ec2c3851919aa 0x2afa016c353038e 0x2d427d802d188a 0x2aec0098649003e) (w 0x2c010801b0be6 0x5600a80070006 0x5445d8011000d 0x304c42840118016)) (q (w 0x4400384e510aa 0x16e44b4401580da 0x6e207827f1ad6 0x229200ac0151319) (w 0x2232010c8c31826 0x8471c88911826 0x5600a801100da 0xce419d801b1a41))) (q (q (w 0x103c24b8443159a 0xbc00f864907da 0x2d441d85f30026 0xc003800b002a) (w 0x304c04740158022 0x22ac00588bb000e 0x5600a80111192 0x229200dc96d000d)) (q (w 0x2144042888d1c72 0x1c00588a1005e 0x25a01bc0110043 0x318405a8717051e) (w 0x7dc0648353081e 0xc01b806d000e 0x10e003835d131a 0x13ec468865d1125)))) (q (q (q (w 0x75471c8042808b 0xdc021806d008a 0x1c455f4037802a 0x2d427d802d014e) (w 0x1163248353003e 0xf741e386d906ed 0x2042748db50dda 0xb40c68abf090e)) (q (w 0x2d427d80450f82 0x4c3248353003e 0x2c55d80370be6 0x10c00a8003000e) (w 0x21f459584e48007 0x217406488d511ba 0x2c45d80111156 0xc04780070006))) (q (q (w 0x133c2254003800e 0x565b983808023 0x1e82016c0f70081 0x5a01bc00709ca) (w 0x1c7c0df86631aae 0x386c26685611466 0x144030803704ee 0x1c0018551005a)) (q (w 0x5e01380ab06a6 0x1334030816f0099 0x9c42a88590f42 0x3dc00380b509ca) (w 0x17e449e402d804e 0xc0c12485850c66 0x250404481bf0f2a 0xec25f8a331426))))) (q (q (q (q (w 0x215443084cd0ac2 0x3dc1a9800709ca 0xb40018277004e 0x5e0558017017a) (w 0xb640428ceb10c1 0xe1a00bc003002e 0x1c2f580031932 0x21443088630c0a)) (q (w 0x5e0038801002e 0x247437d85370f45 0x5c5d5402d899a 0x5e00380030b4e) (w 0x231c60884b109ed 0xc2a880170b62 0x1e5400e4017800e 0x284c33d86bf0daa))) (q (q (w 0x1584016871f0e2e 0x13341a98cd501ee 0x21442a885710b2 0x2eac05a80270bf6) (w 0x5c00380030b4e 0x46c4a387a0803b 0x29ac71586831296 0xb607b886310b2)) (q (w 0x13144fe82bd0e75 0x13c24c83e70e0a 0xd4c51f8c5b06fa 0x122c3d0403781ee) (w 0xda01dc05100c2 0x1c2f586651c9a 0x2cd201bc02704fe 0x23041b3859907f2)))) (q (q (q (w 0x122c10c806b1b62 0x2c0b6816f0f42 0xda020ca6b0006 0xec020811d14f6) (w 0x9fc431885914d6 0x215c01680bd01ee 0x21442a8003004e 0x5c0038801016a)) (q (w 0x169c0038bab003a 0x5428b40178006 0x56233817b0966 0xc00b808510a2) (w 0x72c04f4017800e 0x1c5c19d82db05ba 0x1cac4bc81f3142e 0x3241c58353172e))) (q (q (w 0x103c13f89d901ee 0x216442b884b109e 0x5e00b8085004e 0x34341e085990951) (w 0x19ea00ecc050bd6 0x1dec5b880c5176e 0x169c00388d1001a 0x133405a80170006)) (q (w 0x9c00b8e39004e 0x84c6cf8856805b 0x9e451240379c72 0x343d785af019a) (w 0x133405a85a710ae 0xdc48d816f02da 0x9c0058003005a 0x5c71c8017000e)))))) (q (q (q (q (q (w 0x169c0038bab004e 0xe040d3402d8006 0x22940bc846716e6 0x234446188570cba) (w 0x9c01680378006 0x5c71c8017000e 0x169c0038bab004e 0x276c00e402d8006)) (q (w 0x201c460401d980a 0x37fc44281a90a96 0xca469286670606 0x19f433d89b11246) (w 0x215c46880170006 0xb40138d1111b6 0xffc051403b800e 0xa44460808900f6))) (q (q (w 0x2e246ff8313110a 0x2dc43d7816d04f2 0x7448d803b1bc2 0x34440068c13114a) (w 0xc003885711b6 0x36013802d002e 0x764608d9d1289 0x5c0138e390019)) (q (w 0x5c0038027006e 0x3600b80271c72 0x169c00682510aa5 0x43c00b80070006) (w 0x20a00bc98d001b 0x15cc0ce85c51592 0x9e0c182790a96 0x2b14065819d06e1)))) (q (q (q (w 0x3b43cc86ed004e 0x9fc4d380d50f16 0xc2d387c10a96 0x19241a9854709f6) (w 0x17cc0038abf099a 0x6f2013c00b001a 0x14a42938211068e 0x2b1456785730bae)) (q (w 0xc003854b001a 0xc1458c89c8805b 0x44c01a80ad072e 0x1cbc01685fb1602) (w 0x9c3c5877d0d7e 0x151c05a80030b4e 0x1c55f84cd0c92 0xbc005800d0be6))) (q (q (w 0x9e00b800d000e 0x13146f985dd0039 0x1c2f58313110a 0x203200ec0031bfe) (w 0x1fd416c89ff0352 0x3543c587990d7e 0xc4c44288c1003a 0x19242f580031bfe)) (q (w 0x1f0400585f3000e 0x11ac6ef401d801a 0xc006802f003a 0x7600b8007004e) (w 0x74003800d0025 0x20ec00a8002803b 0x8400e8007001a 0x1c31787da802b))))) (q (q (q (q (w 0x91c27d84230006 0x76005800d0be6 0x1a00dc0150036 0x342f98247157e) (w 0xa8c4b240218016 0x3542bb85750f42 0x6a419b8d210a5e 0x261c4ff84a51086)) (q (w 0xafc00f80211362 0x3b4001854b003a 0x1c32489a71ad6 0x6c13f840f136e) (w 0x2d400585f3002a 0x2064661401d801a 0xd4c20786ef0e2e 0x34845ca87268043))) (q (q (w 0x339442181270526 0x35ac0108987003a 0x7c3248547134e 0x26dc1c580b5000e) (w 0x2c00685f3081e 0x6e00a801b04fe 0x164447c898302b5 0x1aca00ec54709a6)) (q (w 0x19c18283070fde 0xe2c2fd801d0dca 0x19546b581c7003e 0x151c1a980a701f2) (w 0x2d44db80070c92 0x54207827f15c6 0x5c005800d0be6 0x17ac274833e8017)))) (q (q (q (w 0xc3e0800b157e 0x3400d883b000e 0x277465f88728017 0x139c488401588da) (w 0x17644af80151aee 0x11b40c685f70baa 0x6c41d800b057e 0x1c001854b001a)) (q (w 0xe00680070026 0x3232003c8c7115d 0x13cc67a400b8626 0x9541f9809a801b) (w 0x2302009c05f02de 0x217a00acac30e9e 0x5e00182b3156e 0x2dc200dc00305cd))) (q (q (w 0xc15b401d9356 0xc71488f28043 0x1544ca402790c2 0xc3de402d909a) (w 0xc4ef4027804e 0xa8201ac017005f 0x5201bc27d0352 0x1f5a00ac0031d7a)) (q (w 0xee001885f0566 0x32020c01b10bd 0x1d3c00a89b302ba 0xde43d983dd04f2) (w 0x8c51b86cf067a 0x26ac00286a70032 0x232c03280b50846 0x2ec2a381c70792))))))))) (q (q (q (q (q (q (q (w 0x3af40bc80e71586 0x1600180f301da 0xc145f884c91969 0x78438282a7040a) (w 0x1a9439d827d0386 0xa8449189c3129e 0x6a433d86810d0a 0x2d400883b9023e)) (q (w 0x17ec2a381c700ca 0x2aa411540118006 0x5404583f9001a 0x14008816f0f66) (w 0x3af407388e101da 0xc1e488cb02f2 0xaac01b8a96800b 0x19ec34089230d4a))) (q (q (w 0x33a006c003038e 0x2aa45ef80119702 0x545b0808b07f2 0x252c3d982790e9e) (w 0x39c0bc8005001a 0xc75e83c91196 0x9c42f88d7080a 0x1601d889b0082)) (q (w 0x92c0bc86dd14bd 0x1942fd805b0b0e 0xc0e38ebd0a92 0x2a742f282a0801b) (w 0x3447a804b0376 0x226c02080270592 0xec1e488cb01ce 0x217c75e800511da)))) (q (q (q (w 0x1645e88d70006 0x1400ace3911ad 0x1644d80410076 0x3a405d823b039d) (w 0x117407280030832 0xadc0024023800a 0x8c54740278006 0x12011c003000a)) (q (w 0x7201bc0031c52 0x7639d86850d52 0x3462021c353105d 0x941ba40459246) (w 0x1bb434f805d03be 0x1601a8004804b 0x213a01ace2910ad 0x8c0028e39006e))) (q (q (w 0xc7144005804e 0x1401b88568047 0x15742f282f8800b 0xe9c2c040278006) (w 0x99c1a0822d0986 0x260018009000a 0x21ac2508beb07c9 0xde54887e50f4a)) (q (w 0xda01fc003007d 0x1254247816f1732 0x28b42b1837c806f 0x24b44f98822808f) (w 0x23ca024c003130e 0x22b424684971342 0x76430e404b800a 0x19f4496804d8c32))))) (q (q (q (q (w 0x20d41148df8809f 0x16bc0618af7060e 0x17ec31688e101ee 0x1d4402740518006) (w 0x141c3828be9008e 0x331a023c6370bf6 0x2fc40e38a970a8e 0x1aa44a789070b2a)) (q (w 0x1d6c02687890efa 0x1942fd86b70ea2 0x90c3da8072809f 0x13c23b89d10986) (w 0x1428183dd07ce 0xc31b810f09f6 0x17440888ac6809f 0x374409781dd0dee))) (q (q (w 0x71c2a3833900ca 0x18742b6830d11ae 0x1445688e10c32 0x235a02ac0030bf6) (w 0x1e0c4f088970a8e 0x14456833900aa 0x15e6de8b3080ab 0x38bc15581bb1039)) (q (w 0xe407981c50d9e 0x1b54342898f00ae 0x1d4402687890f06 0x140402a8be906fa) (w 0xa45b0804f0992 0x11c0b787b304f2 0x226c23a80650c6e 0x5e402888bd0176)))) (q (q (q (w 0x238408784fb0bf6 0x217c75e804b0082 0x1445688f311da 0x1a428340298006) (w 0x5bc3fa87b2809b 0xa447a804d009f 0x23b442f8ebd0096 0x271c46b40298006)) (q (w 0x21bc5dc879d1942 0x186430e820f061a 0x3af402588e10bf6 0x22b447988ed10be) (w 0x24b439d86d5000a 0xa4397894f0e62 0xc05a803b0082 0x103c03489728053))) (q (q (w 0x3af402788bd01ee 0xa447a80e10006 0x12c01d8005115a 0xc476885f1d7a) (w 0x31b423a81f08053 0x13ec42f8029000a 0xa6476803b021e 0x17942f185a11331)) (q (w 0xc05d80050bae 0x19fc39a80368097 0x1d400986690cd6 0x42009c48d1542) (w 0x102008c17909ea 0xde01d810f03d2 0x3a1c22889971701 0x2fec64e84c50696)))))) (q (q (q (q (q (w 0xd3c5f8404d8006 0x16c11c88ff04a6 0x13427f88d7038e 0x22b4246848f092a) (w 0x5e42a4806511c2 0x169c178880911ea 0x13600183ed000a 0x35c4cd822b05d9)) (q (w 0x134480804f8f66 0x1fea026c003007e 0x1ec5c0822b16c2 0x5543d9807700f2) (w 0x5e4470848d0026 0x169c178880911ea 0xe2c45e804d017a 0x1423a88f3115a))) (q (q (w 0xc44d84fb021e 0x23ac0b7804e8027 0x11d415085db0bce 0x226c27d810f000a) (w 0xfe001803f05e2 0x23426282c111ad 0x6dc0dd822b1702 0x13405e8013007e)) (q (w 0x1524087847502f2 0x23cc178880911ea 0x22b41c588bd09f6 0x226c1f680050b4e) (w 0x2d402080370006 0x235a009c0290076 0x14aa006c85f001a 0xfe27a804b0592)))) (q (q (q (w 0x460db81bb0021 0xcdc00688f5007e 0x169c08784fb03ba 0x3af42a4806507da) (w 0x226c42f84970082 0xfe0018005115a 0x3072006c00d1135 0x179c7438b7f0276)) (q (w 0x1423a82a10bc2 0x13d42f784fb021e 0x23d418980110006 0x10401f80bd001a) (w 0x36001885f1d7a 0x10400680151179 0xec01480131136 0x460018ab7001b))) (q (q (w 0x4e00182b70019 0xc00889df0019 0x6dc2bb8a708023 0xa620182650642) (w 0xc71481d710c1 0x74112403f801a 0xc2a381c7008e 0x70c1058b76803b)) (q (w 0x1d0c3c78b9f152e 0xb6402486cd0d42 0x17ec2a381c700ca 0x207c59840478006) (w 0x1b9c3c18685131e 0xe475240498c3a 0x6ec54b86cf0d42 0x17ec02480470352))))) (q (q (q (q (w 0xa1411840498006 0x1aa41558a9703c2 0x8043c482230daa 0x194023827b0c3a) (w 0xc2fd8547038e 0x37443a981d8808f 0x28dc6de86190c3a 0x1a843538039125a)) (q (w 0x6a40dd8a970d9e 0x2f40888027008e 0x2ec00e816f0092 0x15e442c85fb05d2) (w 0x14428861109f6 0xc71c88530a8e 0x34401487a0803b 0xa6001886302de))) (q (q (w 0xcdc40180bd004d 0x218c01484030cea 0x38e442985ed003a 0x215c2bc801300ca) (w 0x184405a8bab10a2 0x442a58023007e 0xc00284fb001a 0x74714885c803b)) (q (w 0x205a00ec003001a 0x142c39d86a90586 0x1a8c09e40278006 0x38a442840299c4a) (w 0x2ea01cc003000a 0x180c52f403f8006 0x123c24a8bf1134a 0xb8c09882d0808f)))) (q (q (q (w 0x193c36d86b30d0e 0x2cc406380c112a6 0x82416089870992 0xd3c1ab8253008e) (w 0x194666818900b6 0x71c42c884f07da 0x14ea023c0030b0e 0x1262ad8e5b133e)) (q (w 0x169c55d8e29008d 0x239a023c0030072 0x128c33c89550992 0x17ec2c383ed05d2) (w 0x125c2fd8a5f1492 0x71c2c38049008e 0xc2d38abb0072 0xff2023c003006a))) (q (q (w 0xb2024c48d13ce 0x218c2f588611bea 0x1a5c704402d8006 0x46c01e829d0e26) (w 0x1940e382210062 0x3c34d40318006 0x3324013873106ae 0x3e03283ed1452)) (q (w 0x18f418b85dd0011 0x162401880bd0c86 0x17ac2d38abb0b0a 0xbf44bf82ac8013) (w 0x1aa468d89230ed6 0x193c65881110d3e 0x31c060869b001e 0xd3c1ab803112a6))))))) (q (q (q (q (q (w 0x1940c481c7199a 0x19dc004800307da 0xb430880290f42 0x38e4429804901a2) (w 0x2164431884f07da 0x169c55d803909f6 0xc71481c7008e 0x3405a8013006a)) (q (w 0x260018011003a 0xa22006c0030541 0xc0d8400f8006 0x4e00181b68023) (w 0x3af200ec0030375 0xc1a040278006 0xb600188148053 0xaca018c00301c5))) (q (q (w 0xc17c40358006 0x5c01787d68007 0x232c0118854802f 0x1e7c6dc402f8012) (w 0x1acc357834f0caa 0x364402040399c32 0x524001403d805e 0x14c00985770c6a)) (q (w 0xb2c19187790456 0xa9c076827d00c6 0xc640138d91055a 0xd843bc404789c6) (w 0x1b3c2eb85e312be 0xeac03e852d16a6 0xc8c11585770c6a 0x2a5c0f081a90496)))) (q (q (q (w 0x151c0e38065000a 0xfc0138d911136 0x3201fc4e30632 0x3b45c08e2f003a) (w 0xc8c1998063001e 0x248c34180470606 0x9c01f869f0d4e 0x71c6c8889b00ca)) (q (w 0x217c004896b09c6 0xbc6c88017007a 0x3c6c888d6801f 0x38e45d5400f805e) (w 0xf642f88530042 0x8c45e8e391135 0x5c007803d0036 0x140878dd68037))) (q (q (w 0x3c00d88570046 0x32007c017005e 0x142eb85db0066 0x217401188ec8037) (w 0x5ec1c7400f801e 0x10201ec461094e 0x338c47940218042 0x664052885e807f)) (q (w 0xfe0178009007e 0x112020c0ef1081 0x8c45640479056 0x8c46b404990a2) (w 0x8c427404b90ae 0x74046404d9136 0x6c6b940138026 0xcc1d4802d001a))))) (q (q (q (q (w 0xd2c009852b0a52 0x14ec29f80ed0a3e 0x169c00289c3008a 0x360e3800f0a92) (w 0xcec06380390859 0x1aac34c80110002 0x10454b8ae104a6 0x19ec34f86ed0e12)) (q (w 0x138c3eb8065001a 0x217c4b582c9006a 0x169c00480b511c2 0x161c0e380050092) (w 0x372c18383050606 0x17ec02685490096 0x3c010802f007e 0x364e180468003))) (q (q (w 0x1a6436780190021 0x94c355818516d6 0x1a7c54b8ae11832 0x108401587c1001a) (w 0x1184011885909c6 0xc0c18280010bda 0x12c0e385871b96 0xfc2fd802f0b4e)) (q (w 0x84007804d0a92 0xec00a88bd0003 0x1a006c04d0042 0xbc00085f30716) (w 0xc1459c4007800a 0x372c583807f004a 0x7c0e383530086 0x17cc2a480b50c92)))) (q (q (q (w 0x40268021001a 0x1e00780070bf6 0x1c71c802310ad 0x4010800d0be6) (w 0x122442f4001809a 0xc4001400788e6 0x8f42f08b810052 0x2bf401382071712)) (q (w 0x5ec47a80370016 0x3c2d380011196 0x1c47a40038012 0xec08788cb0006) (w 0x3c2d38009000a 0x8c43140038002 0xf2000c0010006 0xbc00780db0b4e))) (q (w 0x215a000c0010006 0x8c429884f1c72 0x840018001002e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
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
  intro h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h114 h115 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4007,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2057,(R u57 Z3117 57)⟩,⟨⟨(R u78 Z293 78),(R Z4097 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 Z1242 57),(R u37 Z2291 37),Z3436⟩,⟨Z542,Z1548,Z2444,Z3668⟩,⟨(R u79 Z810 79),(R u101 Z1890 101),(R u114 Z2798 114),Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4027 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R u121 Z2106 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z401,Z4114,Z401,Z401⟩,(R Z1339 u122 122),(R Z2354 u14 14),Z3509⟩,⟨(R u92 Z601 92),(R u92 Z1644 92),(R Z2511 u50 50),Z3735⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),(R Z2853 u115 115),(R Z3903 u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R (R Z2193 u44 44) u59 59),(R Z3260 u128 128)⟩,⟨⟨Z463,Z4132,Z463,Z463⟩,(R u92 Z1440 92),(R u78 Z2375 78),Z3564⟩,⟨(R u78 Z705 78),(R u114 Z1755 114),Z2647,Z3784⟩,⟨(R u27 Z941 27),(R u37 Z1972 37),(R Z2909 u128 128),(R Z3925 u32 32)⟩⟩,⟨⟨⟨Z159,(R Z4077 u32 32),Z159,Z159⟩,Z1216,Z2255,Z3337⟩,⟨⟨Z500,(R Z4156 u60 60),Z500,Z500⟩,(R (R Z1524 u14 14) u32 32),Z2414,Z3632⟩,⟨(R u79 Z767 79),Z1809,(R u101 (R u85 Z2742 85) 101),Z3827⟩,⟨(R Z1014 u28 28),Z2017,(R u121 Z2941 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4011 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R Z2062 u100 100),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z334 79),Z4101,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3446⟩,⟨(R u79 Z551 79),(R (R Z1577 u15 15) u32 32),(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨(R u78 Z814 78),(R u101 Z1895 101),Z2812,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4031 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2361,Z3515⟩,⟨(R u92 Z611 92),(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2589 114) u122 122),Z3749⟩,⟨Z883,(R u101 Z1937 101),Z2862,Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,Z2203,Z3317⟩,⟨⟨Z475,Z4137,Z475,Z475⟩,(R u92 (R Z1445 u91 91) 92),Z2385,Z3570⟩,⟨(R u78 Z715 78),(R Z1760 u100 100),Z2666,Z3791⟩,⟨Z946,(R u101 Z1986 101),(R u57 Z2924 57),Z3929⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,Z1220,Z2262,Z3394⟩,⟨⟨Z505,Z4160,Z505,Z505⟩,(R u78 Z1532 78),(R u79 Z2418 79),Z3645⟩,⟨(R u79 Z774 79),Z1819,Z2767,Z3831⟩,⟨Z1038,Z2023,(R (R u121 Z2945 121) u122 122),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R u57 Z2070 57),Z3158⟩,⟨⟨(R u79 Z346 79),(R Z4105 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1294,Z2332,Z3471⟩,⟨Z566,Z1588,Z2472,Z3713⟩,⟨(R u78 Z818 78),(R u101 (R Z1904 u69 69) 101),Z2823,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),(R Z2166 u122 122),Z3231⟩,⟨⟨Z429,Z4123,Z429,Z429⟩,(R u92 Z1431 92),Z2367,Z3522⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),Z2598,Z3759⟩,⟨(R Z908 u50 50),Z1957,Z2882,Z3914⟩⟩,⟨⟨⟨Z141,(R Z4068 u32 32),Z141,Z141⟩,Z1194,Z2218,Z3322⟩,⟨⟨(R Z484 u14 14),(R Z4148 u115 115),(R Z484 u14 14),(R Z484 u14 14)⟩,Z1470,Z2394,Z3577⟩,⟨(R u78 Z720 78),Z1772,Z2691,Z3816⟩,⟨Z968,(R u101 Z1996 101),(R u57 Z2928 57),Z3934⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4085,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1224,(R Z2271 u100 100),Z3403⟩,⟨⟨Z516,Z4164,Z516,Z516⟩,Z1539,Z2425,Z3654⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R Z1840 u44 44),(R Z2778 u50 50),Z3840⟩,⟨(R u85 Z1060 85),Z2030,(R u92 Z3087 92),Z3995⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4022 u100 100),Z35,Z35⟩,(R u85 Z1109 85),(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z378,(R Z4110 u100 100),Z378,Z378⟩,(R (R Z1312 u28 28) u58 58),Z2343,Z3491⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1601 u91 91),(R Z2485 u128 128),Z3719⟩,⟨Z823,(R u37 Z1910 37),Z2840,Z3895⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u85 Z1157 85),Z2170,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1436 92),(R u78 Z2371 78),Z3545⟩,⟨(R u79 (R u78 Z648 78) 79),Z1723,(R Z2615 u59 59),Z3763⟩,⟨(R u114 Z928 114),(R u37 Z1961 37),Z2889,Z3920⟩⟩,⟨⟨⟨Z155,(R Z4073 u32 32),Z155,Z155⟩,(R Z1206 u32 32),Z2222,Z3328⟩,⟨⟨(R u78 Z492 78),(R Z4152 u115 115),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1500,Z2409,Z3598⟩,⟨(R u79 Z762 79),Z1782,(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨Z995,(R u101 Z2000 101),(R u121 Z2937 121),Z3938⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4092,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1228,(R u37 Z2278 37),Z3424⟩,⟨(R u27 Z528 27),(R u78 Z1543 78),Z2429,Z3661⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1844 u44 44),Z2793,Z3866⟩,⟨(R u85 Z1065 85),Z2047,Z3105,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,(R Z2058 u100 100),(R u57 Z3118 57)⟩,⟨⟨(R Z296 u69 69),(R Z4098 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),Z2299,Z3437⟩,⟨(R u79 Z543 79),Z1553,(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R u79 Z811 79),(R u101 Z1891 101),Z2803,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2117,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z403,Z4115,Z403,Z403⟩,(R u27 Z1353 27),Z2356,Z3510⟩,⟨(R u92 Z605 92),(R Z1656 u128 128),(R u114 Z2579 114),Z3737⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),(R Z2855 u115 115),Z3904⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1169 85),(R (R Z2194 u44 44) u59 59),(R Z3261 u128 128)⟩,⟨⟨Z469,(R Z4134 u115 115),Z469,Z469⟩,(R u92 (R Z1441 u91 91) 92),Z2376,Z3566⟩,⟨(R u78 Z706 78),Z1756,Z2653,Z3786⟩,⟨Z943,(R u37 Z1974 37),(R Z2910 u128 128),Z3926⟩⟩,⟨⟨⟨Z160,(R Z4078 u32 32),Z160,Z160⟩,Z1217,Z2256,Z3339⟩,⟨⟨(R u78 Z502 78),(R Z4157 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R Z1526 u14 14) u32 32),(R u79 Z2415 79),Z3635⟩,⟨(R u79 Z771 79),(R Z1813 u100 100),(R u101 (R u85 Z2745 85) 101),Z3828⟩,⟨(R Z1015 u28 28),Z2019,(R u121 Z2942 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),(R Z2063 u100 100),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z335 79),Z4102,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1271 121),Z2325,Z3447⟩,⟨(R u79 Z556 79),(R u79 Z1582 79),(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨(R u78 Z815 78),(R u101 Z1896 101),Z2813,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4120,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u78 Z2362 78),Z3517⟩,⟨Z613,(R u37 (R u1 Z1677 1) 37),(R (R u114 Z2591 114) u122 122),Z3752⟩,⟨Z894,(R u101 Z1938 101),Z2875,Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4065 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2205,Z3318⟩,⟨⟨Z479,(R Z4138 u60 60),Z479,Z479⟩,(R u21 Z1449 21),Z2387,Z3572⟩,⟨(R u78 Z717 78),Z1765,(R u114 Z2684 114),Z3792⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),(R u57 Z2925 57),Z3930⟩⟩,⟨⟨⟨Z173,Z4082,Z173,Z173⟩,Z1221,Z2265,Z3395⟩,⟨⟨Z509,Z4161,Z509,Z509⟩,Z1533,Z2420,Z3651⟩,⟨(R u79 Z775 79),Z1822,Z2768,Z3832⟩,⟨(R u21 Z1048 21),Z2025,(R u121 Z3026 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4019 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R u57 Z2074 57),Z3167⟩,⟨⟨(R Z349 u69 69),(R (R Z4107 u100 100) u115 115),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,Z2335,Z3473⟩,⟨Z567,(R u79 Z1589 79),(R Z2482 u128 128),Z3715⟩,⟨(R u78 Z819 78),Z1905,Z2824,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R Z2167 u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4124,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1432 92),(R u78 Z2368 78),Z3524⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),Z2604,Z3760⟩,⟨(R u114 Z922 114),Z1958,(R Z2883 u64 64),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z149,(R Z4069 u32 32),Z149,Z149⟩,Z1195,Z2219,Z3323⟩,⟨⟨(R u78 Z486 78),(R Z4149 u115 115),(R u78 Z486 78),(R u78 Z486 78)⟩,(R u85 Z1475 85),Z2399,Z3578⟩,⟨(R u78 Z721 78),Z1773,(R (R Z2698 u100 100) u115 115),Z3817⟩,⟨Z989,(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3935⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4086,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1225,(R Z2273 u100 100),Z3412⟩,⟨⟨(R u27 Z520 27),(R Z4165 u60 60),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u78 Z1540 78),(R u79 Z2426 79),Z3656⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1841,(R u114 Z2790 114),Z3841⟩,⟨(R u85 Z1061 85),Z2031,(R u92 Z3088 92),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z379,(R (R Z4111 u60 60) u100 100),Z379,Z379⟩,(R Z1313 u58 58),Z2346,Z3495⟩,⟨(R (R Z589 u28 28) u44 44),(R u92 Z1633 92),(R Z2486 u128 128),Z3721⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z2841,Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1158 85),Z2181,(R Z3237 u59 59)⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,(R u92 Z1437 92),Z2372,Z3546⟩,⟨(R u78 Z701 78),Z1727,(R Z2616 u59 59),Z3764⟩,⟨(R u114 Z929 114),(R u37 Z1969 37),Z2897,Z3921⟩⟩,⟨⟨⟨Z156,(R Z4074 u32 32),Z156,Z156⟩,Z1213,Z2250,Z3331⟩,⟨⟨Z495,(R Z4153 u115 115),Z495,Z495⟩,Z1507,Z2411,Z3603⟩,⟨(R u79 Z763 79),Z1785,(R u37 (R u21 Z2719 21) 37),Z3824⟩,⟨Z1001,Z2009,(R u121 Z2938 121),Z3939⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4093,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1231,(R u37 Z2284 37),Z3432⟩,⟨(R u27 Z532 27),Z1544,Z2435,Z3663⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1880 37),Z2794,Z3868⟩,⟨(R u85 Z1066 85),Z2051,(R u57 Z3106 57),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),(R Z2059 u100 100),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z331 79),Z4099,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),Z3439⟩,⟨(R u79 Z545 79),(R u27 Z1566 27),(R Z2457 u44 44),Z3680⟩,⟨(R u79 Z812 79),(R u101 Z1892 101),Z2806,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4029,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),Z2135,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z404,(R Z4117 u115 115),Z404,Z404⟩,(R u27 Z1358 27),Z2358,Z3512⟩,⟨(R u92 Z607 92),Z1659,(R u114 Z2586 114),Z3742⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),(R Z2858 u115 115),Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4047 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),(R Z3262 u128 128)⟩,⟨⟨Z473,Z4135,Z473,Z473⟩,(R u92 (R Z1442 u91 91) 92),Z2382,Z3568⟩,⟨(R u78 Z707 78),(R u114 Z1757 114),Z2654,Z3787⟩,⟨(R u27 Z944 27),Z1983,(R Z2911 u128 128),Z3927⟩⟩,⟨⟨⟨Z161,(R Z4079 u100 100),Z161,Z161⟩,Z1218,Z2259,Z3341⟩,⟨⟨(R u78 Z503 78),Z4158,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u78 Z1529 78),Z2416,Z3637⟩,⟨(R u79 Z772 79),(R (R Z1814 u100 100) u115 115),(R u101 (R u85 Z2746 85) 101),Z3829⟩,⟨(R u92 Z1029 92),Z2020,(R u121 Z2943 121),(R Z3987 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),Z2064,(R u121 Z3144 121)⟩,⟨⟨(R u79 Z343 79),(R Z4103 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1282 u91 91),Z2329,Z3449⟩,⟨(R Z562 u91 91),Z1583,Z2462,Z3710⟩,⟨(R u78 Z816 78),(R u101 Z1898 101),Z2814,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1141 21),(R (R Z2143 u44 44) u58 58),Z3211⟩,⟨⟨(R u1 Z417 1),(R Z4121 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u78 Z2365 78),Z3519⟩,⟨Z618,(R u37 (R u1 Z1678 1) 37),(R (R u114 Z2592 114) u122 122),Z3756⟩,⟨Z897,(R u101 Z1939 101),(R Z2880 u64 64),Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4066 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2214,Z3319⟩,⟨⟨(R Z480 u14 14),Z4139,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u21 Z1452 21),Z2388,Z3574⟩,⟨(R u78 Z718 78),Z1770,(R u114 Z2686 114),Z3810⟩,⟨(R u27 Z956 27),(R u101 Z1988 101),(R u57 Z2926 57),Z3931⟩⟩,⟨⟨⟨Z178,Z4083,Z178,Z178⟩,Z1222,Z2268,Z3397⟩,⟨⟨Z512,(R Z4162 u60 60),Z512,Z512⟩,(R u78 Z1536 78),(R u79 Z2421 79),Z3652⟩,⟨Z777,Z1834,Z2773,Z3833⟩,⟨(R u21 Z1050 21),Z2028,(R u121 Z3028 121),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),Z3168⟩,⟨⟨Z353,(R Z4108 u100 100),Z353,Z353⟩,(R (R Z1310 u28 28) u58 58),Z2340,Z3475⟩,⟨Z570,(R u79 Z1595 79),Z2483,Z3716⟩,⟨Z821,(R u37 Z1907 37),Z2829,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4038 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1154,(R Z2168 u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4126 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1433 92),Z2369,Z3525⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1704 65) 101),Z2607,Z3761⟩,⟨(R u114 Z925 114),(R u37 Z1959 37),(R Z2884 u64 64),Z3916⟩⟩,⟨⟨⟨Z150,(R Z4070 u32 32),Z150,Z150⟩,Z1201,Z2220,Z3325⟩,⟨⟨Z489,(R Z4150 u115 115),Z489,Z489⟩,(R u85 Z1487 85),(R Z2404 u15 15),Z3579⟩,⟨(R u78 Z723 78),Z1774,Z2700,Z3820⟩,⟨Z992,(R u101 Z1998 101),(R u121 Z2935 121),Z3936⟩⟩,⟨⟨⟨Z247,(R Z4089 u115 115),Z247,Z247⟩,Z1226,(R Z2275 u100 100),Z3415⟩,⟨⟨Z521,(R Z4166 u60 60),Z521,Z521⟩,Z1541,(R u79 Z2427 79),Z3658⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1842 u44 44),(R u114 Z2791 114),Z3854⟩,⟨(R u85 Z1062 85),Z2045,(R u92 Z3098 92),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z382,(R Z4112 u100 100),Z382,Z382⟩,(R (R Z1314 u28 28) u58 58),(R Z2351 u14 14),Z3505⟩,⟨(R (R Z590 u28 28) u44 44),(R u92 Z1637 92),(R Z2487 u128 128),Z3722⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),Z2842,Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4043 u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),Z2188,(R Z3258 u128 128)⟩,⟨⟨Z459,(R Z4130 u60 60),Z459,Z459⟩,(R u92 Z1438 92),(R u78 Z2373 78),Z3550⟩,⟨(R u78 Z703 78),(R Z1735 u50 50),(R Z2618 u59 59),Z3769⟩,⟨Z930,(R u37 Z1970 37),(R Z2906 u128 128),Z3922⟩⟩,⟨⟨⟨Z157,(R Z4075 u32 32),Z157,Z157⟩,Z1214,Z2252,Z3333⟩,⟨⟨(R u78 Z496 78),Z4154,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1518,(R u79 Z2412 79),Z3610⟩,⟨(R u79 Z764 79),Z1788,(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨(R Z1011 u28 28),Z2011,(R u121 Z2939 121),Z3981⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4095,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1235,(R u37 Z2285 37),Z3433⟩,⟨(R Z534 u15 15),(R u78 Z1545 78),Z2437,Z3665⟩,⟨(R u79 Z808 79),(R u37 (R Z1888 u5 5) 37),(R u114 Z2796 114),Z3873⟩,⟨(R u85 Z1069 85),Z2052,(R u57 Z3111 57),(R Z4003 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R Z2060 u100 100),(R u121 Z3137 121)⟩,⟨⟨Z333,Z4100,Z333,Z333⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2311 101),Z3445⟩,⟨Z547,(R u27 Z1571 27),(R (R Z2458 u44 44) u64 64),Z3684⟩,⟨(R u79 Z813 79),(R u101 Z1894 101),Z2811,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u58 58),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u78 Z2359 78),Z3514⟩,⟨(R u92 Z610 92),(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2588 114) u122 122),Z3746⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),Z2859,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),(R Z2196 u59 59),Z3263⟩,⟨⟨Z474,Z4136,Z474,Z474⟩,(R u92 (R Z1444 u91 91) 92),Z2383,Z3569⟩,⟨(R u78 Z709 78),(R u114 Z1758 114),Z2657,Z3789⟩,⟨(R u27 Z945 27),(R u101 Z1985 101),(R u57 Z2923 57),(R Z3928 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4080 u100 100),Z163,Z163⟩,Z1219,Z2261,Z3351⟩,⟨⟨(R u78 Z504 78),Z4159,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1530,(R u79 Z2417 79),Z3641⟩,⟨(R u79 Z773 79),(R (R Z1815 u100 100) u115 115),Z2753,Z3830⟩,⟨(R u92 Z1035 92),Z2022,(R u121 Z2944 121),(R Z3988 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1085 21),(R u57 Z2067 57),Z3155⟩,⟨⟨(R u79 Z344 79),(R Z4104 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1288,Z2330,Z3470⟩,⟨Z565,(R u79 Z1587 79),Z2466,Z3712⟩,⟨(R u78 Z817 78),(R u101 Z1901 101),Z2815,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4035 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R Z2164 u122 122),Z3227⟩,⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R u27 Z1367 27) u59 59),Z2366,Z3521⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),(R (R u114 Z2593 114) u122 122),Z3758⟩,⟨(R Z906 u50 50),(R u101 Z1941 101),(R Z2881 u64 64),(R Z3911 u115 115)⟩⟩,⟨⟨⟨Z139,(R (R Z4067 u32 32) u100 100),Z139,Z139⟩,Z1189,Z2217,Z3321⟩,⟨⟨(R Z481 u14 14),Z4140,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u21 Z1462 21),Z2390,Z3575⟩,⟨(R u78 Z719 78),Z1771,(R u114 Z2688 114),Z3813⟩,⟨Z959,(R u101 Z1995 101),(R u57 Z2927 57),(R Z3933 u115 115)⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,Z1223,(R Z2270 u100 100),Z3401⟩,⟨⟨(R u27 Z515 27),Z4163,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u78 Z1538 78),(R u79 Z2424 79),Z3653⟩,⟨Z795,(R Z1839 u44 44),(R Z2776 u50 50),Z3835⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2029,(R u121 Z3037 121),(R Z3994 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u57 Z2080 57),Z3178⟩,⟨⟨Z359,(R Z4109 u100 100),Z359,Z359⟩,(R (R Z1311 u28 28) u58 58),Z2341,Z3488⟩,⟨Z576,(R u79 Z1599 79),(R Z2484 u128 128),Z3718⟩,⟨Z822,(R u37 Z1908 37),Z2830,Z3886⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,(R u85 Z1156 85),(R Z2169 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1435 92),(R u78 Z2370 78),Z3540⟩,⟨(R u79 (R u78 Z647 78) 79),Z1712,Z2613,Z3762⟩,⟨(R u114 Z927 114),(R u37 Z1960 37),(R Z2885 u64 64),Z3917⟩⟩,⟨⟨⟨Z151,(R (R Z4072 u32 32) u115 115),Z151,Z151⟩,(R Z1203 u32 32),Z2221,Z3327⟩,⟨⟨(R u78 Z491 78),(R (R Z4151 u60 60) u115 115),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1496,(R Z2406 u15 15),Z3591⟩,⟨(R u79 Z761 79),Z1775,(R u37 (R u21 Z2710 21) 37),Z3821⟩,⟨Z993,(R u101 Z1999 101),(R u121 Z2936 121),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u78 Z284 78),(R Z4090 u115 115),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1227,Z2276,Z3417⟩,⟨⟨(R u27 Z522 27),Z4167,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u78 Z1542 78),(R u79 Z2428 79),Z3660⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1843 u44 44),(R u114 Z2792 114),Z3861⟩,⟨(R u85 Z1064 85),Z2046,(R (R Z3099 u122 122) u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R Z3183 u58 58)⟩,⟨⟨Z400,(R Z4113 u100 100),Z400,Z400⟩,(R u92 Z1325 92),(R Z2353 u14 14),Z3508⟩,⟨(R (R Z591 u28 28) u44 44),(R u92 Z1638 92),Z2488,Z3724⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z2852,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R (R Z2191 u44 44) u59 59),(R Z3259 u128 128)⟩,⟨⟨Z462,Z4131,Z462,Z462⟩,(R u92 Z1439 92),(R u78 Z2374 78),Z3563⟩,⟨(R u78 Z704 78),(R Z1737 u50 50),(R Z2619 u59 59),Z3774⟩,⟨Z936,(R u37 Z1971 37),(R Z2907 u128 128),Z3923⟩⟩,⟨⟨⟨Z158,(R (R Z4076 u32 32) u60 60),Z158,Z158⟩,Z1215,Z2253,Z3335⟩,⟨⟨(R u78 Z498 78),Z4155,(R u78 Z498 78),(R u78 Z498 78)⟩,(R (R Z1521 u14 14) u32 32),Z2413,Z3613⟩,⟨(R u79 Z766 79),Z1791,(R u101 (R u85 Z2736 85) 101),Z3826⟩,⟨(R Z1013 u28 28),Z2016,(R u121 Z2940 121),Z3982⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4096,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2287 37),Z3434⟩,⟨(R u79 Z539 79),(R u78 Z1546 78),Z2439,Z3666⟩,⟨(R u79 Z809 79),(R u101 Z1889 101),(R u114 Z2797 114),Z3874⟩,⟨(R u85 Z1073 85),Z2053,(R u57 Z3112 57),(R Z4004 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
