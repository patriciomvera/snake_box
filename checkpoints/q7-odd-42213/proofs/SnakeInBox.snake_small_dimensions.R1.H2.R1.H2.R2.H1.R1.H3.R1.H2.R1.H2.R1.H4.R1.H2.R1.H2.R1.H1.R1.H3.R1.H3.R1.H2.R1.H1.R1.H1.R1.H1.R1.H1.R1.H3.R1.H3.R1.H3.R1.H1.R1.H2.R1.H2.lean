import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2592513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648446742556) (lf 57349) (lf 57349)) (lf 6912548903) (lf 1679437) (lf 2023651)) (node (node (lf 110510650499205) (lf 13422649416) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 14698569875) (lf 3260675)) (node (lf 117110136283283) (lf 16711622809) (lf 121510330736797) (lf 3178821)) (node (lf 121506840682645) (lf 11953868503918561476612) (lf 8781695141208057757862) (lf 3359091))) (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 10920688686960707141640) (lf 1695823) (lf 16712130793)) (node (node (lf 918820095555379332) (lf 15772336214) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288670225) (lf 1761367) (lf 3375385)) (node (lf 1677910023) (lf 33538661785629) (lf 69825364451415) (lf 3342667)) (node (lf 10551816850932691550222) (lf 56629748359175) (lf 909419) (lf 3408255))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 16040714383) (lf 1711436586065690684)) (node (node (lf 7674638247921714299016) (lf 2031851) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 14967087323) (lf 3309863)) (node (lf 117657878806662) (lf 8523341883) (lf 53332690051105) (lf 3359067)) (node (lf 10805813393) (lf 127008023044231) (lf 1957999) (lf 139647641436176))) (node (node (node (lf 40134925950983) (lf 14362894422) (lf 40134925950983) (lf 40134925950983)) (lf 7315234853) (lf 1008921229322191048) (lf 17114718431)) (node (lf 46731190509587) (lf 846776247694688404) (lf 53332555767837) (lf 3424565)) (node (lf 828746454143238280) (lf 1515681) (lf 129757943185604) (lf 3424615)) (node (lf 10773132750418941878306) (lf 936859236700815496) (lf 7449976913) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 7315497029) (lf 2056403)) (node (node (lf 92919001391241) (lf 139651399532616) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 1531274456545771588) (lf 3391749)) (node (lf 99516071190661) (lf 4094124083) (lf 9298167940976811278492) (lf 3293511)) (node (lf 8117414157133615939732) (lf 117111478853765) (lf 16712016103) (lf 3449251))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 101716168335525) (lf 7449862223) (lf 8523849851)) (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 11879686313) (lf 1540282755446259734) (lf 3490073)) (node (lf 47830433718279) (lf 11658617006051033448476) (lf 8523604055) (lf 3375445)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 1958123) (lf 3539327))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 6510223439) (lf 16980484285)) (node (node (lf 1204243) (lf 17047576702) (lf 1204243) (lf 1204243)) (lf 1387137825643986964) (lf 16846151899) (lf 3457321)) (node (lf 10330320810210796666888) (lf 1040447) (lf 1585320401457348640) (lf 3318163)) (node (lf 15100813457) (lf 1646665) (lf 8523735119) (lf 98966247473176))) (node (node (node (lf 22541666230281) (lf 15436636262) (lf 22541666230281) (lf 22541666230281)) (lf 11879686285) (lf 1008921229187940496) (lf 17114800353)) (node (lf 46731190542357) (lf 170428463464470) (lf 68725718556749) (lf 3359031)) (node (lf 6107144219) (lf 565315) (lf 129757942939812) (lf 3178861)) (node (lf 11611218085) (lf 1044949476249731208) (lf 202317522370608) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 14027432077) (lf 1728691)) (node (node (lf 7379454313395251101828) (lf 14227955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745419407) (lf 1531274456545656852) (lf 3514795)) (node (lf 117108525670533) (lf 12819325083) (lf 69825498701915) (lf 3424585)) (node (lf 4228128791) (lf 14295801989) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 128104447385737) (lf 14966989007) (lf 8523833403)) (node (node (lf 113259362508934) (lf 138553498501216) (lf 113259362508934) (lf 113259362508934)) (lf 434227) (lf 1108007568553951382) (lf 3490077)) (node (lf 188423) (lf 12685058221) (lf 140202833862871) (lf 3490133)) (node (lf 6509830161) (lf 127007486189767) (lf 8389501005) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 16644472884) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 6510223433) (lf 69826438225983)) (node (lf 10403111059) (lf 103915996995749) (lf 1810525) (lf 3195179)) (node (lf 1261025489527668744) (lf 12819341497) (lf 15101305041) (lf 3473761)) (node (lf 811043) (lf 12101424440460528091144) (lf 110621361574202983892762670) (lf 116558433779736))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 5704933395) (lf 2072825)) (node (lf 46732801187861) (lf 12416622761) (lf 123709890977949) (lf 3506487)) (node (lf 120409073885339) (lf 1614019) (lf 1612349146651181094) (lf 3342703)) (node (lf 99517413499013) (lf 1794253) (lf 1007715) (lf 116558702215196)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 15906611405) (lf 16712130775)) (node (node (lf 95118293082253) (lf 139652204838996) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 120960574963860) (lf 3457297)) (node (lf 1237015) (lf 1548349) (lf 6510338135) (lf 3162443)) (node (lf 6375563287) (lf 56630151028807) (lf 15638012073) (lf 3506557))) (node (node (node (lf 13221666949) (lf 16644374568) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 16040714439) (lf 9372081034554964132026)) (node (node (lf 26940249612297) (lf 16644882534) (lf 26940249612297) (lf 26940249612297)) (lf 417811) (lf 1794139) (lf 3178789)) (node (lf 118207768879239) (lf 16980091037) (lf 1144037465621479630) (lf 3424599)) (node (lf 53328528744465) (lf 127007083520135) (lf 16980484301) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 13423370312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 123709085573321) (lf 1720444884026638398)) (node (lf 1220629) (lf 103915996881045) (lf 68725718605909) (lf 3326251)) (node (lf 101715094446217) (lf 1548473) (lf 1892579) (lf 3228003)) (node (lf 1859747) (lf 110514274869385) (lf 140203773255855) (lf 10201423896))) (node (node (node (lf 110511187370119) (lf 116561655005256) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 14698586323) (lf 3162371)) (node (lf 99516071190675) (lf 136901614280873) (lf 139103322218709) (lf 3277117)) (node (lf 1286173) (lf 1613893) (lf 127008828350631) (lf 3457393)) (node (lf 1368103) (lf 1925327) (lf 811059) (lf 10469859356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 6241787981) (lf 2023635)) (node (node (lf 92919001325701) (lf 15772221512) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 1744981) (lf 3293443)) (node (lf 86321931657349) (lf 136901614182553) (lf 139103053717661) (lf 3227973)) (node (lf 121506572181645) (lf 117111747322053) (lf 9076843046387410583718) (lf 3391859))) (node (node (node (lf 4630683653) (lf 16912769148) (lf 4630683653) (lf 4630683653)) (lf 1333088032240467976) (lf 6376005711) (lf 16712016057)) (node (node (lf 918828891648401540) (lf 16644751446) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215841098488869093392) (lf 1540282755446358086) (lf 3408153)) (node (lf 204823) (lf 68723570810925) (lf 6376087639) (lf 3359055)) (node (lf 10551960966120767406094) (lf 56630687948871) (lf 876643) (lf 3441023))) (node (node (node (lf 4765048839) (lf 109963242962996) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 1712209) (lf 1711436586065559612)) (node (node (lf 7674638256168252850316) (lf 16912449643) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 16846135515) (lf 3375401)) (node (lf 1253401) (lf 8523341883) (lf 53332689952801) (lf 3391835)) (node (lf 15100813469) (lf 7896134315035445444742) (lf 8523735143) (lf 85772107743256))) (node (node (node (lf 22541666164741) (lf 15033172035) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 941365585509941392) (lf 9408965512754617893054)) (node (lf 46732801122323) (lf 846777897163456660) (lf 68725987057741) (lf 3473717)) (node (lf 828750302635278472) (lf 1450145) (lf 129757943185572) (lf 3457383)) (node (lf 10773096719422698307588) (lf 8560226109437932765320) (lf 7449976881) (lf 10469269532)))) (node (node (node (node (lf 1597573) (lf 13423108168) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 14027432133) (lf 2056371)) (node (node (lf 110511187435657) (lf 117661971955796) (lf 110511187435657) (lf 110511187435657)) (lf 11879702671) (lf 1531274456545771540) (lf 3416479)) (node (lf 117108257235077) (lf 94905178124558541550665754) (lf 9298167940976408625308) (lf 3342663)) (node (lf 8117414157133615939724) (lf 13490495621) (lf 15638257865) (lf 3187075))) (node (node (node (lf 10000343173) (lf 11274838056) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 7449731087) (lf 8389615707)) (node (node (lf 3154255887) (lf 15033262176) (lf 3154255887) (lf 3154255887)) (lf 11879686289) (lf 12617996332616565440534) (lf 3522841)) (node (lf 5838675991) (lf 11658900734477227884572) (lf 8523604047) (lf 3391829)) (node (lf 2214830105) (lf 98531217785703672605851654) (lf 1925347) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 53331750395977) (lf 139104127525053)) (node (node (lf 82814444134824463330082835) (lf 16913465468) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464594523139899412) (lf 14967070875) (lf 3506473)) (node (lf 1261025489527685140) (lf 8523341871) (lf 12986944728738600452128) (lf 3375457)) (node (lf 303139) (lf 40136939708425) (lf 8523735087) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 1597547) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 1728595) (lf 2089209)) (node (lf 29138736029701) (lf 170427658059798) (lf 68725718556701) (lf 3408183)) (node (lf 3959644179) (lf 581699) (lf 1892455) (lf 3309933)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 1657385143260282928) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 14832738501) (lf 1126035161941164210)) (node (node (lf 9887797121270329483268) (lf 15772319828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 121510330785941) (lf 3547567)) (node (lf 117110136348821) (lf 12550824091) (lf 6510338139) (lf 3457353)) (node (lf 6375612439) (lf 7822338331541218279556) (lf 128108608430249) (lf 3416479))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 6789194545579406164104) (lf 16040730831) (lf 16980599003)) (node (node (lf 113261375783055) (lf 139653010145376) (lf 113261375783055) (lf 113261375783055)) (lf 3959857203) (lf 1108003719927611542) (lf 3522845)) (node (lf 712727) (lf 12685058205) (lf 140202699612375) (lf 3539285)) (node (lf 18143888220177) (lf 113812943986823) (lf 8389500973) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 53331750363153) (lf 1720444884832075870)) (node (lf 12013723795) (lf 99517816152213) (lf 53332555817045) (lf 3244331)) (node (lf 101715094462613) (lf 1564861) (lf 1013431976714698912) (lf 3490145)) (node (lf 1351843) (lf 1477220814650114056) (lf 140203773452495) (lf 117657945423896))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 6107619411) (lf 2072801)) (node (lf 46732801122309) (lf 12416622745) (lf 139103053766869) (lf 3522871)) (node (lf 119857237680274) (lf 1630403) (lf 1612345298024710182) (lf 3375473)) (node (lf 12148121765) (lf 1925325) (lf 1007699) (lf 117658213859356)))) (node (node (node (node (lf 872488965) (lf 1925283) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 14832738445) (lf 17114783975)) (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 117112082825364) (lf 3358995)) (node (lf 1677910035) (lf 33539064504349) (lf 69825498701903) (lf 3195211)) (node (lf 6375858203) (lf 43435608825863) (lf 136904835670185) (lf 3539325))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 13893165199) (lf 2072701)) (node (node (lf 82209907429036952849055752) (lf 138553901154406) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550840499) (lf 6376104027) (lf 3227941)) (node (lf 83573018345606) (lf 139100905971869) (lf 1144036915530088654) (lf 3473751)) (node (lf 88521223381137) (lf 127008023109831) (lf 16980484269) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 114912858284177) (lf 14093884496544365527102)) (node (lf 15944596496403) (lf 846777897163571364) (lf 68725718605853) (lf 3178801)) (node (lf 6789122479188201341064) (lf 1548465) (lf 15906709701) (lf 3342691)) (node (lf 1351717) (lf 128106595147913) (lf 1144045712696983758) (lf 15771828248))) (node (node (node (lf 110512261111943) (lf 117661166649416) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 14295916691) (lf 3187075)) (node (lf 117108257235091) (lf 136901614280857) (lf 123709890928797) (lf 3326269)) (node (lf 51129237020685) (lf 46734412161093) (lf 131407143297191) (lf 3482023)) (node (lf 3154452519) (lf 1794243) (lf 679987) (lf 15771861020))))) (node (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 7315529805) (lf 2023603)) (node (node (lf 110511187370117) (lf 16644636744) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 51132995625029) (lf 3326211)) (node (lf 99516339658901) (lf 1531963) (lf 9298167940976811344076) (lf 3342661)) (node (lf 6936696433977169445004) (lf 13758963909) (lf 9076870068535266164902) (lf 3506547))) (node (node (node (lf 4630814725) (lf 17046683683) (lf 4630814725) (lf 4630814725)) (lf 1333091880732508168) (lf 6375989319) (lf 136905708339384)) (node (node (lf 918828892453732493) (lf 138552827412566) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702697) (lf 1540282755446358038) (lf 3424537)) (node (lf 5838675991) (lf 68723570810909) (lf 8523604059) (lf 3457359)) (node (lf 10551960982613844508694) (lf 56630151012359) (lf 1007723) (lf 3473791))) (node (node (node (lf 9597689991) (lf 116560312827956) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 53331750412361) (lf 14020088513050138345532)) (node (node (lf 7674638256168252850312) (lf 16913358972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125476) (lf 14832853147) (lf 3408169)) (node (lf 18143619768341) (lf 516143) (lf 1585320401457348688) (lf 3178845)) (node (lf 10805780625) (lf 8486430125394151096454) (lf 7449927759) (lf 10939990040))) (node (node (node (lf 40133852209157) (lf 15033983072) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 1008921229322190992) (lf 17114833145)) (node (lf 15944596496389) (lf 4228177943) (lf 53332555702301) (lf 3506485)) (node (lf 828750302635262088) (lf 855787295642878112) (lf 127558517031076) (lf 3506535)) (node (lf 10773132750418740527108) (lf 1044945627757707400) (lf 7315529777) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 14227767331) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 14832771277) (lf 1859795)) (node (node (lf 110512261177481) (lf 123159530176596) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 1531270608053633044) (lf 3449251)) (node (lf 117110136316053) (lf 12685107379) (lf 1826911) (lf 3375433)) (node (lf 8117414157133615890572) (lf 14295867589) (lf 15638257833) (lf 3219847))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 100949364644900102929432590) (lf 8389615675)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 11879653521) (lf 1108007568553951430) (lf 3244315)) (node (lf 188435) (lf 12685107381) (lf 123710025195735) (lf 3424597)) (node (lf 6509830173) (lf 98531217821735768159698950) (lf 2056427) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 12080472116) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 5436448841) (lf 1139548160517701820)) (node (node (lf 10134659219) (lf 17047683198) (lf 10134659219) (lf 10134659219)) (lf 1387141674136010772) (lf 16846119067) (lf 3522857)) (node (lf 1261021641035644936) (lf 17114325179) (lf 1585320401457250336) (lf 3408225)) (node (lf 319523) (lf 44535120437257) (lf 69826438291535) (lf 13087473688))) (node (node (node (lf 40134926016521) (lf 2031683) (lf 40134926016521) (lf 40134926016521)) (lf 12684992677) (lf 5839167571) (lf 2089185)) (node (lf 46730922074117) (lf 170428463366166) (lf 105180088500219139439820828) (lf 3424567)) (node (lf 10404369013426366930962) (lf 680003) (lf 61029808136231) (lf 3211631)) (node (lf 12148088997) (lf 1695949) (lf 202317522141232) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 1035923583082487970) (lf 15906480325) (lf 17114800375)) (node (node (lf 9887797121271134814221) (lf 16644735060) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12819226767) (lf 121510330671253) (lf 3383707)) (node (lf 117110136283269) (lf 16845856923) (lf 53332690001999) (lf 3490121)) (node (lf 6375858209) (lf 1630279) (lf 16712016073) (lf 3441021))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123428) (lf 14027448463) (lf 17114816731)) (node (node (lf 113261375774854) (lf 15435915366) (lf 113261375774854) (lf 113261375774854)) (lf 3557187603) (lf 1108007568553853078) (lf 3490079)) (node (lf 5838659591) (lf 16980091061) (lf 140202699579599) (lf 3359063)) (node (lf 53328528777241) (lf 127008023060679) (lf 7315497005) (lf 109960827043856))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 5436416017) (lf 1720444884832075838)) (node (lf 12013756563) (lf 103916265447589) (lf 68725987057755) (lf 3260715)) (node (lf 88520954929289) (lf 1564849) (lf 1859683) (lf 3514795)) (node (lf 1368227) (lf 1477224663142154248) (lf 140203773452463) (lf 123155503644696))) (node (node (node (lf 110510650499207) (lf 17046683715) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 5839151123) (lf 2040033)) (node (lf 83418980840616371454885892) (lf 16711622837) (lf 121510733455517) (lf 3440955)) (node (lf 119859250954395) (lf 1728707) (lf 1612349146650951718) (lf 3408241)) (node (lf 12148056197) (lf 1695939) (lf 1007667) (lf 123155772080156)))) (node (node (node (node (lf 1409359877) (lf 2031651) (lf 1409359877) (lf 1409359877)) (lf 26940786647049) (lf 15906480269) (lf 17114783959)) (node (node (lf 112710479093893) (lf 126458199326806) (lf 112710479093893) (lf 112710479093893)) (lf 3288719401) (lf 990909030104334484) (lf 3490067)) (node (lf 1677910035) (lf 68723570860085) (lf 6510338127) (lf 3244363)) (node (lf 4228046863) (lf 56630687899719) (lf 1117020816129196200) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 139649252048936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 16040845519) (lf 68726792364093)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 6376087635) (lf 3309861)) (node (lf 117657945956498) (lf 1564735) (lf 1843297) (lf 3490135)) (node (lf 10805813401) (lf 118211393151111) (lf 15906480301) (lf 16644177936))) (node (node (node (lf 22541666164743) (lf 14228676692) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 123709085556937) (lf 17114816751)) (node (lf 29138736029715) (lf 846777897163571348) (lf 53332555767885) (lf 3375413)) (node (lf 720660063086346376) (lf 1548449) (lf 15637979301) (lf 3359079)) (node (lf 29140078370853) (lf 128107132035209) (lf 1076488969238724782) (lf 16644243480))) (node (node (node (lf 84122371432581) (lf 123158724870216) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 14698602707) (lf 3227907)) (node (lf 99516339626131) (lf 12416524441) (lf 123709890863261) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 46734143692805) (lf 9076870068535266394310) (lf 3506545)) (node (lf 56628003282983) (lf 1925339) (lf 1666398938913718322) (lf 16644276252))))) (node (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 6912532487) (lf 6241755205) (lf 2056419)) (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (lf 7449600047) (lf 51132995510293) (lf 3350935)) (node (lf 117108525703317) (lf 4228358203) (lf 9298167940976811344028) (lf 3227975)) (node (lf 8117288054694580748428) (lf 14295834821) (lf 9076870067985174806694) (lf 3252619))) (node (node (node (lf 78582687194285503361908741) (lf 17046986878) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1333091880732491784) (lf 5302181903) (lf 2056315)) (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702673) (lf 1540278906820018198) (lf 3473689)) (node (lf 1677910023) (lf 68723570745373) (lf 69825364418639) (lf 3490127)) (node (lf 10551960982613844475918) (lf 56630687883271) (lf 1941739) (lf 3506559))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 5436465225) (lf 1711436585126035516)) (node (node (lf 7674638256168252833928) (lf 17046683755) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125460) (lf 14967070931) (lf 3424553)) (node (lf 18143619751945) (lf 8523341871) (lf 12986944728738600452128) (lf 3342685)) (node (lf 15100813465) (lf 8486466157489704943750) (lf 7449927727) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 15435874371) (lf 40134925950981) (lf 40134925950981)) (lf 12685025453) (lf 1008921229322158224) (lf 2089213)) (node (lf 29139004497941) (lf 170428463464486) (lf 68725987057693) (lf 3522869)) (node (lf 1269787) (lf 1597507) (lf 129757540286628) (lf 3539303)) (node (lf 99517413531813) (lf 1044949476249747592) (lf 202317522370640) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 15906513101) (lf 1859763)) (node (node (lf 110512261243017) (lf 126458065109076) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 12544200348022960848916) (lf 3482023)) (node (lf 99516339626117) (lf 12685107355) (lf 53332690034775) (lf 3408201)) (node (lf 2214813719) (lf 13758931077) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 101716168319113) (lf 14027448519) (lf 8523833435)) (node (node (lf 113811198713999) (lf 16644833376) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 999917328870719638) (lf 3326235)) (node (lf 5838659603) (lf 12685107357) (lf 123710025162959) (lf 3473749)) (node (lf 6509830169) (lf 118211393167559) (lf 1941613) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 6510223437) (lf 2089087)) (node (node (lf 12013707411) (lf 139654889193596) (lf 12013707411) (lf 12013707411)) (lf 101716973740197) (lf 9224371956933029675162) (lf 3162411)) (node (lf 1261025489527685128) (lf 17114325167) (lf 1585320401323032608) (lf 3440993)) (node (lf 417827) (lf 1477224663142154308) (lf 69826438291503) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 2031811) (lf 40134926082057) (lf 40134926082057)) (lf 11611185293) (lf 6107603027) (lf 16980582625)) (node (lf 46732801155093) (lf 1396149972701069334) (lf 123709890978005) (lf 3473719)) (node (lf 120407060603027) (lf 811075) (lf 1612349146651181126) (lf 3285391)) (node (lf 11342749829) (lf 1679555) (lf 202317387923504) (lf 109961632350236)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035920284480454790) (lf 13758931085) (lf 16712130791)) (node (node (lf 86321394720901) (lf 138552693194836) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 120960574963908) (lf 3326221)) (node (lf 6641530511650192507012) (lf 9224227824150620029082) (lf 69825498701911) (lf 3539273)) (node (lf 4228079639) (lf 47834058006599) (lf 16712016041) (lf 3473789))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 14966972615) (lf 17114816699)) (node (node (lf 26939175854089) (lf 15772467302) (lf 26939175854089) (lf 26939175854089)) (lf 483379) (lf 9076798001593970114710) (lf 3522847)) (node (lf 118207768879251) (lf 12684992669) (lf 1008928926708973774) (lf 3408215)) (node (lf 53328528777233) (lf 118210990497927) (lf 13429788191944845393964) (lf 116557896908816))) (node (node (node (lf 13356032135) (lf 13422362691) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 6510223377) (lf 1720444884831944766)) (node (lf 7748434236364146507923) (lf 101716973625493) (lf 53332555816989) (lf 3309867)) (node (lf 101715631349911) (lf 1564833) (lf 13060772241828601151522) (lf 3539297)) (node (lf 1466531) (lf 1477224663142137864) (lf 131407143362735) (lf 126454038577176))) (node (node (node (lf 92919001325703) (lf 17047249022) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 14430150867) (lf 139654890193120)) (node (lf 86321931657363) (lf 101716973658265) (lf 123709890928845) (lf 3178813)) (node (lf 119859250946194) (lf 1859779) (lf 128108608413863) (lf 3441009)) (node (lf 6641602578041397330052) (lf 1794255) (lf 811091) (lf 126454307012636)))) (node (node (node (node (lf 2483101701) (lf 2031779) (lf 2483101701) (lf 2483101701)) (lf 1333091880732508196) (lf 8707854109071898083468) (lf 16577781975)) (node (node (lf 774704907479523460) (lf 14362173526) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288703017) (lf 120960574849172) (lf 3277077)) (node (lf 47830433718291) (lf 68723570860061) (lf 8523620447) (lf 3293515)) (node (lf 6375858199) (lf 47833655336967) (lf 893035) (lf 3383707))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (lf 483373) (lf 14966972559) (lf 1711436586065690716)) (node (node (lf 7674566190327676371080) (lf 2031723) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 837768498751226002) (lf 104576584825608357357961242) (lf 3211559)) (node (lf 117657945956486) (lf 516155) (lf 53332690051153) (lf 3539287)) (node (lf 123705863938201) (lf 127007486173319) (lf 1135037413930401964) (lf 138548129792016))) (node (node (node (lf 40133852209159) (lf 14362001475) (lf 40133852209159) (lf 40133852209159)) (lf 3020201997) (lf 114912724066449) (lf 17114783983)) (node (lf 46730922074131) (lf 828761849185206420) (lf 68725987057749) (lf 3391797)) (node (lf 828750302635278484) (lf 1515697) (lf 15906414757) (lf 3408231)) (node (lf 29139809902597) (lf 1044949476249747652) (lf 1144045712696787118) (lf 138548666662936))) (node (node (node (lf 92918464454789) (lf 126457259802696) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 14430134419) (lf 3252619)) (node (lf 117108525670547) (lf 16711622825) (lf 139103053717709) (lf 3547567)) (node (lf 85837127663781805736230924) (lf 11953832472922519257092) (lf 9076870068535266394278) (lf 3539313)) (node (lf 2751782919) (lf 1053962173398220994) (lf 2056439) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3a468c39d0945 0x1a9635288d38f12 0x137c0a588d58a92 0x7ac17148d781de) (w 0x18a432b48d9821e 0x129246ec34911b7 0x17cc24448df88da 0xd3c12948e18c7e)) (q (w 0x17cc32b434d869a 0x1a5439a84a891c7 0x239e0a788e58d42 0x105c05148e98a32) (w 0x23b628c84a891d7 0x23be15880ef058d 0xccc478c2f305b9 0x187429a84ac91e7))) (q (q (w 0x23de3cf873491eb 0x23ee25488f98e1a 0x1bc42b985f905d5 0x1cf434786910ec6) (w 0xe7410084a90e76 0x23f63cf86e88d1f 0x240617488ff8d42 0x3bc481c2b10296)) (q (w 0x241e28f88dc920b 0x1d34484c7930f21 0x24362a4863f1217 0x9041a381fb05cd) (w 0x19fc35c86d303c6 0xc33c867d0cf6 0x2446095814a921f 0x5da489c5c30ca9)))) (q (q (q (w 0xc3e0c3818d061e 0x129448ac8f70d41 0x195c2fa82e8922f 0x1a443d186f11233) (w 0x246e39c873d0d1a 0x5a48ec5fb0949 0x125c24c803901fe 0x4cc15882e8923f)) (q (w 0x248e236848a9243 0xf12492c61d0961 0x249e25784b10c3e 0x1e3c494c79f0f39) (w 0x14a432186571257 0x246c252492d8c52 0x24be23681330a52 0x12be25786030969))) (q (q (w 0x126a25ac52f075e 0x1dd2498c1150712 0x179c31f89339212 0x24de07382c6926b) (w 0x22c2476c12511d9 0x24ee33889398cea 0x126249ec2fd02c5 0x1e7c394493f821a)) (q (w 0x19c446749418e6a 0xbf441c49438cd6 0x1e7c3a549458602 0x15344a4c79d128f) (w 0x1a543c085fc9297 0x25363c486e08f03 0x23324a7c3b700b1 0x254e46589518cce))))) (q (q (q (q (w 0x1dec39d49559286 0x23f436e49578ec6 0x256e3c9872a92b3 0x16642b0495d8e9a) (w 0x25864a3873492bf 0xed42c149638946 0x259e3aa875292cb 0x1b7c16449698a96)) (q (w 0xed4259496b8d16 0x1f1c17f87dc92db 0x1e24396496f928a 0x25ce2f9865292e3) (w 0xe0c24b49758946 0x25e61db84ae92ef 0x25ee3f4810d0fe1 0x94a4bec60505b9))) (q (q (w 0xe0c24f497f8552 0x260e15882c89303 0x261630a8619114d 0x261e43c810d1085) (w 0x1d744c4c79f0ee5 0x214408688949317 0x1ac634886b0931b 0x263e42a810d1131)) (q (w 0x1c7a4c8c7930ee9 0x9041f586d70e92 0x265606780169327 0x4044cbc2bd05b9) (w 0x109c21589749333 0x10ae2cd8624884f 0x1b624bac3b7002d 0x24f236cc2410d0e)))) (q (q (q (w 0x24f63f88831037a 0x23724cdc4770931 0x21124cec54b1292 0x25ee4bd8105020e) (w 0xffa4cfc5030931 0xf9a4d0c4f50a02 0x1b7a4d1c3e50816 0x21bc00b49a58f26)) (q (w 0x1d54372486f903e 0xb244d4c731134f 0x1dec39749ab891a 0x26be4ae854e935b) (w 0xe0c28080ff093d 0x26be4d784909363 0x1f7a4d9c7550e61 0xdcc4ba49b589be))) (q (q (w 0x74c0ea823892eb 0x26e63cf875c936f 0x9024ddc62f0cad 0x26243ce46d78dae) (w 0x19644dec5ed1313 0x130420983fe937f 0x12040b784ce9383 0x120647184a482df)) (q (w 0x270e0de810502c9 0xafa4e2c4e702fd 0xbfc17a8213049a 0xe4400b49c783aa) (w 0xffc261861301a6 0x75424c849b0826 0xdc2b249c99106 0x272406680170072)))))) (q (q (q (q (q (w 0x272623b81d5124e 0xb1c4e5c94d0f29 0x39c27383250c86 0x26864d0891e939b) (w 0xb344e7c9cb0c85 0x1064209856093a3 0x274e44184c107fe 0x184c264838d07fd)) (q (w 0x125c01c8017019e 0x11dc4e489d30932 0xdcc44183c310f2 0x15dc02b81d50c2e) (w 0x139c32149c98af2 0xe0c088849e93a7 0x11ec1ff80170a02 0x26024eac9a108f2))) (q (q (w 0xe1c24d49818a02 0x27662d7856293af 0x276e162864703b6 0x152a4eec05b02c9) (w 0x22c0b149df836e 0x278e1c8849a93c3 0x270624d89c10931 0x15824f2c8fd0f1d)) (q (w 0xa241b249e7881e 0x19ac44c49e9851e 0x249e4e0892693d7 0x270630b896f0c49) (w 0x16fa4f6c10302c9 0xe1c2b249ef882a 0xb124f9c1db13e3 0x27d619284e7139e)))) (q (q (q (w 0x27d433586290fc1 0x27ce3e482b113e6 0x27cc4fbc6710fbd 0x145c33187e093e7) (w 0x27ee17a862493f3 0x27ca4fec5fb058d 0xec44ea87c313f6 0x15c0ea861706e6)) (q (w 0x27ce3ed85790aee 0x125c24c80391329 0x14f430986710a12 0x27e24cac17903aa) (w 0x1cd417384a3067a 0x1e3c4ed49f98dd2 0x139c4fc86950dba 0x11ac15886710fbe))) (q (q (w 0x7e41ca8373132a 0xc944fb499580ae 0x17ec28c84a293b7 0x1a3439a86e1058e) (w 0x3643c787950d2a 0x142427384990c86 0x182431386710fbe 0xf0c1fb8437132a)) (q (w 0x14f41ca83730942 0x26564ed817900ae 0x12c401c80cd002d 0x130c26484970932) (w 0x33c49349db88ee 0x184c493c9c701a6 0xeec23b83ff13b6 0x7541b989950fa6))))) (q (q (q (q (w 0x1f6c2bc857b00ae 0x15dc30b862513e6 0x11dc493457b8f92 0x19ac1268638924f) (w 0x184c1098671132b 0x270423b821b124e 0x15ec1f683f10786 0x15e402b81d506e6)) (q (w 0x185c31289f30fb6 0x2654109457b8aee 0x5dc0c4499583aa 0x247c23d80170222) (w 0x178c0ed821e923f 0x1e9c31f865313b2 0x1e4c34887910d96 0x13442a2874d0ea6))) (q (q (w 0xeec3e98517123e 0x178e314837307ee 0xdcc1e184771341 0x178a3a9c05703aa) (w 0x9343f087df08a2 0x19ac338836106b2 0x15c0fc81d50426 0x185c31287cf0af2)) (q (w 0x15ec3e187530aee 0x25bc10d87db13e6 0x15ee2bb86170c4a 0x1e8c2f1c7890e71) (w 0x15ea4e0c4a3123f 0x15dc30b862505ea 0x271e3c487108af7 0x27ce1ea89d98e9e)))) (q (q (q (w 0x1e2437649f78a9a 0x195c17389f98f46 0x280609982ea93ff 0x1e7634a879d120d) (w 0x1b4c501c7870cf9 0x86c1094a058006 0x9c42df4a0783aa 0x8f2504c5610aca)) (q (w 0x282e2df826b04e2 0x28363bb87890d8d 0x280c38e4a0f843e 0x190a501c3eb0006) (w 0x190a508c68b0f22 0x28562a78a139216 0xbaa50bc9470dd1 0x282250cc6950dd2))) (q (q (w 0xac41624a1b8722 0x287e3c3871c943b 0x1c3a510c5170945 0x1532511c72b0f26) (w 0x16e42b04a258a3e 0x28a615882e6944f 0x2d2515c1f305b5 0x252432b42918522)) (q (w 0x1a163438684945b 0x8f42b2826b13dd 0x1a1e17c81ed0ac6 0x1e3a4f7c2ff1415) (w 0x16bc31f879d8f3a 0x28c60ea8212945f 0x1e844834a3380ae 0x1e9c4b38544946b))))))) (q (q (q (q (q (q (w 0x28e6483851f146f 0x1f7c26f866b0fc2 0x19c4228857b0fa2 0x18fc2f086529477) (w 0x1d2c3c787a30a8a 0x1cd439c86950d1a 0x145c31484df0946 0x19ac33887e10fbe)) (q (w 0x1d5439e473988da 0xdfa51fc6f1147b 0x1c6433dc67b0e02 0x3f44cb4a4187d6) (w 0x1f4a4cbc8d9002e 0x28ec3e783b50e72 0x15ee1ca857b0fa2 0x122a319c6330c25))) (q (q (w 0x27fa39cc4e101e2 0x18a428f8a3b8692 0x2916485854e9487 0x15224b1c9630a91) (w 0x1e5431f4a4792ba 0x2926245872d0d1a 0x1522525c4510a9d 0x25842a44a4d9426)) (q (w 0x29460d788ed149f 0x23b231bc63704a5 0xbaa529c6950e6a 0xac42548a3f947e) (w 0x295e28b8a558256 0x23a60d7812511d1 0x1b2c52cc7550e29 0x1aae34986aa94b7)))) (q (q (q (w 0xac45214a5d82a2 0x298622b854c94bf 0x1244531c9710f29 0x15942d783790c7e) (w 0x17cc2454a658ac6 0x1a443ca87310c86 0x1b8637086e50d1a 0x19f633f867d0005)) (q (w 0x17ec346872d0915 0x1b8432182c70f2a 0x124451183d08cff 0xb242fd848a8d1b) (w 0x542396c6df0e56 0x147c2a4473191aa 0x299e034814e91ab 0x18fa534c1190295))) (q (q (w 0x234c36344098812 0x1b3634986cc8d8f 0xb9c469c6930de5 0x29b6106825294d7) (w 0x1bc537c45107a9 0x260e077898294e3 0x137c3148a2f0ac1 0x29d62288a3894e7)) (q (w 0x1b9a53bc4df1086 0x1ccc4c186938d26 0x3bc532849103b6 0xde426f862914ee) (w 0x114434646e794e6 0x281650282408d1b 0xed42bc85770dcd 0x1e7432146e78af6))))) (q (q (q (q (w 0xbc20a83928f3b 0x7b434385630aca 0x18e4126821294e7 0x11fc15e83f10c26) (w 0x158c01d80170726 0x15c0ea83730ac2 0x18a426f8a2e94ef 0xe4c1f98a76945f)) (q (w 0x15842b1803b03da 0xdcc32786e7145e 0x120c2bc85770c2e 0x153a373c63b076a) (w 0x19ac53b4a2f93b2 0xec0f6839307e6 0xfce1b985610ac6 0x19ac4448a711079))) (q (q (w 0x18fc3c8868b0e1e 0x11fc15e86130c4e 0xe541b981f5002e 0x29de2d7805703aa) (w 0x105410982430b7d 0x169c5398a770aca 0x15c0ea837307e6 0x76c39643f38c76)) (q (w 0x1c3c1bc868b0aca 0x1bc0778a6f0d1a 0x137c444883d10aa 0x1b8637082c68d1b) (w 0x19ac346472d8bea 0x1a3417f86248d1b 0x185c1ca86e707e6 0x120c2bd85790aee)))) (q (q (q (w 0xf3a1f9c4df076a 0x1b4c120468d88a2 0x1b9e2fc82e68da7 0xfaa53bc5f30c7d) (w 0xccc4cb471d8e3a 0x29e61968252932f 0x1e4424485f30c85 0x1de2395c68b0e56)) (q (w 0x29ee3a887798ef6 0x27ba53ec9d9079d 0x8b42b18565082a 0x1a8a114c6250452) (w 0xb224f7c6df0f26 0xd244824a7f81de 0x143425849058246 0x2a0e3bd87129503))) (q (q (w 0x35415f4a858d4e 0x2a1e0d7890481ab 0x2a2622884570f69 0x2892545c0970319) (w 0x1a942a74a25835e 0x16ec2b14a8d82a2 0x2a4609182ec951f 0x195a549c1df121d)) (q (w 0x23fc0a74a958bea 0x256c3514a9785da 0x2a6e26e84889533 0x2314241837314e5) (w 0x214c482894294e7 0xed42bc8a73035e 0xd2454849058aee 0x1c3434a86e914e7)))))) (q (q (q (q (q (w 0x241441d806f14de 0x221c4a181f9072a 0x15ec1f98671076a 0x265c4f4821287e7) (w 0x6a40da87ff0666 0xccc3ff490583aa 0x36407482dd132f 0xabc17a89050296)) (q (w 0x1a4435086f105d6 0x129c39a873d0d2a 0x7e41ca83730256 0x22942bd846d00ae) (w 0x23dc36e473d87e6 0x4ac4c184a7120b 0x1dec36449e988da 0x19e254ec6a70d93))) (q (q (w 0x27a233cc0030cf6 0x294c394467b872a 0xe542b28379091a 0x3bc23685790aee) (w 0x1cf4429867b03b6 0x19ee2bd83f3114a 0x129a39ec1b50a91 0x4ac15889e9947e)) (q (w 0x294628c8a5094a7 0x52a31bc5ad0c6d 0x294254fc48b1532 0x229a528c4df072a) (w 0x29440fc866b14be 0xbaa550c57b07e6 0x1a543748aa38246 0x15dc30b89fa954b)))) (q (q (q (w 0x2944550884713f7 0xfce2bd83f30cf6 0x19ee2b083790911 0xfca528c127029d) (w 0x27bc16443f38ce2 0xd0414f8a929543 0x894111811d024e 0x1ba436582eb05ce)) (q (w 0x1c3438a86950d22 0x1a46158806f14de 0x1262549c2b105d5 0x2aa606c8aa789a2) (w 0x229a555c4511085 0x17ec1754aad8a32 0xe442b24aaf894e 0x24b61a4892c9563))) (q (q (w 0x1cd63748735155d 0x2abe34587910c7d 0x7e41ca8a5713d5 0xfcc4fd88450af6) (w 0xe5434889ea9567 0x21e4448885b101a 0x27ec422857b03f2 0xfcc559888b076a)) (q (w 0x20c44498228901b 0x15e42bb8617101a 0x1a42114c67107e6 0x1f9c3f187eb0ff2) (w 0xbfc109824f1342 0x7e40ea839506e6 0x1a4441d424f80ae 0x230c410887105fe))))) (q (q (q (q (w 0xe54158824f139a 0x276c4ca424f83f2 0x1a4617f89270c26 0x2a02127c477049d) (w 0x231449347e38232 0x93c31386290c26 0xeec23b89c90c4a 0x15c30b8373076a)) (q (w 0xfcc2bd85790aee 0x2292127c2290ce2 0x19c41278a5f14ae 0x93e1ca81f90af6) (w 0x7541b989d50785 0x17d432143f380ae 0x1b7c3c8880d858e 0xed43a949278d16))) (q (q (w 0x269c16343f387e6 0x138c50147538d52 0x53c2a780eb00be 0x114444449958296) (w 0x229c3a683b50a9e 0x17cc36f8a530d16 0x39c19289cd058e 0x153a345c2b1072a)) (q (w 0x4ac2288735128e 0xeec1d888a71112 0xe54345880107e6 0x2324114857b03f2) (w 0x1a843a589948d17 0x114423a87350d2a 0x229c4448a530256 0xfcc21083bb0762)))) (q (q (q (w 0x1a2c27384d51002 0x8a42bd81f9072a 0x232443a8825118e 0xf440a382c88d17) (w 0x28242b1837903b6 0x1c343c7863f0b5e 0x150439a86950dba 0x295409584510be6)) (q (w 0xec4453888914a6 0x20041f983ed0776 0x250c464868b036a 0xe5412782b10cd6) (w 0x15ec2bc857703f2 0x1532127c2290ce2 0x145c1e8c4a912c2 0x1a56542814e8d17))) (q (q (w 0xfa236fc391093d 0xe1c24b4947870e 0x11440d7868a932b 0x211c095866b10aa) (w 0x15ec1ca824f1086 0x1a2e1d883bb13f6 0x1a424d0ca5d0ead 0x11dc312824f109e)) (q (w 0x15e41b981d50786 0x8a434589fb0ce2 0x15e630b80570aee 0x153c02d8443128d) (w 0x139c350874b029e 0x1cd43f4879f036a 0x214c427812b07e6 0xe540fc824f108e)))))))) (q (q (q (q (q (q (q (w 0x1a2c4fd86710af6 0x8a42bb8579076a 0x1e64372880c8453 0xfce1808624849f) (w 0x8a611485770c2e 0x29ba2bbc45107a1 0x4640ad457991f2 0x2f420884608af7)) (q (w 0x1e7c361468b818a 0xd2449746918dd2 0xc9407886e08dd3 0xc940d68a4c8dc3) (w 0x24be18186248e6b 0x184a4a3c4770961 0x190218ac3150626 0x15124d3c5b30646))) (q (q (w 0x23c0b249c992c2 0xbec31249d58606 0x27ee1988a7893b7 0x17a2529c1f505bd) (w 0xb1a4c4c6531312 0x19d44594a5592b2 0x158a52ec22914af 0x2a062b28a79882a)) (q (w 0xfa2506ca0d0449 0x11dc24d4a85805a 0x29763358a5c9567 0x190a370c4eb0dc1) (w 0x1bc1124ab594c6 0x129c2fb856e956f 0x2aee27589229573 0x11541ea4abd81d2)))) (q (q (q (w 0x13ac55a848a957f 0x170c3294ab58c52 0x2b0e275848a9583 0x1e8a4dec9bd0ca5) (w 0x15642c14ac58f12 0x632563c6170b12 0x17541294ac98132 0x2b3651183d69597)) (q (w 0x12b2567c52f0959 0x2332568c47d0a5a 0x2b4e33686430c52 0x2b5646f89410915) (w 0x2b5e19a88c513f5 0x94a56cc7550ec9 0x159a56dc32f066e 0x255c2534add86f2))) (q (q (w 0x2b6438a4adf8aea 0x2b660748ab48e2b 0x632570c4390bbd 0x17dc2b94ae384de) (w 0x2b9e3c4877695cb 0xd041a385211325 0x194c21184050b66 0x1e8c2f685e90caa)) (q (w 0x1d843cf87890ee6 0x18a410085750eba 0x1dcc2f644238b86 0x2ba602481628ebb) (w 0xe744918941094d 0xb416f494188da 0x2372575c10902ca 0x17d41774aed8a52))))) (q (q (q (q (w 0x1dec3d186ef0cb6 0x196e3b087630f12 0x190a577c5f10add 0x1bcc1774af189d6) (w 0x1ea42b886ff0bf2 0x4cc2948aed0cb6 0x1e2437a465b8692 0x2222185c30b0dda)) (q (w 0x2b143b046ed8b2a 0x1bd631489bc8de7 0x27b23b1c77b0ec5 0x157424d49bd810a) (w 0x2bce1ca8586958b 0x2bd60b1802b02bd 0x189257bc4d1093d 0xb8a57cc6170b12))) (q (q (w 0x2b9c3884afb820a 0x11541eb85ef0e23 0x247c46f4ae780da 0xac01682e295fb) (w 0x2c062d7856695ff 0x84e14780530425 0x2272147c5c3111d 0x2bb2581c88f08da)) (q (w 0x2bb6099852915fa 0x3640828ac30ff9 0x2c16025858295fb 0xb6a583c10d0935) (w 0x11541eb4b098c1e 0x2c3630782de9617 0xa587c477160d 0x9ac2b346858d0a)))) (q (q (q (w 0x1c4c4d684889623 0x26b603683d68e27 0x196a589c2a10f81 0xee41f3465b8b86) (w 0x1c0028140962b 0x2c662e185e8962f 0x1e463c889910bd1 0x2b7a48fc91f0949)) (q (w 0x1efa4c8c5c3073a 0x13c05e4adf8542 0x3409e4b1b8092 0x1bcc32c413d827e) (w 0x1d863c48760827f 0x2b523c4c0f11585 0x23e41ea4ad588da 0x2c76017849a91f3))) (q (q (w 0x2c7e15084550de9 0x195235bc6ff0d6d 0x287c3814b218c52 0x16c45204a1f87d6) (w 0x2c9630385669647 0x23aa0a0c2bd0281 0x13c14848eb806a 0x84e0ea8212809f)) (q (w 0x85210bc1d5042d 0x75c15f421583aa 0xafe2d686388523 0xf1a2d6c5a90bb5) (w 0x16a42ee43c786e6 0xf161b983c48bb7 0xe4a1e1c3730785 0x75410c439386e2)))))) (q (q (q (q (q (w 0x17762d485de8433 0x7da2dfc5a70b7d 0xc4c06a41f783a6 0xc4e30c862481ab) (w 0x23ca2efc5a915c1 0x167c2db4639820a 0x8260e682088b6f 0xdfa1c0c3690701)) (q (w 0xdac1d4437f86d2 0xeb61b583ac8753 0x17421d5c36b0755 0x168c2ab45d18b42) (w 0x78e0e581e28aaf 0x7820f2c1cb03c9 0xbcc4e141e18396 0x270e2d38a0a91e7))) (q (q (w 0x1cd2213c527084d 0x19d4569473589ce 0x2b4e1508ae69417 0x243a570c59f1645) (w 0x1a0c00141cb8396 0xe34080028d07 0x32a013c689004d 0x1a7406546818d36)) (q (w 0x1a2636782408197 0x90234dc6d10481 0x1c641f542418daa 0x1b3e38d83ea8d3b) (w 0xfaa368c71f07d5 0x1c8c21643eb8e42 0x1c66393842c8dab 0x12fa216c7250859)))) (q (q (q (w 0x1d0c25f471b8e82 0x1c7e3ac8556897f 0x17f22abc75b0aad 0x1e142fe47218f06) (w 0x1a063cf86808bfb 0x1c6a36ac79f0da9 0x1e4c013471b8f3e 0x12fe3c984be804f)) (q (w 0x1a62390c7930e41 0x1dec21646998ef6 0x1aa63aa86a8885b 0x32a35ac7550d69) (w 0x1d5438c40cb8eaa 0x1ace37f86b28e33 0x1a72344c78b0d11 0x1e3434d469d8f16))) (q (q (w 0x1b3e3c686ce8d37 0x1c0a35dc7870d75 0x1e1c38346ff8f0e 0x1c1e3c3871e8e07) (w 0x902001c76f0005 0x1d2438442418ede 0x1a0e3a486828e13 0x1aba368c7490da1)) (q (w 0x1bf437d46af8dfa 0x1a5e37e86968df7 0x5a1fac3f5002d 0xdc400b437586ea) (w 0x1bf6435801686e3 0x5a1b3c367002d 0xddc00b437386e6 0xfbe1f7801686ef))))) (q (q (q (q (w 0x5a1fdc3fb002d 0x216400b471f905a 0x1c9642e80168e47 0x5a393c873002d) (w 0x218400b474190ee 0x1d2643480168e87 0x5a3aac7cd002d 0x210400b475990ca)) (q (w 0x1dbe3d980168eb7 0xffa00bc7ed002d 0x20241ff4015802a 0x2e00583fe8ef7) (w 0x1dea008c01107fd 0x75c06a43ff9036 0x1bf640c86fc81ab 0xdda1b3c80706cd))) (q (q (w 0x7442ab437783b2 0x7460e887068aaf 0x1c8a383c8030e3d 0x203c392471f9016) (w 0x1c9641187268e47 0x1d0a393c8270e81 0x205c3a447419022 0x1d263e287548e87)) (q (w 0x1d6a3aac8150eb1 0x1eb43b74759900a 0x5e3f280168eb7 0x1a1a3b7c36915c1) (w 0xacc50246878b2e 0xb1c0ef877b856a 0x544374783859a 0x1e16460800b0022)))) (q (q (q (w 0x1ea43c3c8d305d1 0x7b415e82de8f17 0x11d41cf867c8f1b 0x212a3c9c4a50952) (w 0x11ec1b8479f8b86 0x280a3d6c49f127e 0xf5a3d9c47108de 0x2a6424847cd88a2)) (q (w 0x138407481510fdb 0x204651783d69013 0x281233fc72d0cfd 0x94a396c1fd0406) (w 0x19f240dc2ab054e 0x8042b8482d823a 0x216628889ba9083 0x2176224844f07d5))) (q (q (w 0x542430c6090965 0x144c2a4486581ca 0xd24091891890d3 0x1dfe355877e90d7) (w 0x207c460881b0f79 0x1b443b585b69037 0x21644a485488ed7 0xba2439c4d30a22)) (q (w 0x21a243bc11d0572 0x46c0a5486989a6 0x238c245490f81be 0x1d343a5895b1252) (w 0x14cc3c249bb8a92 0x122c2fd82e89407 0x1a8c350895b11fa 0x1a7a502c1230296))))))) (q (q (q (q (q (q (w 0xaac05340038006 0x1a7e10085728557 0x28be1a4851f0cb1 0x126254cc3b307c1) (w 0x2b9e2818ae18226 0x25da591c3af11e9 0x7fc175497789fe 0x2c0088726964f)) (q (w 0x170c2b74b299192 0x2cb6227854e9657 0x29421a1c3430cad 0x16842f34a5180ba) (w 0x49c4164b2f8b3e 0x2cc6037814e905b 0x2462599c12305d1 0x1d5c3a588d31252))) (q (q (w 0x2cd626f854e9233 0x122a194c6f70651 0x169431f46f7828a 0x2ce63168642966f) (w 0x9fc32a4b3b863e 0x9fc32c4b3d84fa 0xed4256427f84fa 0x9ec1764b3f8c3e)) (q (w 0x167c59b4b4184fa 0xe00180f4966f 0x3d603180ed02a1 0x194a4cbc335132d) (w 0x15f22d2c5a50b42 0x11dc24e4b43876a 0x2b8623b8ae0968b 0xdc25a3c44507a9)))) (q (q (q (w 0x1bc0a84b498076 0x2d361bc8b449697 0x1c925a7c47712d9 0x1b241124b51822a) (w 0x208c56b4b538d4e 0x3645a64ad7866a 0x11dc089849c969b 0x2d260e98b4896ab)) (q (w 0x4641ca850d095d 0x2d66318865496af 0x2d6e24d84130a11 0x53a5aec01506e5) (w 0x443a04b5f8d4a 0x2d8645080150016 0x275a5b1c9d907ad 0x11dc25b4b658202))) (q (q (w 0x27ce4f9854e96cf 0xf5a5b4c46f0911 0x88a5b5c6a71506 0x11dc59f4b6d8402) (w 0x2dc64fc890696df 0x147c4674b7394e6 0x2dde54e822296eb 0x294448780f50cf9)) (q (w 0x243e469876681eb 0x294628d85110da1 0x2de628d85110e39 0x2ca646480151651) (w 0x2dee37886a90291 0x2a761128a9d029d 0xb6a5bec4df0a91 0x12da5bfc1d703a6))))) (q (q (q (q (w 0x1a942a64b81872a 0x15125c2c1511707 0x45400b4b6396c6 0xccc5bf4b878226) (w 0xedc5ae4b898fca 0x21742a74b5d875e 0x2e3608083729717 0x24c25c7ca7b0a95)) (q (w 0x4045c3493188ee 0x15f41498a30970f 0x25742484a318b06 0xf9c4d184649723) (w 0xf9c01783de9727 0x2e5e080849a972b 0x2e662a4895d0915 0xdd25cdc45f07c1))) (q (q (w 0x25243294b9d88fe 0x18a43294b9f8a92 0x2e8e04d818c9743 0x17725d2c6910445) (w 0xe542564ba78866 0x20b410382ea9753 0x2eae36b86d30d06 0xdac1b483cf10ad)) (q (w 0x2ebe28e854c975b 0x2ec604681f90475 0x15fa5d9c5330959 0x193c52ec57d14ba) (w 0x10e41e24bb58c2a 0x2ee60688176976f 0x141a5ddc4510a89 0x20ba283c50b07e2)))) (q (q (q (w 0x114c2a6450b8116 0xa40534bbd8372 0x24d25dfc0c3018a 0x26225e0c5c30c52) (w 0x29a4c4c5c30c52 0x9a4018841b0306 0x592134c0bf018a 0x127a5e1c0850212)) (q (w 0x1e9c32c4bc589f2 0x2f2602583c4978f 0x1c1a582c0491609 0x1a4c1654bcb805e) (w 0x242c2a54bcd83b6 0x2f462f984a4979f 0x2f4e2a489610949 0x1cd628f86290e69))) (q (q (w 0x236c3148a110f41 0x29325eac4e7064a 0x1f40b24bd78be6 0x17ba5edc10317b3) (w 0x1e41ba4bdd88ae 0x2f862ca862497bf 0x2c025f1c39d07a1 0x10dc1e24be586f2)) (q (w 0x11fc2598be78962 0xe642b74be98c32 0x170c32c4beb8b8a 0x17b453d854e97db) (w 0x1c409c816297df 0x2fce09988de97e3 0x2fd60af804702c9 0xd741714bf786ba)))))) (q (q (q (q (q (w 0x2fe6017803b02ca 0x29345fdc5f317a5 0x2916522864697fb 0x23425ffc6010ac9) (w 0x157c24e4ae595ca 0xb7430586110c9a 0x15f4114857e9803 0x170c51e8bc68453)) (q (w 0x15642b14bc791a2 0x16242ac85609807 0xde4603c5af180b 0x302e23b84b29813) (w 0x12a2606c387093d 0x28b42a44c0f873a 0x16242ac8228945b 0x17243294c118c2e))) (q (q (w 0x47c09486849827 0x305638e83eb0f26 0x17241cb84270da9 0x15ba213c92911ee) (w 0x255c2b94c1792ae 0x306e23b84969833 0x28aa013c095004d 0x1ac58540958662)) (q (w 0x23dc4dc8ab89457 0x307638683d49573 0x2f4a4c8c46d1321 0x13542878c1f88e6) (w 0x292c48586469843 0x122a611c4e30b62 0x129a25dc4bb097a 0x156430944bd8256)))) (q (q (q (w 0x309e15882c6984b 0x30a624b80390931 0x52a404c1b51011 0x50c09d47ed8fda) (w 0x1adc1a481a49857 0x30b6483851f0f52 0x153a617c08313d9 0xaf45a44c31836a)) (q (w 0x52a5a4c2e305ba 0x13842484c3381ce 0x19c44384c3581d2 0x30e62e08c10986f) (w 0x29824d4c9a9058d 0x6b45e94a618362 0x30f60998c3b8a32 0x30fe0888389093d))) (q (q (w 0x186c2e983b10af9 0x27604e830e9883 0x12ca621c1bd02e5 0x9c40fb4c458c3e) (w 0x25b630f896c988f 0x31261b7836b0d3d 0x312e0f682f105c5 0x1cfa626c6bb03c5)) (q (w 0xa40ae47878f0e 0x12ca627c103031a 0x12c2628c4b1086e 0x6a40c64c538c32) (w 0x315e17d82dc98ab 0x2cca62cc2f505b9 0x104c24d4c5b8562 0x2d6c24c4c5d8932))))) (q (q (q (q (w 0x23d61dd88f496b7 0x1c8262fc1af0a91 0xd2462d4c618562 0x17f2631c8d318b7) (w 0x18a41b7836d0562 0x319627b849e8bfb 0xb22633c58910cd 0x1542584c698d26)) (q (w 0xc540bb4c6b895a 0x31266248c6698db 0x31aa1dec3bd095d 0x1bc2633c61908ee) (w 0x10f42ee46b58d6a 0x31be2c1857d0422 0x42638c3c1158d 0x12cc257843108fa))) (q (q (w 0x14c30c83e71346 0x14c2594c738092 0x1f2c538882a98eb 0x1f2e1b5830105fe) (w 0xbd443885fd107d 0x2e9c1f345fd8ce2 0x31de035814e974f 0x1a3263cc12b029d)) (q (w 0x30da346c73b1506 0x31ee28b8ac10c52 0x31f603b82fd0475 0x267a63fc47712ed) (w 0x5824cfc477020e 0xb1a640c15d06c2 0xee41f24c83864a 0x17fc3048c6a990b)))) (q (q (q (w 0x69435a82e8990f 0x1ad61588c82834b 0x320e0e183330311 0x35a644c10d1819) (w 0x4dc07c82bd08fe 0x322e23d849881af 0x8e21dec1390779 0x16fa646c16300a6)) (q (w 0x11ec4eb4c8f84ea 0x324e2ac85649923 0xba264ac38707bd 0x9cc2df4c978692) (w 0x326e23e8c6a9933 0x21b264ec5910c49 0x31244154c9f8cea 0x194c61c88669057))) (q (q (w 0x128c51e87a718f6 0x218c28b836d06d6 0x19ac43a8629193e 0x20aa438c67110e2) (w 0x2eb438689b90b2e 0x17f452c87ca9057 0x19ac43a8c9f10c6 0x186442b882b0c4a)) (q (w 0x217a2fec87110be 0x28d23e5c8710626 0x20fc31482b10e42 0xdb433582f510ea) (w 0x1f2c64f886306de 0x17f62fe87218b2a 0x17f4228872110ad 0x28c22fecc9f10c6))))))))) (q (q (q (q (q (q (q (q (w 0x25b2390cac718e6 0x186439047cb88fe 0x1c862ac858f076a 0xc4a2fec5fd186d) (w 0x252c32c482b85f2 0x25b61008b7290e3 0x275a51ac1071335 0x10c41f04a5988ee)) (q (w 0x2eb609c84af00f2 0x12b261bc5190a91 0x4146254c49878a 0x17f44364c738666) (w 0x31ee086899a8bfb 0x12c264fc3871835 0x311c2b04ca188fa 0x3242623c60d0aca))) (q (q (w 0x1e40b14ca381f6 0x329e27c8496994b 0x14e2654c10d05bd 0x3e416f4cab87e2) (w 0x23c0b14cad83da 0xdbc1b58b2a995f 0x32c613781f69657 0xbaa659c08107c1)) (q (w 0x543914cb5923a 0x32de44980110016 0x12bc25883c11739 0x40c3914b9d8c3e) (w 0xaec16d4cb981ee 0xa944bf4cbb83da 0x1ce40d68a4692ff 0x186c2be4a4789c2)))) (q (q (q (w 0x2d3e30f8b4e997b 0x32fe1a083471325 0x2e7a660c03b03ed 0x331626f8cc38c52) (w 0x331e07180f30d09 0x1d22664c4df0e55 0x1f6c0058011002a 0x116422e80109997)) (q (w 0x4ac48e82e8999b 0x30ca667c8f711fa 0x1dec1634cd18356 0x187423e8bb28ef7) (w 0x18a419289d29767 0x334e191864293a7 0x335622981b10a99 0x1aec09a8b2703c5))) (q (q (w 0x2c9e36b86d30d06 0x176a66bc2610c8d 0xb122edc2970882 0x24244d2832319ae) (w 0x336628b848099af 0x20944098a431041 0x73433586750ce2 0xe7447441cd839e)) (q (w 0x147c5cf41cf80de 0x208631485c31027 0x542412c45113e5 0x25cc25249f38d52) (w 0x336e034815092e7 0x129266ec61105bd 0x146446f4a3f947e 0x338630689f099bf))))) (q (q (q (q (w 0x2d0a671c10d1895 0x4fc2b84b438ab2 0x33962cb8312827f 0xe4a673c9f90ca9) (w 0x26e42b84ce9882a 0x299606c8a6499d7 0x2b02676c4df1471 0x145c5604cef8a1a)) (q (w 0x18146544cf18c52 0x145c3294cf38c4a 0x137c4914cf58c52 0x33e626f8bba99ef) (w 0x32ea5b2c47b16c9 0x58265dc2f1065a 0xe1c24e4cfb80b6 0x30de0d78c3699fb))) (q (q (w 0x13745964cff92ce 0x3406304849c965b 0x1892681c4df0cfd 0x4dc3e54d058b2e) (w 0x341e02d82228f97 0x1262684c10b16b5 0x73440e4d0b89f6 0x7461b781d0839b)) (q (w 0x323a1b7c36f0aad 0x11dc6294557883a 0x8a630b8228903b 0x33ca629c2f71959) (w 0x345f44c8f85f6 0x1eb608687ac97d3 0x2fe23b5c59f0ed5 0x149c2134bf98072)))) (q (q (q (w 0x20ae2cb882a884f 0x119e23483ed08cd 0x11a62c086010b09 0x2fe22c0c2bd18a5) (w 0x145c5e3458585e6 0x109e2238426978f 0x2fe641c807b10dd 0x314e26984dd07d5)) (q (w 0x88a656cacd0911 0x19e2679c20300ba 0x23dc65a4679839a 0x4043c64d0d91fa) (w 0x52c48a88de8f1b 0x343e2cb8234922b 0x2b0a4a0c12b1281 0x17d42fd864314c6))) (q (q (w 0xc1c18482e694c7 0x1b9e37385709587 0x532688c39d0add 0x47c2524d138256) (w 0x4e409b87269a2b 0x34661ce84a69a2f 0x12da5c6c1151719 0x122268dc61d08fa)) (q (w 0x1a1433c83eb09b2 0xae41754d1d839a 0x10242444d1f825e 0x1026484895b09d2) (w 0x2f62690c25703c9 0x3e40af4bd98212 0x71c0b24d23826e 0x349e2ab803c9a4b)))))) (q (q (q (q (q (w 0x2c3419a83910ace 0x43404181eb05c6 0x142424e41eb85e6 0x34a61f783fb06e2) (w 0x184a556c51f1559 0x1ff232ec65f0cba 0x82c119465f89ce 0xff403b897f04a6)) (q (w 0x184415e8b5b1a52 0xccc0f682df03ae 0x338c1988335065a 0x7ae0f582f3021a) (w 0x338e0d681b10f55 0x186c2c385a91595 0x15144b088de9597 0xa142f6496189be))) (q (q (w 0x17cc609427b84f6 0x17b412d876a9827 0x252c560476b8bce 0x14c02b84ae9297) (w 0x11c02584ae9a53 0x32ce1c48cb29a57 0x18be31785210ca5 0x148e09285230949)) (q (w 0x73429085271325 0x34be306849c9a5b 0x100e2a684030a91 0x1e0a211c1cd0845) (w 0x7343964783839a 0x1ece0e687b28e5b 0x19f2342c1cd0d09 0x734341467d839a)))) (q (q (q (w 0x1b5e0e686d68d07 0x1b4a36cc1cd0db1 0x73434446d3839a 0x1a6e0e6869a8d13) (w 0x1e4a120c1cd0481 0x7344c94793839a 0x3d60e680f49327 0x20b2001c1cd0005)) (q (w 0x7345d5482d839a 0x30560e68c149757 0x1dea65fc1cd197d 0x734663477b839a) (w 0x7360e68b26998f 0x21ba593c4451325 0x822698c0f70206 0x2d0a360c6830d82))) (q (q (w 0xe842b94b438b16 0x166c047823c9a67 0x221c22987be9a6b 0x34e666383ea9a6f) (w 0x17b269dc451137d 0x1dc0b14d3d88a2 0x185430b88bc9a7f 0x350e09589149a83)) (q (w 0x5400580110ea9 0x1a141f54d45915a 0xbac2fc85709a8f 0x24826a4c8d31372) (w 0x339c5144d4b867a 0x173e10285cf068e 0x339e13a82730319 0x13b2536c1d514d9))))) (q (q (q (q (w 0x2f0a3a2c69d0e8a 0x143c38e4d4d85e6 0x3c44064d4f8a2a 0x203648489a509d6) (w 0x354620c840f0aa5 0x351a6a9c2750149 0x7e45794d5586f6 0xac409582e895e7)) (q (w 0x28e05181849aaf 0x35662bf80570af9 0xeae38e87030755 0x356e0b180cd02c9) (w 0x2a426aec2011451 0x18a44894a918402 0x169c1c385609abf 0x2a426b0c8830b56))) (q (q (w 0x8041124d6391fa 0x359e077814c9acb 0x2f826b4c51f0de9 0x11dc6244d6b8c32) (w 0x194a624c61918ce 0x35b62e186290a3e 0x34426b7c5b31325 0x1a4c4dc82c70bf2)) (q (w 0x35ce0858d249ae3 0x22846bac39d079d 0x165c2b0831306f2 0x34326bbc5ab0b4e) (w 0x4ac2544d798256 0x158c66085609af7 0x16ac2d382491afb 0x325e08c8c968493)))) (q (q (q (w 0x2be26bfc12f0949 0x18a45784d818602 0x2ba256bc31915ae 0x3ec0b04ae980a6) (w 0x3dc1b94af1826e 0x360e0dd815d0206 0x1c2a6bbc4511aed 0xe74572470b8d0a)) (q (w 0x361635d86d295cb 0x361e31584d90c7d 0x89a6c4c60505b5 0x2f240ae4d8b80de) (w 0x15c63a4d8d8966 0x23dc4dc8ae498eb 0x1dc636c877095cb 0x363e0d484d10319))) (q (q (w 0x9226c8c5c71325 0x2d6a6c9c2f505fe 0x43430186050c72 0x256c33d4d9587e6) (w 0x169c2368cf50f42 0x16a411488b70b86 0x137c33588c90b56 0x19c44628675115a)) (q (w 0x27546bb88828b4f 0x1fec0de81070492 0x271c6ca884f13a6 0x1e843d188931212) (w 0xc4c4508cf50b4e 0x170c33888c507fa 0x19d44568229116e 0x19ac46485ab0b52))))))) (q (q (q (q (q (q (w 0xe746b042498fb6 0x1e8c2f1812b0952 0x19c446285c319ea 0x92433588c90a2e) (w 0x16ac2d48229116e 0x237a2d3c675115a 0x137c2368cc50dee 0x256c2f185a71126)) (q (w 0x145c67a87a10f46 0x22dc2e18671118a 0x16a433a88ad0452 0x92433588c90b56) (w 0x92418988a08493 0x80432d42499b26 0x23442fb8d108b4f 0x33d43d185e30ec2))) (q (q (w 0x14e462445a98a2e 0x16a445083fd07f2 0x232433a88ad0b86 0x22dc2ca88830cd6) (w 0x92433888c50b12 0x19ac67688c887f3 0x22b422883f91126 0x23142ca88830cea)) (q (w 0x1512124c2490ce2 0x14221fcc4510a2e 0xff624b849b020e 0x1e2a2d5c10702bd) (w 0x1bde48d867b923a 0x34423edc9c11581 0x1f6c3d185f70ec2 0x1fee1ce85c31582)))) (q (q (q (w 0x2bda427c07102c5 0x27e46af488386f2 0x228641686d29127 0x351a456c5171af5) (w 0xacc16248b781ba 0x146c2e68652918b 0x232626c8b688b9b 0x5323b4c6890ed1)) (q (w 0x101c2a749c181be 0x1c7257bc44b07ae 0x1bc1eb40f581ea 0x1b4c0ff867c96d3) (w 0x2d0e30f8b42998b 0x344609582011969 0x15242a684d510b9 0x47c09486849ac3))) (q (q (w 0x35ee031867c9aef 0x264c316831d0c81 0x36562e586d29b27 0x179a6cbc6291581) (w 0x1cf26ccc5ed04b6 0x1a6c35f473d89ce 0x92446042098412 0x1a6e017849e8493)) (q (w 0x15c235fc2011401 0x170c56088c18be2 0x366e04580c49403 0x34326cec2870bd9) (w 0xa1c2b84d9f8266 0x110c1f04da18502 0x16ae0de85aa9b47 0x19f26d2c4d10a9d))))) (q (q (q (q (w 0x4a40a64da781e6 0x1a41134da980ba 0x36b602e814c9b57 0x8926d7c1f90b05) (w 0x2902690c2231a42 0x53421280210796 0x101c46f84bb094e 0x129e236848b091a)) (q (w 0x90619582410df1 0x1c9225dc3a31325 0x7f44c946f980f2 0x18c41a14db18746) (w 0xac40ee81ca8687 0xa7c14e86d28397 0x13a426c871c9b67 0x231618e88c49b6b))) (q (q (w 0xb8a6dbc5f50c7d 0xcc6584db985e6 0xc841664cb18ace 0x8042ba4dbb83ba) (w 0x36fe2dd81f69b7b 0x94a1a6c2490699 0x92450d42538492 0x1a1e12486869437)) (q (w 0x27ea504c2491411 0x92456d49fb8492 0x2e124800a95b7 0x52008c2490021) (w 0x9245ae40158492 0x25fe124897e96bb 0x3332390c2490e41 0x9245364ccd8492)))) (q (q (q (w 0x29b615b8db28493 0x17ba0f2c26103c9 0x37062f385d1053a 0x370e0de81c70fe9) (w 0x264a194c6890651 0x443a14dc5867e 0x8626e3c00b002a 0x12845564dc980ee)) (q (w 0x373604b803c9b97 0x1ed26e7c5f50589 0x1b641b74dd18112 0x324e2c68c9286df) (w 0x374e3ea80ef1091 0x33426e7cdcf0c85 0x16641f24cd1824a 0x5400880169bab))) (q (q (w 0x103c1f14dd78016 0x12fe31584be9bb3 0x17b26eac08f1ba9 0x25fc11e4ddb8b8e) (w 0x37760f68cbb0b32 0x1a126aac37d1aa9 0x29026efc0df01da 0x172c32a4de186d2)) (q (w 0x98613082c49bc7 0x1f726f2c25d03c5 0x34626f3c7fd01d2 0x6fc0af495792ae) (w 0x29ee53d85ec9bd3 0x37ae40080e90fc1 0x2802131c2630651 0x1cec51e87630f4e)))))) (q (q (q (q (q (w 0x256c3a68c369bdb 0x37c626f8def8916 0x2b043298c391095 0x2a3e0f48a8e9873) (w 0x337a278c4f10f09 0x306425e4cdf8266 0x37ce0d78bd29833 0x23326fac7dd08da)) (q (w 0x28f42534df795da 0x37de3368df6894f 0x137c6398c3b0ff9 0x31ce2368df7115e) (w 0x207c10d8bf91bb9 0xccc17180fd11b2 0xe5c60e4df983da 0x19b44664c1d884e))) (q (q (w 0x137c28c8df49bf7 0x4cc6398df7115e 0x37f633988ca98e7 0x30ea57dc33b15f5) (w 0x11b457d87fd09c2 0x1cc3de4dff83da 0x21bc1058bbd0466 0x37e446c8253110a)) (q (w 0x1d2c32687fd0b76 0x37d447b84d109c2 0x207c4bf87dd11be 0xb6c15e860b1976) (w 0x37fc28c81ed066a 0x4cc4658dfd115e 0x6a45e945bb98e6 0x23660b081650232)))) (q (q (q (w 0x1c925dec1c106c9 0x16fa639c08300ee 0x1a1a139c273082a 0x31cc2cb89db0c02) (w 0x185c64e45818b02 0x158c01c8ce88d0f 0x181416f80398aca 0x165c0f686250c02)) (q (w 0xf4264ec5bb0906 0x33a628a84490746 0x22f26fac4df153d 0xe1464c4df98cd6) (w 0x18046c485650ac6 0x37fe0f6859b0856 0x38062e382050ae1 0x32726b7c5b11add))) (q (q (w 0x16ec33885bb1bfe 0x189430a88548b77 0x214c428859715da 0x14646f94c9d8b76) (w 0x327433888509be7 0xa1432a45bb8b76 0x327617885ba850b 0x28225b5cb6b029d)) (q (w 0x17c47c4dff8726 0x16ec17f88509c07 0x13f427845bb993a 0x312c584803889e3) (w 0x38161d98010993b 0xf1a703c05f0299 0x38261f283e9085e 0xf0a705c5c108d1))))) (q (q (q (q (w 0xe2c2b44e0d8ba6 0x1dda707c59903de 0x349c7074777929a 0x2ffa4a6c1ef0716) (w 0x52a693c1ef0716 0xa2410c4e0f93de 0xa2611e82390433 0x22ba708c1f905d5)) (q (w 0x2bb44594df79bee 0x37de6fb86750cd6 0x2532709c5c91325 0x13644c9494d810e) (w 0x24ec4654e1589d2 0x25826fbcdf71c2f 0x386608c84510a32 0x12e41f1843b0f09))) (q (q (w 0xde452085990136 0xab40628489018e 0x1cdc07987bd12b6 0x6c4221844f0892) (w 0x237c56a87fd0352 0x146461e8bd312c2 0x1f7470c8885011e 0x232c26f886d08da)) (q (w 0x37cc2dd8df70232 0x46446584df08da 0x3640af443b9bee 0x14645e98ad50352) (w 0x37dc46584df08da 0x1f7410d896f0876 0x3bc6f7443b8266 0x137c2dd846d0876)))) (q (q (q (w 0x234221dcdf71196 0x18fa25cc4511392 0x27263148cf50bc2 0x29060ad89d51ba1) (w 0x18a467a85e11491 0x22226e8c4df08da 0x275448487a71392 0x1cdc51e81a908a2)) (q (w 0x237c5e9896101b2 0x137c2368dcb15aa 0x2bb43f049c98232 0x10ec33589c913ab) (w 0x19ac6e549c99bee 0x114422b8a409b97 0x2f4c4b080d90352 0x258626f846d15aa))) (q (q (w 0x24a43a68dd10a89 0x11b4245872912b6 0x4cc4b04a4189be 0x302660485e692c3) (w 0x10ec17f8dcb12c1 0x19ac4e489d51bee 0xd245f649618876 0x28f43d38af91176)) (q (w 0x10ec17f811911be 0x37dc4b089550a2e 0x23442f88c169393 0x145c4eac7fb073a) (w 0x18c43b44c178b86 0x194c12d827f0b6e 0x170426e8d3d0bce 0x1d2c3d38c1107f2)))))))) (q (q (q (q (q (q (q (w 0x1cec47b8a3d0ef2 0x305c45d84510a2e 0x145c5f9825b88da 0x6f452387fe84ff) (w 0x272413f8887195e 0x25844aa87df0a2e 0xbfc6fb85bb08da 0x145c520427f8876)) (q (w 0x18c622b854e8b6f 0x11b46f846538372 0xab45d8476981de 0x221c3df82eb0b36) (w 0x1cfc12d81b911a6 0xac409588df1a86 0x3bc3b489550a2e 0x37dc2dd82ff04fe))) (q (q (w 0x25742a2425b8876 0x146425c427f8916 0xe9c1d18d468877 0x25861ca8e0a92bb) (w 0x18ec4e4c6e912a9 0x233212dc25b1483 0x1e1c46f4a478dd2 0x2ec618c818c8f0f)) (q (w 0x9025f9c5991a4d 0x3042120c30704ba 0x1dcc2f3425d8bbe 0x27562e189d49a4f) (w 0x151a6a1c6a10295 0x247c5174dcb8362 0x72a48fc5170266 0xd243c341cb83be)))) (q (q (q (w 0x374636382268f0f 0xf0a6f7c7a91401 0x1b45854df180a2 0x23dc28c88d09617) (w 0x19f46d948d18e52 0x299e0dc8a669bef 0x245609281af1229 0x2b1a66dc1b919b5)) (q (w 0x3552705c39503f2 0x14a43c34d5586d2 0x3bc28c89148f0f 0x1e0e6dd8782922b) (w 0x53270cc1cb0591 0x4cc3c34e1b93de 0x30f43fe47878562 0x387e2368c3c9c3b))) (q (q (w 0x1592710c1b71731 0x15926dfc5611b7e 0x160a711c38b03ea 0x25fc11d4e2580a6) (w 0x23c4db4e27936e 0x92411a49b79016 0x32ec0f68a8f12fe 0xbf44db42498ab2)) (q (w 0x24a4500497f8f8a 0x4438f49b79372 0x23ba547c0150016 0xb3265dc9831bca) (w 0x7b464e4de593de 0x18ec4aa4c9d85e2 0x289e1c28a269c53 0x2582715ca950591))))) (q (q (q (q (w 0x27e45f6496183f2 0x1740a74e2d9aba 0x38c61c98dbe9c5f 0x1845374e33800a) (w 0x109c2e4875c9c6b 0x296c3e64427888e 0x296e2e28d908ebb 0x2a2a6c8c1dd0589)) (q (w 0x132c0bb4a8b8206 0x354e20e8d529c6f 0x346a65cc1071971 0xc0c69a4d1b8a66) (w 0x32be1818cae9a6b 0x148a3d9c36d0f65 0xda433c452388e6 0x19e61788ddc86d3))) (q (q (w 0x298a6eec51f14c1 0xdac1d54a6389d6 0x35be2cf8d6e8757 0x9224aec36b12b9) (w 0x168452d42498b1a 0x30762238c1c94b7 0x34726d8c36b1b61 0x140c6004d1d8f66)) (q (w 0x300619d811305c6 0x922406c3251019 0x4946f9424985e2 0x344e0378d129be7) (w 0x25f271ccaad0971 0x29aa71dc33b020a 0x2fb409f87a90bf2 0x19c6a3413f8b86)))) (q (q (q (w 0x243c2b94067889a 0xf2e1e582248ae7 0x19e1e7806707a5 0x1742487ca190d41) (w 0x269471545d18ee2 0x28660ef82c88ee3 0x1b1436189290ee1 0x30642fc89e88ee3)) (q (w 0x1a4410f4a6b8256 0x174c5da4c1985d6 0x1bba5dac5590b12 0x23044894d478ef2) (w 0x38ae1dc83729227 0xb2248bc9170295 0xad408f8e3d9c1e 0x11d408f89169c7f))) (q (q (w 0x2396472814a922f 0x52a53dca7b0a99 0x4942a68e418d4a 0x2e12721c1af0a32) (w 0x127a5c2c06f08a2 0x39161c88ab1006e 0x2682723c673115d 0x1a1442e49a180de)) (q (w 0x25c088818c9c93 0x15642c589f09c97 0x393e21880c49c9b 0x1e1266cccd91199) (w 0x30da728c4f309fe 0x7bc5584e5389a2 0xc8436b4e558ab2 0x11d43604e578636)))))) (q (q (q (q (q (w 0x34344b089729cb3 0xd1c72c4961915a 0x23dc6678d0d094a 0x258272cc12b0bfa) (w 0x145c09588f71252 0x396e2c7862492c3 0x12a272ec6a51495 0x541b84e5f8086)) (q (w 0xe441c683ff0022 0xdac1b684a29cc3 0x17c1cf88e686d7 0x239e0948e2e8947) (w 0x732251c1290945 0x1ea466c41cd83ba 0x193c6ab891b11a6 0x22bc1a485170256))) (q (q (w 0x397c72c4cd98ce6 0x38be47b812b1a1a 0x33663388cd910a1 0x7362fe82b10399) (w 0x1b0272cccd91199 0x199c72c4e5f8502 0x336431d89429cb3 0x2e0c0a74cd99cb2)) (q (w 0x146403784511707 0x14da72cc125035e 0x289a731c3ed07e2 0x11cc2524e658c1a) (w 0x17b42da8d949ccf 0x1c746d9844d0bde 0x35fe23a8d7e8b6b 0x36563388cd90fb9)))) (q (q (q (w 0x39a61a381fb1451 0xefc2c3844100b1 0x102c21980109cd7 0x39b606c849e8817) (w 0x125a737c3010fc1 0x3432738c4f308f2 0x27bc6134e738402 0x1d4c0a549ef8296)) (q (w 0xac409581b501ce 0x23e647c84a88ea7 0x299a739c1331ce5 0x1ac4424e758256) (w 0x11e43094e778f7a 0x28862fd8a209cf3 0x247635088f71239 0x350a6f2cde502a1))) (q (q (w 0x1a541ea4d439a1a 0xbac2fb85728d2b 0x29ac2fd857393d2 0x23c608688f094d7) (w 0x804535c12b14d5 0x8041ce8a6a9cf7 0x8441df85869cfb 0x33408b43bf8bae)) (q (w 0x295652a8d569cff 0xdd2550caa11a25 0x6d43eb43ff87fe 0x13942a74e818fee) (w 0x246c33d848089cb 0x2002240c3490266 0x6d4488467b835a 0x1afe15886be9223))))) (q (q (q (q (w 0x275248dc1ad0fcd 0x26da3fdc7fb0be6 0x2dfc40249d58402 0x3a0e1d983e496ff) (w 0x1392240c5290901 0x18c6bb44e5889e 0x219603188649aef 0xf822d2c5a5118d)) (q (w 0x18c1124e059c0a 0x3a1e083849e9d0b 0x159c2b485590b39 0x89c1bc85af03b6) (w 0xa8403689ad0bde 0x18342b3459d8792 0x184c1698cfc9d13 0x152426b885c85a7))) (q (q (w 0x170c3174e8b8a9a 0x23c2cc83e89d1b 0x841c04e8f870e 0x30ca748c3d5079e) (w 0x3743424c338256 0xe1c1f14e9381d6 0x16644f84e958b32 0xe1c71583e49d2f)) (q (w 0x74c72a808f1946 0x39944bb4e2b9c9a 0xf9421783c70022 0xe1c0478e8f1ce2) (w 0x3956005837492ef 0x311a732c5290ff5 0x12c1ef4e998216 0x37448b4e9b87d2)))) (q (q (q (w 0x4a41d384a89d3b 0x345623a8d149d3f 0x26e455c82e50ae9 0x2ae60d5814e85cb) (w 0x1d526d5c2a11b55 0x1aac63c4ea180ee 0x5945fa8bca98f3 0x3a8e26285049797)) (q (w 0x278a597c451165d 0x11dc25649e388ee 0x3a9e4fe848a9d4b 0x2932754c0ef0295) (w 0x152a755c4e7064a 0x7ec6624ead8a3a 0x296c67586dc998b 0x76c45e82c50402))) (q (q (w 0x3abe1588569180a 0x3a6624f8e99092d 0x3ac662882d05d5 0x15f2758c2b101ba) (w 0x1912519c57f1466 0x3c427582c71396 0x26cc2534645864a 0x26a43c444a78d52)) (q (w 0xdf44d549a981e2 0x180450449ab83be 0x75c0ec86129d67 0x14bc1d784ac9d6b) (w 0x2d845208cb69d6f 0x12b43068586996f 0x17fc4304eb98c3e 0x12cc263853890c3))))))) (q (q (q (q (q (q (w 0x8424844c7895e 0x1d5c35580ed02a2 0x1d4a75dc74d12b6 0x740a54ebd864a) (w 0xe9c5354ebf829e 0x10fc0594ec1840e 0x1ec404588428167 0x398427b84969d87)) (q (w 0x36461918d909d8b 0x3b1e30286110959 0x3b261b983750959 0x1592765c5170ff5) (w 0x18ac6b74ecd8b12 0xe742bb4ecf8c5a 0x270e01789c28aef 0x3a8252ac2b114a9))) (q (q (w 0x124c46c4ea18106 0x244a46cc46b09a2 0x1bbc46987630f52 0x3b461008d5d1227) (w 0x92c0ea825d158d 0x3b4e1c685be84bb 0x15d26d3c0e31b4d 0x122a76ac2070742)) (q (w 0x36844c94ed788e2 0x206440385f708de 0x20662cb8802900f 0x25fe1e4859b12fd) (w 0x209a6d0c66b0e4d 0x12b253ac66b14ea 0x3b661ca85450a1a 0x19c441184df14e9)))) (q (q (q (w 0x3c004897f0e3e 0x19d440a4edb8026 0x205276dcedb1dbb 0x19ac33a88271486) (w 0x1c1c10086711046 0x240098edb1487 0x290a76dc2b1001e 0xac400780090026)) (q (w 0x1d0465c899a9487 0x29d476587e509a2 0x19c440a88230e6a 0x1f1433588270cea) (w 0x1c8c521897f0e3e 0x3b6c009800f0012 0x1f962868ba88e3f 0x24009871f10dd))) (q (q (w 0xd246af471f801e 0x201419a8b7e92ff 0x16fc1f882be9487 0x11ac30c85671d6a) (w 0x1244245874106f2 0x2b5c3ca89711246 0x2400982450c9e 0x92c0ec81d3001e)) (q (w 0x36441184eb04a2 0x240098da1101e 0x32a45c48b7f001e 0xbcc521881f05be) (w 0x1c7c40281d70f8a 0xd24716424b83a6 0x1c7e28e854484a3 0x16fc0ec81d31501))))) (q (q (q (q (w 0x39f438349238ac6 0x29d61cb84a892e3 0x9745638bb50785 0x343a12ec1d5001e) (w 0x1d6c40182ad05fe 0xe742bb81b91cf6 0x4c12e87430496 0x7540e9800f0012)) (q (w 0x248a0eac4a10792 0x9160ec81d3048a 0x2400981d510dd 0x128412e41d5801e) (w 0x754095824b102e 0x24009886f0792 0x1bc12541d5801e 0xde43a187070f9a))) (q (q (w 0x9142b385890b2e 0x24244e386470b5e 0x139c2a2874d0e9e 0x2e245bf88230632) (w 0x4c40282f51486 0x7640e9800f0012 0x2a8a12ec81f08a2 0x1d0c38383c38402)) (q (w 0x4c12285890b2e 0x1d6e158800f0012 0x15143ab88d30ce2 0x200e40f825d08a2) (w 0x1f3438b88d30eb5 0x11dc037849706f2 0x137c2cb87230e0e 0x1d043388823048a)))) (q (q (q (w 0x3c009800903aa 0x200c268881f04ba 0xc0457c881683ab 0x75412ec7c50496) (w 0x2e442a241d5903e 0x974615881c8eb7 0x1d04437800f0026 0x143400780090026)) (q (w 0x7560ea851903aa 0x1daa401c34116b1 0x16c447048058ef2 0x4c437492386f6) (w 0x2062521c00f0012 0x19c412e824500de 0x19c452148199486 0x2f0433588269503))) (q (q (w 0x4c3a188230b5e 0x201a413c00f0012 0xb9c55b82591586 0x1b3439589b917d6) (w 0x1c342fd85f711a6 0x32b420087170e1e 0x159c1bc83930f9a 0x1c1c3a18201104e)) (q (w 0x91426f85970b12 0x290c12e8a811046 0x4c0ea880f1032 0x7640e9800f0012) (w 0x28ba0eac4510792 0x165412241d99252 0x290c0ea880b0ce2 0x91648284bc83ab)))))) (q (q (q (q (q (w 0x32a20eac1d51db9 0x75e0e981d705e6 0x23aa12ec4fb15c1 0x75443744bd8112) (w 0x2600780130012 0x16bc2ab8bb10c81 0x4e26c8642801f 0x18fa0eac8691715)) (q (w 0x13a449148078b62 0x37c07686829017 0x146c6b7863e901f 0xa4c2ee48198a22) (w 0x37ba411c5830afa 0x209e37788d30ec6 0x208a475c06f1acd 0x193c29c49058b12))) (q (q (w 0x241fd83f50cea 0x248e00486191d92 0x290e1b883771411 0x21ba540c5bf0acd) (w 0x6bc75449239246 0x21bc4918da09587 0x2b5e2c48a309247 0x3aca570c58f1461)) (q (w 0x16545044b598b2a 0x2e261bb878516ff 0x2dfa5c5c4fb092d 0xdc41f783770c76) (w 0x16546df4b918012 0xdc41bb8b910e4a 0x2e46004821b0582 0x2ea61ba8371092d)))) (q (q (q (w 0x33f25c8cb9110dd 0x2e445474bb19ca6 0x241f783f507f6 0x2ea60048ba89723) (w 0xf7c1f2808d08c9 0x2a3c1b983710b32 0x241f783f507f6 0x45a5dacb910e0e)) (q (w 0x126c5da84fb1baa 0x2a3c1ba837306e2 0x2ea45c887070582 0x241fd83ef07ea) (w 0x1c1c37e825a9753 0x2ea45b087231722 0xfd41f783fb1246 0x185c5704b918012))) (q (q (w 0x2a3c1b88b8895c3 0x241f783f507f6 0x19943934a8f8c76 0x1d5c2a485171713) (w 0x35140da89110d56 0x3645c384d10e92 0x126c24b8b07194e 0x2a3c3928cb70f0a)) (q (w 0x248c5b0837506e2 0x241f783f507f6 0x1a1a547cb910eb2 0xfbc5214b8785f2) (w 0x2e22521c5970012 0x19bc6a28b899d96 0x2a3c5c387431486 0xfbc1fa892316c2))))) (q (q (q (q (w 0x2b5a337c00907f6 0xddc4b887430c2e 0x2c1c3a4866f06e6 0x2d84547837106ea) (w 0xfec1f783f51246 0xddc56b49718012 0x185c004866f06e6 0x11b426f843a95af)) (q (w 0x37a408c89908877 0x375c33481050e4e 0x1c9426f84eb1a8a 0x332c17d8201196e) (w 0x19bc383839d1cf6 0x25c43918ad70e86 0xfbc547892316c2 0x2e1e00483fb07ea))) (q (q (w 0x4bc6aa871300cd 0x3682033c46d026a 0x2b5c3a1846d182e 0x248c5b089710e46) (w 0xfec1fa83ef151e 0x1484033412f8012 0x1c9c3fd89910a4e 0x2e1c0978d450cd2)) (q (w 0x2b5c3a1839d0402 0x19bc38389710e46 0x248c5b083670dfa 0x241fd83ef07ea) (w 0x4cc5b04067951e 0xfec1f783f51246 0x7dc540412f8012 0x159c1368ae286cf)))) (q (q (q (w 0x994588466f99ce 0x35145e3872684cb 0xd9433a866b067a 0xfd44918b61037a) (w 0x2a3c00483fb07de 0x23ac66583370602 0x256c3c48dd704ca 0x346439f87370d56)) (q (w 0x165c3a1870706ce 0xdc41bb8a090b12 0x2a3c033875908da 0x248c5b08a410e4a) (w 0x241fd83ef07ea 0x1644497412f825e 0x35121b3c6171b2a 0x4ac2bb46fd994e))) (q (q (w 0x2e243a14713835e 0x2d840338a4306ce 0xfec1f783f51246 0x290c37e8a8f0012) (w 0xfbc1fa837107f6 0x4bc391800906ea 0x1e6c6b8878e86cf 0x1c9c31485c30c86)) (q (w 0x28242c487430cd2 0x134406c8725064a 0x125c24d8ca7002e 0xdd41b883771716) (w 0xfbc1fa892316c2 0x19c3ac800907f6 0x5e547812f0e46 0x3b2c3a186171209)))))))))) (q (q (q (q (q (q (w 0x2d841b983770e4e 0xfd400b8d451246 0x2a3c00483fb07de 0xff473d87488dfb) (w 0x28242c48743073a 0xdd41b883770c76 0x2a3c4918b61002e 0x4bc39183670e0e)) (q (w 0x241fd83f507de 0x5c3328724802f 0x31aa00bc86f0dfa 0x18d473c412f8a5a) (w 0xdde24088cc86cf 0x11b42448a231ae9 0xff622f83e287f7 0xf8a332c9e71411))) (q (q (w 0x9c420781f7005a 0x2e8237eca090ac2 0x48c53347238b92 0x1d26085849a8e87) (w 0x1e2607c81090e81 0x1d02482c10d05b9 0x23ba491c0770106 0x1bb2122c46d048a)) (q (w 0x39f46a0492f8792 0x2b141714971930a 0x279e2cb8c9c9323 0x290e4d289091b9d) (w 0x233a4d4c3251351 0x2a065208a6789be 0x2b5e30889910c49 0xbec571c90512fa)))) (q (q (q (w 0x11ec5fb87269623 0x1c345568ae496c3 0xe744598451079e 0x80431289850cea) (w 0x464556868e95cb 0x22241898ae4970f 0x2c1c4eb83790aba 0x2be40fa88bd16c2)) (q (w 0x2b96588883d05f6 0x2b92588c55d0c49 0x215444c898f03da 0x2b960f68854931f) (w 0x229a5b0c6171cb5 0x11ac23b84d11be6 0x22cc3f0849b093e 0x18944b888889713))) (q (q (w 0x20f45c4855d070e 0xb5416c87e10cea 0x2ddc48842d5919a 0x2dde271854e85b3) (w 0x1bc5c14b898896 0x2e4617a88549717 0xb725d4ce7d1111 0x29b256bc97d15ae)) (q (w 0xbac68f821f0cfa 0xb6447e86c900c6 0x52c40086a10d4e 0x21d446380d90226) (w 0xb6676082010256 0xb644be86ed0c49 0x226446688551cfa 0xb6457c88bc85b3))))) (q (q (q (q (w 0x2e1216cc83d119a 0x1c9c06c8c670a1a 0x11dc0fa89910dda 0xb644cc88a70626) (w 0x2e4441e87e103b6 0x21544c78ae505aa 0x2b5a16cc899119a 0x6d440082f50226)) (q (w 0x2b9416a87e105b2 0x22644668855131e 0x265216ac8cd14ae 0xdc2ca8387188e) (w 0xe1c75742d9981a 0x16cc2f8862b0dda 0x191c32185af0b62 0xb34349879b1676))) (q (q (w 0x20f443a80e7064a 0x341c1f2498f8792 0x1c9c37183b30d92 0xdc07f82010592) (w 0x15644eb88bd01b2 0xac41c38a090c1a 0x2ca431d883d03b6 0x200427a8501125e)) (q (w 0x13443f081db131e 0x80454940379286 0x29ba4c7c12b125f 0x382c5374a6d9db2) (w 0x1bc375870f05d6 0x39f445e812b0562 0x33145d282ea94df 0xb2418e80dd01d6)))) (q (q (q (w 0x29bc4d28a4319ae 0x231c0958d95119e 0x1bc16081db10ea 0xac441e87e11112) (w 0xde43ae822294df 0x374075849b198a 0x335c164831d01b2 0xac403789a51486)) (q (w 0x1c3c3a68a6c8ebb 0x11dc03784510eba 0x39c0da8a8c8ebb 0x1d7446785031002) (w 0x1bc2688875118e 0x25c453788a708a2 0x76c26880371112 0x19d445987e1107a))) (q (q (w 0x31a438b4037919a 0x125c06c83790f9a 0x1bc0ed84771336 0x25c61588aa08ebb) (w 0x2dac136826f18a9 0x127c40083791982 0x4ac4b880d901ce 0x76c158875d114e)) (q (w 0x114403780370582 0x20f446686751166 0xe1c623426d8fc2 0xb6413688888ebb) (w 0xde46682c1006e 0x70406384350179 0x16c452d884084db 0x191c59d85f10c56)))))) (q (q (q (q (w 0x1d7c349879b0c86 0x139c1928a43059a 0x41c0fb880104aa 0x76c43a80d90216) (w 0xc4a12ac83d0582 0x88a21ac477158a 0x8045c386cd19f6 0xe7422883cf0e2e)) (q (w 0x275c24d888906f2 0x229c57c88bd03b6 0x2ab44b14841886a 0x127c1ce81a909a2) (w 0x1c9c2ae86ed17ea 0x180c235847b0c4a 0x10d4453883d1082 0x21061808af9117a))) (q (q (w 0x189455685770dd9 0x58430181a90232 0xe44016849b02ca 0x95421a88a71082) (w 0x233c1808af9117a 0x95633a88b30ce2 0x15ca21ac75d13ad 0xda2b9c201073a)) (q (w 0x15da01bc8cd04aa 0xc9440042558a32 0x1d7606c81070596 0x15444483f71725) (w 0x41c393825502e6 0x1f040b28d5b0362 0xd6c1aa8363062e 0x22cc11d8e27055a)))) (q (q (w 0x328c44448418232 0x1c9c6ad81a904aa 0x261458b884100a6 0xfcc18985ff0c0a) (w 0x1a1c45e81190b2e 0x1b92420c8b30606 0x2ab43ae84e712d2 0x2334181831312aa)) (q (w 0x7143e084570b2e 0x58c0b088010352 0x76c15888410b56 0xdc33a88b30606) (w 0x75d919a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(4,163),(5,119860593524869),(7,7707939642804406692979977426542714),(8,119860593524871),(9,14020088513048997437500),(10,119860593524883),(11,9798992004),(19,567635518703615654761033194116099912826885),(27,9371905348535132864565),(28,8560307180278673342613),(39,13825794191),(51,1121495822816559236),(74,101167217918125),(78,544759511306622050728527675525),(81,4138077076589425978151056727736452),(89,122607224619151),(101,129660319644891343849947155),(106,12081062043),(107,968373436022988947),(122,46525130010744942251767831227258896409),(151,9076811514592211124359),(158,14362542231),(159,572013783833624614),(160,963869838073323654),(183,9224371956933029240979),(210,3468267136524231065622),(229,51510160965148391581751650419803832326),(230,51509734987502575367690101888523583492),(231,3800466176181677662233),(232,26643054691),(234,1010265461440143035058579062816),(235,117110136397977),(236,227057674862689),(240,1315079681447624741),(241,1315075283132653572),(242,1315111018065862660),(245,1008923426667438233),(251,810742502202318980),(260,262474118076930293647676858374),(265,105014636109975),(266,126455515512999),(267,126455112851590),(268,126455716831366),(276,9187550532977523703905),(288,37480611401557445557133340),(290,3210116313280722411545),(292,1139537711465832610),(293,10939588632),(295,15790975927630359339028),(296,572013783833550889),(297,102266259734690),(298,3800466176181677588502),(301,92915846799445),(302,1013428127954018461),(304,11363685274753373192237),(305,32947139568993738032529436),(306,124257968726189),(308,66800826099900788803485832),(310,7637744766371566289032),(313,138554371514557),(317,202315508604967),(319,29319919527918515348176916),(322,14093884496541143916583),(324,70126183868677649702387846),(327,1035944471051493460),(328,102266662445202),(341,7527068804979180544132),(351,1144052860663316666),(361,5071211535724672348083226605428901),(362,1144005023517802548),(364,75263749797780331957649573),(370,15237506057473788264511),(389,93998483759847569669636122),(391,66498963579883003948712076),(393,136904768676024),(394,1108009767241474203),(404,32038784983802034472189980),(417,210015244501051),(422,140200551743650),(435,9408947487359716991154),(436,2804229396311381688324),(437,188022797295683),(439,3911169165218134999084),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,17047683159),(447,1459208065542299652),(448,1459212463857246212),(457,954875284611965060),(468,12027664488512367419398),(469,262474119257666047147497807878),(470,12027736550504854511622),(478,999917328669024391),(479,9076838540037728886919),(481,1396172512689463321),(482,1035941177416278150),(483,1035945575865442438),(485,89463204195910830438817830),(488,29319919505397767626555414),(501,15053020595190753755202),(503,923326993851793540),(505,136905708339353),(506,932334193106534532),(508,12987079838376689066057),(509,31133234447846166000902212),(510,70125261608051102956265608),(511,65894242622850078675615876),(513,1585320401457225760),(516,15385147574503101579341),(517,1076480171736342663),(529,2576175536713918129828537909510185),(531,572004986734059568),(533,1121531560635859113),(534,128452427041132916653998094),(538,70125556755946384825417860),(541,4612149942521160179785),(563,123159329702032),(564,1071984270166769830),(576,1040471),(593,3468379739159299039239),(595,1062184593451192374615928389652),(599,122060220711062),(602,1013428127551529110),(604,31133418946815949248544841),(605,17614360255194815450199068847160803372),(606,7268791877096472420489),(607,126035128804232467466305562),(611,76775866352537745550262422),(626,1585320400316006429),(632,1117016417478754461),(643,1135030266232471708),(645,6198795139233184546856),(657,188022595969049),(683,16913375373),(697,3800421132487279058966),(699,31133418946813199529541654),(700,1544788003401547784),(701,6789122479188067024919),(704,9298280508973974233212),(706,108314043293829),(718,7464738912279246918664763927240721),(722,210023767433310),(723,572025879065714729),(724,38388006954235494054682697),(725,959367886237016214),(726,139654017630414),(730,65804250032556289356926093745115840553),(731,4686035998007800537108),(733,92914571714612),(735,138554371571884),(742,14093884496543895789647),(743,572024229797994543),(744,311994441502579288907440308268),(749,16040902799),(750,139654017433774),(751,139654017376430),(753,3449175),(766,67),(791,1720444884026613847),(792,1585320401322639377),(793,9335160511064878760114),(795,1148555905367113890),(796,99517748977817),(802,37783433354946639397535773),(809,1585320401322582033),(813,572025879065714726),(814,1148549311787319474),(815,1116978477884252253),(818,1135034664614502596),(823,68312426258419626032734356),(828,905323042246508680),(829,1144000075715584033),(830,1787965337157812228),(831,4612100396326377136148),(832,124824616366432827151122451),(833,1823994134176776196),(834,1842008532686258180),(835,136904701313193),(836,1751958533056086060),(837,554659404659050867546205044872),(838,1544788003401547844),(839,3800452665382795550742),(840,2548009),(841,3547445),(842,24181209932196912868540424),(843,3350797),(844,3481873),(845,990909025943101573),(846,14352044320389790793794),(847,1612345298024710185),(850,2892057),(852,3514649),(853,3547417),(855,3350811),(856,3514653),(857,3547421),(858,1387177408263856148),(859,3547423),(861,3252517),(863,1396172515172589609),(864,252559716987521837668862312452),(867,2892073),(868,3481897),(870,3547433),(871,14499618272979467206722),(872,14942340130748496445506),(873,1783483730447679532),(874,124825649582289029129879566),(875,1819512527466643500),(876,1842030525603495980),(879,120960574455941),(880,562996686222671901),(883,13209264933140576059430),(884,8523538517),(886,1144051210187161672),(889,3137895),(890,4686036005155095838768),(891,14130777969297078075414),(892,76169742915970285777748092),(893,3350845),(894,5111741692610174654446930568216741),(895,3252549),(897,3252551),(899,756685010740740136),(900,3318087),(901,1472713363241877508),(904,3023177),(905,3800466180030908145689),(906,2941257),(908,129661352860747545828704270),(909,124826092304153396034289690),(910,14610298737421724516418),(911,1585320401323032655),(912,1121523315238314152),(913,1720444885033271375),(914,1134987379439861884),(915,1143994578694602878),(917,15385147558010427047996),(918,2150190453584585897409895756611588),(920,29319919527889374464344072),(922,572025878662783005),(924,12544222866021097578525),(926,12987070831177568067609),(928,963850593599782998),(929,1261061224729354257),(930,2150173130585465956269840052797468),(932,959382182505422981),(937,3579060196456140087321),(938,1008886589873487968),(940,810728206269186100),(941,29319919527918515213860884),(942,76774648601682413146325045),(944,3449191),(945,3481959),(948,4612122915425703338009),(949,911161349673136999998436245570),(951,37782953658532082641051652),(952,89767428002753391838396436),(955,3023157),(956,3481969),(957,51177427936563469212387987540404125700),(959,3023129),(960,1860053722890649650),(961,51177427936563469212387985891740778502),(962,136354073264332),(963,69824827531317),(964,7896021699202881994838),(965,210560637878294),(966,959367887847760019),(968,209464347951152),(969,983027757818548728225922727940),(974,4686036011752367030332),(975,1035926878865449012),(982,66498779207020608142491780),(985,32039670540121858879045636),(997,1040449724912705683),(998,1477234008990973960),(1005,38387896242240905932324934),(1009,1108003719926767639),(1010,1108003719926767687),(1014,27808430103891370167156756),(1021,572013783833829449),(1025,210015244632123),(1026,1052286514151670351336936407106),(1027,1711436586065559629),(1028,3579051193653321211912),(1029,14021056788617746817097),(1030,1878069769794920477),(1031,14942245541958624911366),(1032,29319845686892426971840520),(1033,4686022494356415152160),(1036,63140905975325053363014234425057034286),(1037,136351925542928),(1038,1121518367436087446),(1040,4686036001307006566432),(1041,76775866388575340004491462),(1042,3579082721602243395592),(1043,1400689310013571110),(1045,136903627546793),(1046,1787965337627713540),(1063,6789122479188201316487),(1068,1720444883154198590),(1070,15053020599039849799746),(1072,138003139313814),(1074,10330361346456203501573),(1076,1585320401255964704),(1077,1720545490481430553),(1079,136349240836228),(1080,38387453493361538668937248),(1081,4685909893919564873760),(1083,170428463259667),(1089,117107921231941),(1097,1400689311490039870),(1104,262463237744553761984097738756),(1110,12618144956902162350105),(1115,17614096554156082120614521895129235460),(1120,1612356293946564646),(1122,1387177408666705956),(1124,1531292598890307652),(1128,12581143382363686453321),(1129,3547447),(1130,1585336894333091872),(1131,309514329740841444447195701270),(1132,4482939948641380811305779930579031),(1133,1720444885033271358),(1134,210015244755038),(1135,1540282755446382614),(1136,114860497212369227316109380),(1137,1720444882952806462),(1138,28412966809682178847457300),(1139,10330568516987066195975),(1140,436896997308571656),(1141,84627943648308485461057558),(1142,1540284404713701401),(1143,1387155418501259289),(1144,959370086871089305),(1145,99516339658888),(1146,1148544913002610895),(1147,3383639),(1148,28412966854740718129430536),(1149,1481735960290443286),(1150,3383607),(1151,2547993),(1152,154485544861718),(1153,2287634973514098982932),(1154,7859159753297432559769),(1155,210015244755041),(1156,3416445),(1157,3121505),(1158,37783433354953239219109920),(1159,154484739457046),(1160,10330613578271906013204),(1161,11474446831480069406758),(1162,436896998315434009),(1163,3468379716618840866835),(1164,1589840493758890006),(1165,756690505815097377),(1166,1265563178176503830),(1167,572017632325853266),(1168,170430141284405),(1169,7895967656007152246870),(1170,1148539965200285846),(1171,15385147558008749203476),(1172,3383679),(1173,3137917),(1174,572025878327517244),(1175,1396172512890789910),(1176,968391031363379333),(1177,3121521),(1178,4612235518062315143248),(1179,11363464594523139842073),(1180,138555176222816),(1181,16711123040),(1182,64078713818876617915957276),(1183,990909030104211609),(1184,31133234447846165530746900),(1185,16711139452),(1186,12416393256),(1187,1108007568553975958),(1188,3137889),(1189,38387896242242555669512224),(1190,1135017618358567045),(1191,64987179143083960426365063),(1192,16980574334),(1193,16644030588),(1194,1032316),(1195,13245226163519336554518),(1196,2548021),(1197,3416405),(1198,262474421489161483201370275844),(1199,1062973770363863209),(1200,124830151204862002941583385),(1201,29319919527919614859722784),(1202,74357498236005668642955430),(1203,3514721),(1204,15827743316089871400992),(1205,1878030185027371028),(1206,4686036001307006148633),(1207,12415467544),(1208,26296830039966268799524884),(1209,115465033918161135642271766),(1210,7933005284632488460420),(1211,626467786062406228929219469465),(1212,999917328266346631),(1213,689132662241525788),(1214,1112492474403037332),(1215,210015244755047),(1216,959379434061930644),(1217,1387155418031357977),(1218,136905774579798),(1219,7379386762146062336052),(1220,4686036004056188305456),(1221,3023207),(1222,1116976830227316788),(1223,11437445244293854076953),(1224,70427788251386837885952148),(1225,262470492037476332793191841836),(1226,120960574963913),(1227,103915996545052),(1228,959370087072440467),(1229,120960709206164),(1230,38388006895683750760939552),(1231,1139528917520195737),(1232,13023730101353877544980),(1233,1044947826982305928),(1234,3416373),(1235,1711436586065240109),(1236,4612068869479248314397),(1237,210474592351280099663320088581),(1238,12101424440460393652241),(1239,29319845709414273399390228),(1240,959379434061930643),(1241,3514709),(1242,9297843613625530097688),(1243,1860056472005361702),(1244,3383655),(1245,314466089898014508338383159316),(1246,7416419867934143488133),(1247,4685968442363652587568),(1248,10330559500991047294984),(1249,623993417214851918167220232325),(1250,703187724824897537175839735820),(1251,3449161),(1252,8322211925),(1253,3121461),(1254,37783433305389451108917273),(1255,1391681012522254396),(1256,37783433282875301464145940),(1257,14020097521897922011165),(1258,1860056472005361705),(1259,117112082866324),(1260,2892105),(1261,1121531562716209305),(1262,828750302635261961),(1263,106389051217826614903808017),(1264,7416419867933875028113),(1265,118211795386501),(1266,3121463),(1267,9187433421792139976873),(1268,3210102802481169088534),(1269,136903425769556),(1270,6789122481387425824901),(1271,2213847997219260776468),(1272,1044959372659728548),(1273,1932061834005872648),(1274,37783433305389451108974621),(1275,29319919473868721944264712),(1276,3137847),(1277,103915996954786),(1278,1387154318989631508),(1279,4686022485557972975654),(1280,14094924830806597419046),(1281,9408956492909435797708),(1282,3394583749617892139028),(1283,95668719894569),(1284,1135034664614461636),(1285,1711491561848275004),(1286,1661854653530554376),(1287,1661854653530554404),(1288,1878069772278267964),(1289,1589839396126556220),(1290,37783433305410893599178784),(1291,2892087),(1292,11363433067675876753413),(1293,9298203972522273767557),(1294,169328817643556),(1295,11990861078954968186946),(1296,12618144956902162350131),(1297,2793801),(1298,1585336894332993561),(1299,1139538264241840329),(1300,170428463489062),(1301,1477220814515544081),(1302,38387896215219308503482400),(1303,210015244632161),(1304,74357498236005667501834374),(1305,74357719601440902301991080),(1306,990910129816969369),(1307,1724931989905834064),(1308,572025878663102544),(1309,572024229193990182),(1310,3514711),(1311,3468379744108309430294),(1312,16979255381),(1313,15385147558008749203492),(1314,37782916796576829731733536),(1315,139654620438613),(1316,37783433354950489835978772),(1317,1585320401322975264),(1318,37783433305411993916112928),(1319,1544788004811014176),(1320,122408425186410819356295234),(1321,828761849185075333),(1322,3210012724991264759828),(1323,139654687866976),(1324,118211795820692),(1325,33551491928950896100589612),(1326,75264709141079201391853694),(1327,572025878662783014),(1328,193520556818449),(1329,4612068857384486019092),(1330,574472488588427835350440443989),(1331,9372080965826292457557),(1332,1261090910939324436),(1333,463918595072901145),(1336,12101501001654193168409),(1337,170432825442329),(1338,12617996332616364138518),(1339,1711436585126035539),(1340,1044959372122824868),(1341,4058720597062371901472),(1342,1589814653826416708),(1343,11363577184513824161817),(1344,9371513496330056687701),(1345,3481929),(1346,8560226109437798293637),(1347,572010484694687769),(1348,109960827248721),(1349,66497856775238581711151237),(1350,29319845686869884097691656),(1351,80273342496840),(1352,1396172513494769689),(1353,170427859386390),(1354,1720444882952634419),(1355,2287567419519688425480),(1356,7674777890300112208007),(1357,12544222866021097775172),(1358,14508622639543973983731720),(1359,27808430166941764950343700),(1361,170427658059801),(1362,227052506890265),(1363,117112082432093),(1364,117112081981461),(1365,900818888030822452),(1366,139652338819167),(1367,1878069772278399068),(1368,1044959372659425413),(1369,118211795779732),(1370,38388006841633956014825492),(1371,10920801280799883444249),(1372,1261023840260243464),(1373,12544348967910376710164),(1374,12544348967910376710169),(1375,1477220814649696264),(1376,1720444884832018526),(1377,10330613577174004998166),(1379,136904701427878),(1380,66497856833787026402869393),(1381,631419243840446821342454792354),(1382,1535771458297954312),(1383,9076811512392852299974),(1384,1108009218089869510),(1385,486428896494166033),(1386,3468402264857574031380),(1388,38388006841633956014825497),(1389,103915527094429),(1390,129757540024389),(1391,1134986279256465449),(1392,75264155684696749931561094),(1393,75263491430763963557814420),(1395,1139527817807437981),(1396,828754151395762311),(1397,6789217068524942598277),(1398,69827377684565),(1399,1612356293946564678),(1400,7933059319581075726472),(1401,9076870067985173766183),(1402,828750302635278469),(1403,106397573627091220791820296),(1404,16711999672),(1405,9334881263145278742681),(1406,841874186793285181288087199826),(1407,846777897163235461),(1408,124257968619629),(1409,1035945576267300947),(1410,9076843046387410083975),(1411,959382182505652377),(1412,1022420481855627428),(1413,1477220814515675153),(1414,1022418282630906004),(1415,968391031027835033),(1416,1121531560367423653),(1417,1143993478645424169),(1418,8560329696077853819015),(1419,14362534021),(1420,1657394489109307440),(1421,6494006103054195196039),(1422,959382179284066437),(1423,38388006954230544641368081),(1424,1720444885033402430),(1425,1148536116574019785),(1426,138004548583588),(1427,17614238560735380151456110419145769004),(1428,1144034165945630846),(1429,196821105041475),(1430,1585320400853245984),(1431,202317320953929),(1432,10330505466592283009046),(1433,170428463464473),(1434,12987070831176964505632),(1435,208915598762076),(1436,1711436584052031547),(1437,1711436584052023325),(1438,1720444884831576111),(1439,1040453574143393993),(1440,170427591024662),(1441,130857387614409),(1442,990910129817288852),(1443,12101501004952929615880),(1444,7268863942938726662278),(1445,10330505466592283009044),(1446,990910129816248341),(1447,1040449725718405270),(1448,76170185763930494244798588),(1449,1265537886321950728),(1450,8117535783463230546077),(1451,118203875909655),(1452,9298280545260207153348),(1453,76170591758968490734878868),(1454,65894390187793823386845316),(1455,1589788262325731336),(1456,136904701452472),(1457,29319919527915765965029384),(1458,117111478722707),(1459,9076798001594171441302),(1460,12101424440460393652249),(1461,24181209923189713613799432),(1462,1333122117302255624),(1463,1040453574143418569),(1464,170982581968993),(1465,572025878662660121),(1466,1144052852139499615),(1467,12987070831176628936736),(1468,119688342092277903713206338),(1469,11474018942780788867080),(1470,12987070831177568526368),(1471,9298280533715335061700),(1472,9076798001593969721415),(1473,29319919473846178935914504),(1474,29319919442325929816432660),(1476,12987070831176427577376),(1477,240188780329932554224498057238),(1478,7859209291242790887558),(1479,13614134027244725207072),(1482,1044949476249747589),(1483,959382182505652371),(1484,29319919527918515347783700),(1485,7564070402610823307400),(1486,8523395679379461947524),(1487,38387896273767753061204000),(1488,1720444885033402462),(1489,66498484090639526938181777),(1491,76775608134141813517041800),(1492,76774168810668620150808601),(1493,421967749342159459622477478531062644752388),(1494,64987400661665223802036359),(1495,1585320400517718048),(1496,871574170705340008386020433945),(1497,140202431144134),(1499,1076486768202145926),(1500,119859250946199),(1501,1585320401457348681),(1502,7010609525906457469073),(1503,515044718053547161499015979150),(1504,4686036004056188289104),(1505,7416419879479216906373),(1506,1139534415078654100),(1508,1035941177416278153),(1509,487803992264968770081652883496),(1510,15975623494759893843988),(1511,14056855885013754445856),(1512,1540298698834763798),(1513,29319919527919614859411478),(1514,38388006895683748747452445),(1515,37782510954696409440813088),(1516,6789217058628868120709),(1517,6789122481387425898629),(1518,1657384043010195473),(1519,63778253305456582278062212),(1520,136905708085432),(1521,255044968012293734397047472150),(1522,124255820685381),(1523,609136020496080754009288392838),(1524,9187514494832574906515),(1525,1612345298024783945),(1526,1720444883556876350),(1527,4058720595962860273696),(1528,7932928701997742432391),(1529,135803176296581),(1530,828750302635262087),(1532,9150490364358582894632),(1533,37178048044889095121666070),(1534,309514329740872988338164072470),(1535,135805256892580),(1536,1139527816062607517),(1537,129757943226532),(1538,136905037242564),(1539,136904701411437),(1540,13577925161558420881477),(1541,1108003720128938134),(1542,120960574890132),(1543,12618036868861838041110),(1544,136905171460193),(1545,1720444882952806479),(1546,465523892125557326400555437718122614956036),(1548,1844890602695607746582),(1549,120960709206212),(1550,572004986734059528),(1551,29319919527921814218211350),(1552,4612122917624860639254),(1553,4612122909927339950112),(1554,1126035162276708530),(1555,169328817643540),(1556,120960574963845),(1558,4686035998004109066262),(1559,6789163015433608175749),(1560,12986944727638283100185),(1561,10330568523584135995417),(1562,12544222866020157857817),(1563,1585320401323089945),(1564,945861452287701431453890625588),(1565,3579082729299630071830),(1566,436899747228958749),(1567,990909029500035205),(1568,9408884439714182586569),(1569,981873239855931538),(1570,1040449725517054102),(1571,8560239617486827618436),(1572,75264118773201901591314632),(1573,103366241099924),(1574,1787953244006555652),(1575,66497856775238581711192197),(1576,1108003719927685270),(1577,123314344747336099095494722),(1579,9187325324955051303060),(1580,1121499673456427156),(1581,170432825565209),(1582,117112082899092),(1583,1585320401457348633),(1584,1878068121400131637),(1585,238052790673433),(1586,1013427027905642644),(1587,1121518367436087431),(1589,1108007568553951367),(1590,9076816017641746686098),(1591,628947897455209185317934907527),(1592,1121523315238027399),(1593,9297920205609078169724),(1594,1108003719927357575),(1595,10330505461644010897425),(1596,1950106469554921480),(1597,990910129817165977),(1598,8560081976655523029127),(1599,1139528917520589001),(1600,84122707067016),(1601,8302025724603659403412),(1602,8560329692229227577479),(1603,138003609215111),(1604,990909029500231833),(1605,120960574455955),(1606,574459795051856895719146324103),(1607,9187523500931043066009),(1608,117111478452371),(1609,127006747730084),(1610,1044952225498603718),(1611,170434436784178),(1612,138554371571901),(1613,1108007568822427783),(1615,120960709206217),(1616,1108007568822427798),(1617,117111478493331),(1618,7416419867933875028103),(1619,1139534415078768836),(1620,7859141737249454194841),(1621,1144037465621381325),(1623,9187383865151929393302),(1624,8707881124070914588813),(1625,7859249834636969386117),(1626,12618969113984703447062),(1629,93098061391700600899706884),(1630,9408911461862038323398),(1631,314468809833471633322033012780),(1633,38388006954232195318513696),(1634,262463237744544753136515039236),(1635,15089819494550180372486),(1636,15385147560759206117436),(1638,1013429776953188487),(1639,1860038328989499417),(1640,1261055727976554521),(1641,14020088513049064284205),(1642,1585320401457192977),(1643,15385147558008279416877),(1644,139100301221913),(1645,10330613552982870097937),(1646,950360688592978068),(1647,188022998622293),(1648,1044952225699930276),(1649,85771571437601),(1650,136903627571369),(1652,3800466176182080241686),(1653,1860047126156558374),(1654,572025878663045200),(1655,1720497661725851751),(1656,14093884498193163231319),(1657,10920936384940078211079),(1658,14093884498193632993367),(1659,12544348973408069525524),(1660,12987070831177568526409),(1662,990909030104375444),(1663,1932097572630618137),(1664,1130524467044843668),(1665,4612122914324513988628),(1666,136905707946153),(1668,623989487689469876100127727749),(1669,1013427028240867476),(1670,1860038328989302806),(1672,103374595022298938863853593),(1673,10330568534579856220180),(1674,1540282755445891091),(1675,9371914347487110922366),(1677,1148538315932745878),(1678,462804790350056340991316879557594156417028),(1679,170430141087763),(1680,89471283784231328468238340),(1681,7932928713543084351635),(1682,1013411081496985736),(1683,226506778181712),(1684,122060220457095),(1685,122060220211335),(1686,2576128491667288936085707345477676),(1687,1022438075987951764),(1688,1116979029519540358),(1689,13208332681418627137543),(1690,9187383869000824160409),(1691,9298059812248247607377),(1692,2150158272886700134584118252052486),(1693,38387453493361538199175216),(1694,1657385142522028080),(1695,6789163015433339715719),(1696,136905774579814),(1697,28412966665566990771601428),(1699,3023159),(1700,15976740414958627766294),(1701,170437120811061),(1702,905323041642455173),(1703,119687567288493311217205314),(1704,1067476821644779680),(1705,130302598054029),(1706,262470492295739760873408970758),(1707,1396163717401845785),(1708,9076870068535266394247),(1709,828750302635253896),(1710,1396172513494868009),(1711,1720444885033345086),(1712,1010265462141159845005571407904),(1713,1860043275113930777),(1714,1333122117772058632),(1716,4686036005155297165360),(1717,136903627710648),(1718,1720444885033345121),(1719,37782953658532082238308398),(1721,8301994201055266668677),(1722,12101528030949210136644),(1723,123615875086324775648419849),(1724,1860038328989302809),(1725,119988322751631005075972102),(1726,8707908162161353261224),(1727,188022797295635),(1728,16711999641),(1729,492749102924242514252317917318),(1730,1319612968828518444),(1731,1711436585126027349),(1732,1112492474403037348),(1733,10920801280799883427865),(1734,40878426356972696075192227474720342164),(1735,6936682918229545033761),(1736,11363757328498919055401),(1737,517249969098023311461261407400700556984364),(1738,139100301754455),(1739,1720444885033345118),(1740,202317522141229),(1741,62871559003799853940744334),(1742,1657368647565705263),(1743,227055460081702),(1745,905332389907071057),(1746,1585388571379499040),(1747,14647097636781151133702),(1748,10330568516986596392967),(1749,1333088032106160145),(1750,10330361342607443001351),(1751,9076843046387410583591),(1752,17614360255194815450199064448174727207),(1753,1783483730447704105),(1754,119688268305299409180672066),(1755,1711436585126035507),(1756,846776246755074196),(1757,11363433064927097757716),(1758,1612349146650951721),(1759,76473118397796776538341508),(1760,911234490275600572310266429481),(1761,88520954478620),(1762,262470492037476332793527386156),(1763,1035947774888738918),(1764,8486285993161497190537),(1765,12986944728738600452113),(1766,59243416400319521383055493),(1768,1589797059492610056),(1769,8264952076524132671509),(1772,71637415024765417651994760),(1773,1657381293090275375),(1774,193522570108945),(1775,15089819494548301324294),(1776,32039854985043498058162180),(1777,1720444884831682607),(1778,18135842811238431282331656),(1779,1116978479696093205),(1781,9371648634557662142485),(1782,1544804498089426982),(1784,963883583378350223),(1785,436899747228958745),(1786,309514329408786528776199782420),(1787,262463237744567271133242507268),(1788,136904633729126),(1789,16644841598),(1790,16644841596),(1791,76170886942901916948562052),(1792,196819494387759),(1793,12654826762671814287367),(1794,65894131933376791251583111),(1795,10330505457795518857223),(1796,70126184003803232857030790),(1797,136904700387367),(1798,77077839584549018143350918),(1799,1391629878721429524),(1800,170435509895190),(1801,2576140874392338474293128824471596),(1802,2535563671855448907461402672087084),(1803,16912449632),(1804,3457034754751937715054166334824410208079593478),(1805,1391626030229389320),(1806,9150287675434296074322),(1807,436899747228983325),(1808,240188780772708477728842743825),(1809,1044959371854258309),(1810,74357498236005667501695111),(1811,8560127020898335375496),(1812,2072702),(1813,8560329698826633158809),(1814,4685936917165052960809),(1815,1022576859608056048776135254020),(1816,5132024102214232180264296217116804),(1817,5132024102214232180264296217116807),(1818,12101501001654193168391),(1819,122608030015634),(1820,628938221288788741240998477897),(1821,9335164991572211376281),(1822,16020111946448387969302548),(1823,26296092093637178211598355),(1824,1589788262325731348),(1825,436896997979660308),(1826,1044959373129588869),(1827,16980574304),(1828,262472608100405034158728986628),(1829,66498779238544706290983045),(1830,127007888842916),(1831,67405252188283597323616392),(1832,1139547059999383758),(1834,65894242622850079749456006),(1835,14905446626656480772125),(1836,436896997510029337),(1838,1265564827779670048),(1839,252559717614711136174987067396),(1840,119861063303365),(1841,123160269340877),(1842,69825901289545),(1843,1540282755714834454),(1844,1396185707030372393),(1845,609136323133350497794323972231),(1846,120960574849045),(1847,1144051206965936152),(1848,139102919499972),(1849,1860043277261791273),(1850,10330613578272711319569),(1851,1117002668414541833),(1853,463918595072925721),(1854,463918595274252313),(1855,6641530511650326749316),(1856,8486204919017993150497),(1857,8560221605838170685575),(1858,10920688686960707051525),(1859,990909029164490905),(1860,129756533653668),(1861,1010265461440143036156815343645),(1862,1720444883556851799),(1863,959381083329470617),(1864,99143871076905710380458054),(1865,15089733919008555704326),(1866,7859249834636969582728),(1867,1017930627264356516),(1868,70125815064415409186078873),(1869,1044949476249731207),(1870,3468379728164182761491),(1871,12618036868861837647879),(1872,8264902537481343279200),(1873,9298167940976408625307),(1874,1108007568553976006),(1875,102770058275970783923052564),(1876,10330559516384881221654),(1877,37783433305411991298637853),(1878,12986944727638283509792),(1880,65969227100266819955268136196873854997),(1881,1135042911354323140),(1883,9076811512392852299977),(1884,8781690632659889864870),(1885,13023815693936053395461),(1886,4612122915423555657753),(1887,1261025489527685125),(1888,56630687506439),(1889,6641516992599805034512),(1890,8302016735000147902669),(1891,122060220711091),(1893,572013784035156041),(1894,1121523315976470692),(1895,4612240021110173220910),(1896,4685968447310246879273),(1897,1135037412521058476),(1898,1612349146650976263),(1899,1531274456545263635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2592513,get4 s2592513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2592513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c4229813317c5 0x1f044448985155a 0x22404786250626 0x1a1c45e875d0462) (w 0xdc33a88b30606 0x36471e4231919a 0x145422283d08d0f 0x81c487814e8ebb)) (q (w 0x1a4c50e420780be 0x1a1e34384989083 0x243418e8e011add 0x17cc2fb8a431372) (w 0x15245e9874d0e96 0x1a1a50ecce91842 0x4941588a1d09a2 0x18644c28d41155a))) (q (q (w 0x1f840d788750c06 0x3afc68a8e5e8d0f 0x49443a8ccf1af2 0xe7c35588f70fc2) (w 0x15341e887570e96 0x86c092851904aa 0x21d622887e1035e 0x222443a8ce5114d)) (q (w 0x19d445986870856 0x38a446781db05fe 0xb541188037119a 0x10dc73040379132) (w 0x11dc5ce84b30982 0x10f425642318c3e 0x2db216ac61f0afa 0x3894518442b80de)))) (q (q (q (w 0x140427a800a887b 0x187c1dd8ace8afb 0x33406881848d0f 0x39c19282cc81a3) (w 0x634262817690eb 0x29b623d8b96943b 0x191a537c31d1989 0x342a550c3270b66)) (q (w 0x15647664ac5820e 0xe261c48748959f 0x32623a4c4fb0aa5 0x95c1664ad7866a) (w 0x350452e4ae584b2 0x2be445d4a5d8ab2 0x2e1e09b84b296db 0x2e461f683f70a11))) (q (q (w 0x2e7a5c9c5951929 0xebc0054b9797f6 0x33452c4b5d96ba 0x2ed61c68c64974b) (w 0x2761f884fd0139 0x2d227ec10302b9 0x172470a4bc7852e 0x214e338885297c7)) (q (w 0x8046f688271969 0x2fee57c884a97ef 0x1b9a60bc005022d 0x270a373c8d30ec2) (w 0x7bc2b18565082a 0x1d2c4948c389387 0x18a426f85451857 0xfe262ac45110a6))))) (q (q (q (q (w 0x319642986291856 0x31a642986291855 0x27662a389d91359 0x1c5653887150ae9) (w 0x152a64acd6b1085 0x1ec427384571856 0x6a40de81c50fd2 0x3882615c8530c52)) (q (w 0x21143f484df08da 0x36454780fb01ee 0x2bd40af8ec300f2 0x372a64ec84302c6) (w 0x6b44bd4cad88ae 0x32e628b8ad4996f 0x31405f83830555 0x110c02a804d07c2))) (q (q (w 0x41c085854b151e 0x36465c8845196e 0x1ec47618d5b02ca 0x327408c8c69195a) (w 0x325442385171856 0x3032155c8531086 0x137c273884512f6 0x214c42182ab09a2)) (q (w 0x1ec62218b928557 0x37ca547cc690a8a 0x15125c9c46d09be 0x35243c74a139426) (w 0xadc6624c2b8f36 0x32763358850992b 0x32d24d0c9a11495 0x2fdc42588ad1c16)))) (q (q (q (w 0x30e2656c12b0a2e 0x214c3148a3d0f4e 0x3646d44cb58a2e 0x138c60984990756) (w 0x234c54787a909a2 0x21142358473072a 0x237c25288ad195a 0x212c4b086a1196a)) (q (w 0x21341e4862317ee 0x145c17f882910a6 0x1f240958c9d10aa 0x30521d5c8510602) (w 0x2da46898cb50046 0x1a8438684e309aa 0x25846328451183a 0x214c426883f0c46))) (q (q (w 0x1bc64e88550a2e 0xc043e48e7d1096 0x210c42882ff1052 0xd1c19443ab8756) (w 0x51417643298682 0x2df410085b30652 0x234c425863f0c86 0x1e84390890918d2)) (q (w 0x315461c88430f52 0x214c314884d01d2 0xc043e482ff1052 0xeac4238c9d10aa) (w 0x11445b1432990a2 0x2964421806f0c47 0xca44228ab306f2 0x1f2417f882901b2)))))) (q (q (q (q (q (w 0x21441d588470602 0x2a3c24588448653 0x36f42b883950bee 0x1c84425879f0402) (w 0x11444ad87611086 0x30e42a287a10f46 0x214c314832918d2 0x327442a82ff1052)) (q (w 0xca642883ab108e 0x31d44b68c711095 0x266c61480ff0eb2 0x139c42287e908ee) (w 0x186442984d109be 0x90c2d78d7c8eb3 0x147c194484d926a 0x1f241d588470eb2))) (q (q (w 0x215417f88290602 0x1e8a194c851193a 0xeae32a87a90dce 0x35bc5e08d6b1555) (w 0xd0441f85110a36 0x214c31483ab068e 0x35ac5dd88428dcf 0x1b9e10086e718d2)) (q (w 0x21143f48a350f91 0x134426f84e70eb2 0x1f22373c8530dce 0x37b441382ab195a) (w 0x1b9c42385170b52 0x2154194885110a6 0x15ac3cf8201193a 0x21445fd8c9d10aa)))) (q (q (q (w 0x106424b42ab8652 0x21141c3895f1d66 0x211c2d485bb1086 0x1e7c30086030c32) (w 0x165c57c86251096 0x215442888530c76 0xaac4148329193a 0xca637b88da8557)) (q (w 0xca22d4c29f0bdd 0x21222ddc5170256 0xaae42882ab0cea 0xc5430984cd057d) (w 0xc560d8854e857f 0x33c25884c90c25 0x34c30940cf819a 0x126424d84c30462))) (q (q (w 0x156430f8477019e 0x130e720854e8463 0xf12266c0070461 0x2f1a373cbb31936) (w 0x17c33e44418882 0x331417546f780ca 0x26723acc5fb08e2 0x1864752479f8a3e)) (q (w 0xe1c3068b7e8f93 0x1f2428247e993ae 0x141620683f7085e 0x277a414ca5b0add) (w 0x2d74257483f88ae 0x12b41ca856e9087 0x160a422c46b0bee 0xed42ac858b0526))))) (q (q (q (q (w 0x211e2d685dd0c3e 0x32aa424c08517bd 0xdec54d484b87da 0xf5c02083ac90a3) (w 0x11142a243ad879e 0xd2443848538a36 0x26766aa848890ab 0x33f24efc3c11889)) (q (w 0x2c72547c47b01fe 0x42c34d4a9b8216 0xe5428689f68d37 0x264a4fbc4b30962) (w 0x3341b94aab8a26 0x1f263e48c67103a 0x305a58ec51f18bd 0x1bfc1c04b63801a))) (q (q (w 0x2f1e0dc8c7696fb 0x11dc61487c91335 0x2f7e2228bae8f93 0x3aaa069c0d30cb9) (w 0x27f439c465d8c52 0x256c3ab869301e2 0x40c04e47398e9a 0xe4a04ec1bf000e)) (q (w 0x2b3a01ac035082e 0x8b4117858307b2 0x8b630b85590b2a 0x314425983db1791) (w 0xf66658841e845f 0x27f62b28ab106e1 0x27f64fe81f5002d 0x159a319c47d0c65)))) (q (q (q (w 0x421c7c1f5071e 0x5a1b3c5d306ce 0x298a07ec0fd021e 0x228a370c6e101e2) (w 0xf62531c8951482 0x106c20e84170822 0x125c27a8b628837 0x30125e4c4790936)) (q (w 0x12fa20bc41d082e 0xfd220ec46f09b2 0x98a25fc0fb0216 0x162452e4263860e) (w 0xb7415e801694bb 0xd325fdc2e303ea 0x13545934c178012 0x2c9e20185490a9a))) (q (q (w 0x30e646d82871741 0x311627784f70f09 0x276a51dc2b11475 0x15ac52e4c558c32) (w 0x926004824894bb 0x38aa545c1bb1515 0x11f40974c5f8b32 0x11f623f8b86825f)) (q (w 0x141216ac3bb05a9 0xc9437045058862 0x98e2cf82628dc3 0x1d724bbcc5f12ed) (w 0xdac3c9475d872e 0x1e4e06e8e3e86d7 0x36325c3c12b1a85 0x3cc4d54c5f98a2))))))) (q (q (q (q (q (q (w 0x81e09382069357 0x2d23acc36d0eb1 0x2d606380bf0516 0x1b5a145c08f0cf1) (w 0x309a632c6d11bc6 0x2c00b4c6781e2 0x215628f885498d3 0x1e8c0a285e30949)) (q (w 0x145c2e18ac1173e 0x24de1928936828b 0x31c62c5838b0ac9 0xc1e184830705d1) (w 0x187c2ac858b12c9 0x25960848db88613 0x62a63bc4191411 0x3fc645418b8132))) (q (q (w 0x327617a8af89917 0x32ae03180ed0299 0x1592203c407100d 0x201e0f783911a5e) (w 0xa1e14082870ae9 0x3012656c53d1275 0x4cc2b94cb18832 0x13f604284fc996b)) (q (w 0x225a65bc5c30755 0x13ec61f4cb993ae 0x11e427789949983 0x15b62b689729997) (w 0x15ea673ccad1195 0x3e4392457b81b2 0x146ff4cfb8212 0x15644118a3107da)))) (q (q (q (w 0x341e28c8a3e9047 0x1704236891f12a9 0x22c445d88cb1822 0x145c5fb491f99ce) (w 0xe141fe4bf78256 0x342e33588ce87fb 0x255237cc0850df1 0x1d8c41d82011402)) (q (w 0x237c51e87a70e76 0x22c428c891f0266 0x3b2c44348df99ce 0x34ea500c8bb123f) (w 0x230c12d4ce78b82 0x31cc69248df91be 0xbdc46f88970f1a 0x343e46f889703d6))) (q (q (w 0x232c0af835d15c5 0x32e2571c8df112e 0x236424f4cb991be 0x14640aa8cb9070e) (w 0x22c446f889715c6 0x220c2a34155838e 0x23dc541874b135a 0x13444ec45478e76)) (q (w 0x11ac583893f06f2 0x221c69b8547094a 0x22c43df851902aa 0x225c0d481c7038a) (w 0x464687883b11be 0x1844575415595c6 0x2fd439245479536 0x2db2441cb651786))))) (q (q (q (q (w 0x24ec4aa85170ff6 0x55444188871196 0x1bf20aac8df112e 0x220e2ac8e4d070e) (w 0x23661c28dd90ac1 0x19f43428d4f1d15 0x4dc39249ad8006 0x13bc49f47258272)) (q (w 0x554452493f88f2 0x57c0b285470e4a 0x71c2a3c2f3021a 0x2d9437c49d99162) (w 0x32e6179810d02c2 0x2d6c04884c11a55 0x31ec5878477005e 0x7140de8ae3114a))) (q (q (w 0x5842a389d90a7a 0x276665c82f3021a 0xbdc3c68c7302c1 0x1c9217bc9d9021a) (w 0x5544528b0f0722 0x151c17b8157021a 0x2a6c0168cdc82ab 0x16044654157821a)) (q (w 0x11bc2388d5485ef 0x32922a3c4910916 0x183425945818272 0x2b7c6b249d98b0e) (w 0x1d5c57c86cd1176 0x34dc28681b70a9a 0x1be43ff8d2b0f7e 0x41467d805b00e2)))) (q (q (q (w 0xbdc41d815f02c6 0xbec6918cad1162 0x225c46f88a51196 0x170c5b642f782aa) (w 0x32b4458895510aa 0x34dc0d886f99196 0x1c945e18bd90f7e 0x32b417d88b105ee)) (q (w 0x225c46f88a51196 0x34dc37c42f782aa 0x7144658cad1162 0x232c17d82f70352) (w 0x229446582fb1ad6 0x5560aa889711be 0x54217bc06f0e61 0x2dda17dc14b1aee))) (q (q (w 0x145428783eb10ba 0x41c0b246f99ac2 0xc5622b83148e4b 0x15c2398c1c513c1) (w 0x2d1a2e3c5c703fa 0x22c6c149e1872e 0x1b1c6d54adf876e 0x2b8e63b85608d8f)) (q (w 0xb6624b82d919c1 0x17e42fd89570d3d 0x11b424449578ae6 0x17cc508448989be) (w 0x139c6184a118e9a 0x2db675f895c968f 0x138c2a284050c7d 0x49468a8b6c880b)))))) (q (q (q (q (q (w 0x23b628c81af11da 0x220a2d4c5b30b51 0x8c1b448838b16 0x2db603283d68047) (w 0x378a5bbc1271c0d 0x17a2618c993197e 0x316212cc64104b2 0x1ad2639c2bd01f2)) (q (w 0x27ec15546b581e2 0xcd619a82aa93f7 0x2d4263bc05707c9 0x14645c54b518202) (w 0x138444b4ca5835e 0x19542148c649973 0x304c65f442991b6 0x14d4501465591c6))) (q (q (w 0x280e07d801691b7 0x3252632c13913bd 0x237c44b4c958572 0x23f462d4ce1914a) (w 0x26043f44cfb8dba 0x44407f80169a1f 0x34662808eb29a27 0x340a69bc2ad0479)) (q (w 0x272c6694d0381de 0x2dc462d4cd39b22 0x39c707893696e3 0x22626a0c1230562) (w 0x80452f4d438902 0x1a8c2fd896a9a8b 0x35260778ea91bea 0x18d4299816f12e9)))) (q (q (q (w 0x358618e8c2682df 0x359662d89f911b9 0x13f40ae8079002d 0x18742998ca09acf) (w 0x35c62c080169943 0x5a5e1cbc31a46 0xbcc5e14d7797ea 0x2ace5a48ab29787)) (q (w 0x6126c1cca116b5 0x259250ec337143a 0x139c3f841f183e2 0x6b45eb496589be) (w 0xac1fa4bd79876 0x2b3c76985629877 0x36360fb85890ab2 0x277a6a8c53b1aa1))) (q (q (w 0x18ca21ec3c1087a 0x3ac45b42918522 0x178c51082c4916f 0x33d43d487a30d26) (w 0x28865118490858b 0x90c1c983ed0bb9 0xee2b08d7d0076 0x17042288c090f99)) (q (w 0x8a62c485590452 0x391450d83911961 0x35f21c9c5890ab2 0x1de41144a1b8b7e) (w 0x293c25442299506 0x29a63558a68949f 0x30fc604cc8b002d 0x368634286f89963))))) (q (q (q (q (w 0x1a526d4c2fb0df1 0x27dc08c8b8b0fca 0x373e22887e580de 0x127a652c1251949) (w 0x15f46144bcb9796 0x29045c988de9bab 0x375e48a87e09727 0x2b841498049174d)) (q (w 0x2b3a149c559158e 0x2b860ed8ac786f2 0xaac4538dd714ad 0x39bc57c4dd7993a) (w 0x290467b88de9bb3 0x375c0a18dd899ef 0x37a675181849baf 0x256c0a88d8f0921))) (q (q (w 0xf4c38b870f0d56 0x37fc0028a31072a 0xe41bc8035082a 0x76c4008acf0ac6) (w 0x23bc4c189370632 0x120c30b80ef00de 0x18ec10d82b11112 0x363e6ec85890ab2)) (q (w 0x17aa6ecc12311d5 0x30458987c108aa 0x103c56781f7005a 0x35f420b85af082a) (w 0x90c14682971436 0x1b8c3bc88230bbe 0x162452e85c11b1e 0x120c30b863b0ab2)))) (q (q (q (w 0x30610d82c11112 0x38c459480070521 0x9342eb8d7d0b72 0x38ca146c5590486) (w 0x177c2ee8a3107da 0x162452e828d0ab2 0x233c6eb84830c2e 0x306160821b0182)) (q (w 0x20f4146c2ff15f1 0x2fea060c0c10523 0x19c441183c101fa 0x86c2c482f50666) (w 0xaac6eb84830c2e 0xccc4f342978182 0x20f406082ab0906 0x8a43534297852e))) (q (q (w 0x20ac41e806f02a2 0x222406082ab1bae 0xa5c40081b51bd6 0x36043f086751166) (w 0x8b41068ba68183 0x29745f087210612 0x375c060858f076a 0x40417040c18c2e)) (q (w 0xdc7264229857a 0x399a116c0c11132 0x1c445b442978a1e 0x170473785af0bce) (w 0x162452e8af90ac6 0x114406080370ab2 0x19d4459822d1112 0xaaa116c29106f2)))))))) (q (q (q (q (q (q (q (w 0x8b456742918b0a 0x3052060c0c1006e 0xe7c254422d94ea 0x18ac5094135826a) (w 0x102c1f3441789aa 0x3262205c3e508d2 0x269c6c945858c92 0x17ae33a889a8baf)) (q (w 0x300a324c96f15f1 0x86c32447118b5e 0x20ae51c80c08c93 0x1e8417787e311b9) (w 0x5a3f1c3490dd6 0x19d43ea49e78272 0xa4a52ecd811427 0x156430b8a330bbe))) (q (q (w 0x325417642938b12 0x5a519c5fd05d2 0x279c5ce4a7597e2 0x2ace55982aa93cf) (w 0x29be2fe832314dd 0x279e4f381371739 0xccc6918aff1aed 0x2be60de88f3020a)) (q (w 0x147c1a481ad1459 0x2ca633580c0945b 0x2bb45944b698902 0x36325d3ca410fbe) (w 0xb542ee4bf18486 0x35f401d824308ee 0x18a449a85af0e22 0x1f4c1e4866b0182)))) (q (q (q (w 0x1564324845116d2 0x134460885c10b12 0x360433887df14ba 0x1c4617a83128077) (w 0x16245b487d30076 0x1624388403b9b02 0x137c42685de8e23 0x15643ef88230c52)) (q (w 0x185c33887d10b82 0x30442c48d810c92 0xdc22efc0c114ba 0x306c7228c8b087a) (w 0x1564324861708ee 0x19ac2ef48238b12 0x208c1e484510e22 0x1f145b487d30076))) (q (q (w 0xdc22efca5d1b02 0x10f416a8e61019e 0x11dc60d899b1c8a 0x16242ac86490c2e) (w 0x19ac41587de819f 0x33c3e884e10ce2 0x114401d85df0f86 0x2da43e987c514ba)) (q (w 0x3cc537403b9b02 0x36045d340cf81c6 0x177c39087d28bbf 0x360401d87cf0c92) (w 0x30141388d8c8bbf 0xbd41c38e4d0726 0x19c42ef87d116c2 0x19246c0803b0f9e))))) (q (q (q (q (w 0xe4e53c8ace8077 0xaaa2efcb051629 0x46448c464998ae 0x13ac0748a488e23) (w 0x11646668e548e43 0x2c141f247c588ba 0x2c1ff48238772 0x103403a846487ff)) (q (w 0x102a415c3df07ca 0x31a2205c04700a6 0x21c2426c0150022 0x327415548718b92) (w 0x16242ac839294bb 0xe5c47d89e08727 0x441ff48fb8a2a 0x143c26b8c1e8023))) (q (q (w 0x28cc2d98db687ff 0x17246b744d785d2 0x29e64ad854693c3 0x2b3e37886a90299) (w 0x13ce27984ff1099 0x147c1a489191449 0x318c3d44b158246 0xbac47f88ea96c3)) (q (w 0x1b4c662882d11ff 0x7da5b4c2b10bfa 0xe141c9840f150a 0xa4c1218a1b1afa) (w 0x2974160866b051a 0xa4e2ac858f0ce2 0x297222ec45d1099 0x163e01d81b51a82)))) (q (q (q (w 0x54424883cd0a9d 0xec35489b312ce 0xf363388293110e 0x1efc2c882ff1a6d) (w 0x16c037806b1076 0x19c414988870076 0x1ac563880880d7 0xf34372898303b6)) (q (w 0x6d42c7889709c2 0x297401d80e70ce2 0xde4603864480d7 0x13ac4d484910be6) (w 0x24dc37289b301ce 0xf3601d8a5d0562 0xf342c8c6751119 0x1ae338806b1272))) (q (q (w 0x23f43358c5b0181 0x19c449c89370dba 0xf3601d8a5d0562 0xf34338858f1149) (w 0xa343f2883a8c8b 0xec0da861708a2 0x163c149888708ee 0x1ac1e686450ce2)) (q (w 0x375409d8c5080d7 0x50c30b8007000a 0x2fc21e6c4770076 0xb5433585dd051a) (w 0xf342ac85891822 0x19c452e82c108ee 0x225c5438b288b1f 0x163c52e803b0ce2)))))) (q (q (q (q (q (w 0x2cd22c7c6710ffe 0x140400a45dd9c82 0x194a118c2311916 0x302322ccdb0d4a) (w 0x19ac52e803b16e2 0x21f22c7c06b0b1e 0xb223dfc2930cea 0x37fc1c981db19f6)) (q (w 0xbfc33589c30182 0x120c33882930562 0x156401d8a5d01de 0x2b841e940c18b12) (w 0x1a9c4d28a831306 0xf4e01d8a5d0d46 0x20d437286a91bb1 0x297401d87bf0182))) (q (q (w 0x48c1e988ea9013 0x37fc0028a31072a 0x20244c181db0726 0x19c430b883500de) (w 0xec3df84830526 0x3042c4855914ba 0x8c43aa40c18cea 0xf34146843d05aa)) (q (w 0x205444687f508ee 0x185c2ac85890cea 0x1ae035858f0182 0x229452e8b711651) (w 0xec33a889b0ce2 0x272c613403b80d6 0x11d40cd868080d7 0x25c40ef81cd06d6)))) (q (q (q (w 0x23dc2fe86d31d62 0x23f417581fb1aae 0x24da060c2b10256 0xea0cdc0e71c36) (w 0x27ba01dcb290902 0x98432042318356 0x364406042618646 0xbe415540c18562)) (q (w 0xa4e27d8c8a851b 0xb5662d83491125 0x1f121b5c5b1197d 0x332c4ca83e908f6) (w 0xe142c24393870e 0x7b45ff85631b12 0xf365f086010b36 0xab42218dcb0f71))) (q (q (w 0x1e9c63e83e712ce 0x2ab44838ae900aa 0x166c6578d5b002e 0x24f21e9c08f0c9e) (w 0xf9e10d808f192e 0x101414b83410975 0x1f440958d57115a 0x259c4e989a707ce)) (q (w 0x1e9c46989090bc6 0x145c3d487a10f46 0x223467a82b10b9e 0x223c448828f1116) (w 0x1fca1f3c6290bfa 0xbfc3e983d3037a 0x27d40ed8d34887b 0x1f4c1e9843d06c6))))) (q (q (q (q (w 0x35ac1588b7115da 0x18a417f8be117e6 0x2bb444d43d389be 0x19c467083e707a6) (w 0x19d401d82ff1ad6 0xbe41e643d38556 0x5142db42f987a6 0x51631484df08da)) (q (w 0x276c70480050869 0xec24d86031092 0xf3665183870b2a 0xf4e5208abb11bd) (w 0xaaa1f3c61915a1 0xbd415544358666 0x10f65b882aa85eb 0x3a4223aca371b2d))) (q (q (w 0x6bc41a44bb8b62 0x2fd438345858cea 0x246c479810515fe 0x6a433a883518e6) (w 0x1624199891a8b13 0x1eba199c675106a 0x40c0b2807d0362 0x16260d48675106a)) (q (w 0x3642c08ad51065 0x356c0b28119002e 0x150c417808b0e62 0x6a433a883508a2) (w 0x20f428f84748a87 0x6c43d785430cd6 0xaac37087e70b12 0x16143e3896f0666)))) (q (q (q (w 0x20d426f803b106e 0x208441e43338cea 0x137c01d88370cd6 0xcce1998675106a) (w 0x5922a1c9671659 0x11d408384510a16 0x1f1c4b787e70f5e 0x6bc0d681b10a3e)) (q (w 0x20d401d883709a2 0x20f419988310cea 0x2f2a285c1a90cd6 0x16163e3896f020e) (w 0x20cc7658d0f105d 0xec41b863b1336 0x6a40d785848b13 0x19d441a850b1916))) (q (q (w 0x20d448d83331062 0x139c409450b8cea 0x20dc2e188350fce 0x161641e86290076) (w 0x170c41a84d11025 0x20f4314803b106e 0x163e33a866b0a16 0x41c089843d0f8d)) (q (w 0x142c2c2858f0b12 0xccc418866b107a 0x3122199c675106a 0x28ba21ecb910982) (w 0x170c42a450b96c2 0x16267308c1a8b0b 0x2e7a2c7c5c30a15 0x6d45cb46178be6))))))) (q (q (q (q (q (q (w 0x20ea383c5170256 0x1512199c3330ce2 0x20e23d7c4490a2a 0xe6436a43338666) (w 0x1efe69c85468dab 0x275a3e3c19305d1 0x2d046ce47e7820e 0x194075814c9013)) (q (w 0x20561d78bac9027 0xaaa410c3871d31 0x44c155425d84ba 0x353c00d867c8227) (w 0x1cf44e28129023e 0x1d34358814b02a2 0x39c493824f0d46 0x414155401b89ce))) (q (q (w 0x113c2d88a44820b 0xfdc29986e6823f 0x1b9e2288a7c8253 0x337215ec2bd0555) (w 0x1264301849f1622 0x18ac26a8a4c8e7b 0x365c49589d2905f 0x172c59e85ec9063)) (q (w 0xbce17982aa906b 0x1136203844d07ad 0x8de11b82d70475 0xaaa0f3c1e70555) (w 0xb7c15542db85b6 0xb7616e82aa85bf 0xaaa196c32d0555 0x43415543318662)))) (q (q (q (w 0xb8617082aa821b 0x45a171c2e30555 0x43c15541178582 0x3e607c82aa821f) (w 0xaaa080c1010555 0x45415541098212 0xb5e16b82aa822b 0xaaa178c2f10555)) (q (w 0xb4415542cf859e 0xaee15d82aa85a3 0xaaa0f6c1ed0555 0x7d415541f383e6) (w 0x7de16081f683eb 0x35219dc33b0555 0x2bfc15540d58582 0x20ee58382aa906f))) (q (q (w 0xaaa41ecb0f0555 0x2bac155489395fa 0x23ce52982aa91bf 0xaaa48dcb090555) (w 0x2b9c155492b961a 0x1eb63d682aa927b 0xaaa0a0c1410555 0x2d94155497196aa)) (q (w 0x265e4cb82aa9353 0xaaa4e1cc890555 0x316415549c59896 0x27d664182aa93b7) (w 0xaaa50dcb490555 0x32a415540d781ae 0x28de1608c469463 0xaaa498c9310555))))) (q (q (q (q (w 0x323c1554a4d98f6 0x7ae0f582aa94a7 0xaaa52ecd230555 0x1e341554a7d97b2) (w 0x2a165c682aa8f1b 0xaaa55dcd4d0555 0xb046e94ac79b12 0x18e631c82aa95c3)) (q (w 0xaaa33cc6790555 0x2bec155497d92fa 0x2bae60082aa95cf 0x36fa124c2490555) (w 0x38ec1554afb8582 0x2bfe71182aa95fb 0x3362478c8f10555 0xb046ca4b078582))) (q (q (w 0xb4e16982aa9613 0x39fa0ebc1d70555 0x36e41554b0d8582 0x2c4662a82aa961f) (w 0xaaa482c9050555 0xb0437e406780ce 0x26464c882aa8dfb 0xaaa56bcad70555)) (q (w 0x26641554a6d94da 0xe3e1c782aa9333 0x106a4fec9fd0555 0xb041ec441b8582) (w 0x2ca61608bc887b3 0x2d8a07ec0fd0555 0x2fec1554b358582 0x24fe49f82aa967b)))) (q (q (q (w 0x220a0aac1550555 0xb0416c48838582 0x2d0666e82aa85b3 0xaaa0abc1570555) (w 0x1e241554b499786 0x8a611482aa8f13 0xaaa0f8c1f10555 0x31cc1554b5196a2)) (q (w 0xa2e14582aa96ab 0xaaa57ccaf90555 0xb044104095812a 0x1cf639e82aa8583) (w 0x223a11bc2370555 0x36b2155c8950076 0x15646384821824e 0x324c2ac858b15f6))) (q (q (w 0xf541cd868295f7 0x18b476785e50dae 0xf522f2c6430c8e 0x3732579c22515e6) (w 0x17cc2034b618206 0x122c248847106d2 0x2d9649b87f296c7 0x2e3627a85011099)) (q (w 0x23bc4458e6d184d 0x14045b288a491df 0x39a445044ff89fe 0x15c2450c2b105d6) (w 0x1b725b2c48b0bee 0x80417a82b1154a 0xec44e82ff1066 0x179426888ee954b)))))) (q (q (q (q (q (w 0x1f34161829d06f2 0x1b24541842b044a 0x227c37586ef1212 0xac46c8820110be) (w 0x3ac037803b113a 0x2b3c17545e581ba 0x1aa42f2814c91df 0x80415882eb0de2)) (q (w 0x17ac037803b113a 0xbd433888a5154a 0x15c22f2c2ff1066 0x13fc2e18b7f0aaa) (w 0xe1c33582d9114e 0x1d8c2f2887b0b2a 0xbd415882eb0dde 0x227455286710402))) (q (q (w 0x48c17f88330076 0xac409188fe85b3 0x20845b144ff8402 0x1bc44ad89090d52) (w 0x226c26f8aa30dd6 0x260c0ef84ff0cea 0x80416c888b01de 0xbfc419803b113a)) (q (w 0xac433888a5154a 0x3ac50c42d985ea 0x28a41a088a089ff 0x22922f2c1df03ba) (w 0x138c49a45eb8ce2 0x1b644c9885d1ade 0x209c1a085110a36 0x170c2f283ab0b9e)))) (q (q (q (w 0x229444d88a70c52 0x227c33886750cd6 0x22740ee820110be 0x33cc33e48ff8076) (w 0x173c37786d30d92 0x19ac45386291142 0x2274100885f113e 0x13fc16480dd0076)) (q (w 0x19c44528d91118a 0x2d62450c2b111fe 0x265431d8501070e 0x18a44e648c58c06) (w 0x1d4659886e91ff 0x116622c845c926b 0x225222ec4c502e9 0xee44fe49cd993e))) (q (q (w 0x29b42ac858b07be 0x27f430689d69433 0xf7c1f4804b150a 0x155c7444aa594da) (w 0x7d408a803d0936 0x1592567ca6d10de 0x18745b34b599256 0x2d2e5a5888496c7)) (q (w 0x164c75c82130cc5 0x18242578c410ba6 0xed430f84ad0c1a 0x16cc6c281e48427) (w 0x2d9e271811e83cb 0x273626884df1399 0x17142b784250a89 0x191c2f88ecf0892))))) (q (q (q (q (w 0x221443689cd0c86 0x259c3cd82eb040a 0x1b9434988fd1372 0x10961588c270dba) (w 0x3640778a591129 0x273644288a3084a 0x2dfe4518a591109 0xf841da89cd1171)) (q (w 0x1aa4091814900b6 0xac419289370dca 0x27360da88a3110a 0x233441f89d50e95) (w 0x2d3c60588b90c3a 0x2fe449a80470f7a 0x24c443783b707c2 0x103446589cd0202))) (q (q (w 0x1434451888518fe 0x273624a80d909a2 0x52445c8d630d41 0xfd45fc8047169e) (w 0xfd602d8123103e 0xfd40808b7b18b5 0xd24091805b0056 0x2d74466843107c2)) (q (w 0x12544e688db0f0a 0x228c442881f01b2 0x2dfc1fac1b50982 0x10343c244958ffa) (w 0x2f3c4e949cd8982 0x273464f4b7b89ce 0x2aea5bfc3e5075e 0x11dc5914b97838e)))) (q (q (q (w 0x1b7e08586de974f 0x2eb661f80ff07dd 0x190a09dc0cd0275 0x2e9425a49e593ca) (w 0x327c27b84ef002a 0xf846958c3a802b 0x14bc23b838713ae 0x24426845916ba)) (q (w 0x5464f84f709de 0x12d62fc869e802b 0x198a277c6711129 0xe3c052469f86ae) (w 0x6f40e283311aa6 0xe2c587803d1256 0xbcc0fa8abb010a 0x2964238b42807b))) (q (q (w 0x384a1c7c60505bd 0x24ae5d083431872 0x287246ac1ad11a9 0x256c7534a1d848e) (w 0x65c5144abb934a 0x7fc09882ea974b 0xac45d282ea9787 0x8f46e48234974b)) (q (w 0xb6418087d29793 0x15a25e5c62505b3 0x153a5e7c59903da 0xd925ecc451035a) (w 0xfca153c2a7038a 0x234c54943f39322 0x2c5c57a4a938402 0x165c5ff862497e3))))))))) (q (q (q (q (q (q (q (q (w 0x2fee33a88a297e7 0x2d2573c1ed15cd 0xc3c1fb83f108c2 0x1c0028103012e) (w 0x114467640b58376 0x228c1818d04861f 0x15144a48a2e87e3 0x300633888a288c3)) (q (w 0x1e2407b8bd50fe5 0x58c0af80771246 0x21ec66a87b88f13 0x1e9c4b3808f0112) (w 0x229430a8aad120e 0x228c1f889851802 0x30b2491cbfb1136 0xc5c3dc81670362))) (q (q (w 0x389c1aa835b055a 0x356c3a08ae90476 0x2fc43c481191246 0x22943108aad0692) (w 0xc0c5fd889b1802 0x18544c286050bfe 0x1e7a1aac8a307e2 0x22922ffc4e708ae)) (q (w 0x1ee42ff86059802 0x6a40de81c50fe6 0x228c1f8898506aa 0x26fa1aacbfb1136) (w 0xfc62e184570542 0x23022ffc66b1145 0x139c41f462194b6 0x6f40e287f30f72)))) (q (q (q (w 0x241c3d38967155a 0x226c2ff88a70c0a 0x1cf444545ff97f6 0x134427384df12f6) (w 0x228c1808bfb1136 0xcec08282dc8c0b 0x2fec516889a8e83 0x19ac45386290c0a)) (q (w 0x181660088a51146 0x3b423c4c6290f39 0x229c3cec5c30692 0x20cc01d889d0cd6) (w 0x18141aac8a306aa 0x17fc5fa8b3c8c0b 0x10d408288a305b2 0xd561aa86050fe6))) (q (q (w 0xb722ffc5131add 0x6dc3184605857a 0x1e7e58b8c808c63 0x1ef446582a10845) (w 0x108e45f88a31172 0x12fc1b984770f3d 0x328c42483e10766 0x5823cfc009070e)) (q (w 0xf1c02a810d05e6 0xfa42c584770f3e 0x24424838707c2 0x124c64048339946) (w 0x162c23b83c700aa 0x21241c383e107d2 0x124e651879f0012 0x2fc211c4231199))))) (q (q (q (q (w 0x2fe2fe81c70cda 0x22bc273806b0c8d 0x1ff44658325017e 0x3642d785b91072) (w 0x124c60683d91d0e 0xf1c02888330836 0x162c1ca879f0022 0x3a3c1f483e10b2a)) (q (w 0x11dc23c860d070e 0x1ae65180091092 0x93a05fc40d0a11 0x6b428c841b92d2) (w 0x1ff42738493864a 0xb042ca88cb115e 0x36423b83550886 0x1ac3e280bf181a))) (q (q (w 0xb060048ca308f2 0x257c0f4840f0b7d 0x1ac30683871d2e 0xac41008c188f3f) (w 0xa840de8d670232 0xd5c50e48339072 0x9d45e088cd0cc6 0x76c2b385af0b7e)) (q (w 0x1ef444188b91066 0x10cc22d842f0862 0xf3426880111196 0xb040838e871302) (w 0x18343048603070e 0x11e4004806b0886 0x9d63cf84771946 0x1dea160c42f0015)))) (q (q (q (w 0x7740ef85f90b8e 0x376a2e3c2cd058e 0x139c493477b853a 0x10bc008479f864a) (w 0x16644af83e5081e 0x212423c860d070e 0x20ce0358ca30012 0xf9451b8a270581)) (q (w 0x1e744aa42c18c1a 0x2e3c2f649238c76 0x22e24bdc5c30a2e 0x25ea491c8391246) (w 0x1ef43fe81b70542 0xd5441c88af1172 0x16542c58922836f 0x21241c382750582))) (q (q (w 0x328c23c800900d6 0x6dc4aa42759066 0xb06268863b0a06 0x110c1608639017d) (w 0x116c21783e50b16 0x43420683cd0022 0x1f1441982751386 0x11e423b884900d6)) (q (w 0x328c1c380090c22 0x13dc6668e0480d7 0x1e44ca83871996 0x1ac1c48ca3002e) (w 0xb0622d8a9884eb 0x9a61f0805104d1 0x2fa1e6c58b1909 0x12bc1f084f30982)))))) (q (q (q (q (q (w 0x1e409c83b7102a 0x119417e87308c73 0xf945c8840d00aa 0x1e42cc89771d1e) (w 0x328c00b82750c72 0x1ac3f389950712 0x124c46542fd870e 0xc04249c8af0ffa)) (q (w 0x1194398835501b2 0x20ec217805509e6 0x9d431c84d113ae 0x1f9c1c48ca3002e) (w 0x26542068443070e 0x13cc249442f80d6 0x2542232c44309a2 0x119422d8b91036e))) (q (q (w 0x110c21783e50b2a 0x13444eb80d91076 0x18e41aa8079079a 0xe24651801704ea) (w 0xe1c03587e7132a 0x1d3431841b785fa 0x1ef40e2826885fb 0x22bc279849308ae)) (q (w 0xfa41f085950766 0x9d431c8355036e 0x20ec651801700f2 0x3641c487e7070e) (w 0x1ac4ca84d113ae 0x6de5e588a280d7 0x2442134c51f16f5 0x22bc0da854f0d4a)))) (q (q (q (w 0x1ac0db87fd0fba 0xedc69583e4836f 0x11ec23c801084eb 0x10be09589ee8023) (w 0x35e4456856d1c5d 0x24a447b85170256 0x124e03d867888cb 0x14ea2b6c5191145)) (q (w 0x17a2160c0750582 0x36ac15081db1602 0x1b343bc82c10f7a 0x170c56087a90f4a) (w 0x166431488b91072 0x3a6c30688cd0b16 0x143443784970cda 0x1d2466084fb0526))) (q (q (w 0x116400a81a9070e 0x391c46588af1996 0x1ff2149c06b0fba 0x1ac3ee82930356) (w 0x3fe07f8c908527 0xb0647b892912e5 0x1ac3ee81af0525 0x1d407f80168527)) (q (w 0x2d7c61b453b8102 0x1f7452c88a3024a 0x22bc268829300d6 0x19145fc45e989f6) (w 0x3fc2f480d90222 0x1f7426884fb115e 0x18e63de805b00d6 0x22e2322c4571c85))))) (q (q (q (q (w 0x23342c588cb1b2e 0x19b474d850d0ce6 0x24a432288af0e92 0x44443781490d42) (w 0x16c149838701b2 0x228c0928a8f0f7a 0x1f7429d8639193e 0xe1c31c849f00d6)) (q (w 0x17a424f46398a76 0x191445145e9870e 0x44443782750c8b 0x22bc07f85e901b2) (w 0x18e422c843107ba 0x16c03587dd070e 0x9d61fb853b0f7a 0x17a613a8b8d1819))) (q (q (w 0xe1c51386fd13e1 0x17bc3bf8cda8c73 0x2332352c2a108ae 0x1d24336850d1312) (w 0x16e446586a5115e 0xf7445c83d90b5e 0x1f741c386390b16 0x21bc03d804b01b2)) (q (w 0x2fe429d87bd0542 0x9d45c68a8f0222 0xf7603585e90226 0xe1c1ee8b291099) (w 0x444437811300d6 0x9d45c68a8f0bd2 0xf74306899487bb 0x2e0a13ac275171a)))) (q (q (q (w 0x296445181250a32 0x16c149806b0fba 0x22bc0e087bd08ae 0x19121eec2750386) (w 0xf7406c8181193e 0x70c0e088af0f7a 0x60603587dd04ea 0x1a8c3cf8b071195)) (q (w 0x39c02d829302a2 0x1ac3ee81810ffa 0x2ec0bd865284eb 0x1f7423d8bb08177) (w 0xa8405d417b80d6 0x5c04087bd08ae 0x239c353869902f6 0x120c27289ad007e))) (q (q (w 0x16c14988bf10da 0x39406d80d904ea 0x1ac3ee81810ffa 0x2ec63c87568177) (w 0x1ac3ee805b0526 0xadc14f86d88177 0xbac54e83eb04fa 0x4ac1008ce9152e)) (q (w 0x2c14536886e81cb 0x258457f88cd0c36 0x39445c85590b16 0x21b41c3812b07fe) (w 0x1a8447e8275117e 0x544355875709ca 0x1ac3ee805b0176 0x2ee14981810ffa))))))) (q (q (q (q (q (q (w 0xbc4437810116b1 0x1664249808703da 0x2413a80bb0666 0x23fc46540bb870e) (w 0x24941d788cd1ca2 0xf2415883f5095e 0x29b406688a308ee 0x1ff403587dd070e)) (q (w 0x228c52c8c9f0302 0x125469540cd8176 0x327c01580cd002e 0xf2405d88a314b2) (w 0x2ee0c0806b0fba 0x4ac1008b530291 0x1d445c87bd0542 0x45c5fc80171432))) (q (q (w 0xe1c00480d90056 0x16c149806b0fba 0x228c66584590302 0xae05d88af002a) (w 0x1dd40738325124d 0x16bc64c8b1905c2 0x18bc1b540758ace 0x24a4550863f1abe)) (q (w 0x36ac36286c31212 0x1ef4150807503b6 0x22e441c89350b86 0x28242c5859907b6) (w 0x184430684210c52 0x213446588cd09a2 0x2f143368c0d13ae 0x21b41c3802b176a)))) (q (q (q (w 0x1ff445f806b0fba 0x228c66584590302 0xae05d88af002a 0x16c14989f3049d) (w 0x134403587dd01ce 0x329c4658325092e 0x29b40c087fd08f6 0x2ec45783870056)) (q (w 0x139406d89ac8057 0x1a843a5891110ca 0x1ac250813c80eb 0xd2428f813e8177) (w 0x12b4100861d119a 0x44c24a88b9019b 0x296464f84770612 0x15402980bb1146))) (q (q (w 0x20e403587dd0792 0x15601580090cf2 0x29644988101002d 0x15642c58ae28177) (w 0x2ec09e40db9172 0x2b5a02ac06b00aa 0x26640808cfd0832 0x258403a40e588f6)) (q (w 0x199c57588cd0ffa 0xfc1dc88d91412 0x2bfc2b080e510de 0xe1c24185590b16) (w 0xa4c45f87dd10da 0x2433c883900d6 0x134467f40e58056 0x184417582d30de2))))) (q (q (q (q (w 0xb8c157860b0c1e 0x44c21a897d05ba 0x39445c82010256 0xac00486791072) (w 0x39ca08bc06b0fba 0x45c3fe80750a32 0x120c07288b91d82 0xa4c45f87dd10da)) (q (w 0x2433c883900d6 0x12544bc40e58056 0x296464f80bb0226 0xf2402a80e51146) (w 0x2b3a02ac06b0fba 0xf8427c8c450766 0xac1c38ccb08b2 0x19b40e4842281cb))) (q (q (w 0x45e00a886d0aa6 0x234c3b184b505d5 0x1434255873f0e76 0x11ac3398117027b) (w 0x22e410080e5132a 0xf8450c812b072a 0x332c00a84591146 0x19e441c8055115e)) (q (w 0x1ac3ee83870012 0x31dc43740558056 0xb841148237022a 0x10642df8c9904d6) (w 0x454741886e827f 0x192c72882e10452 0x3a5c307813f02f7 0xe1c2cc81ed179e)))) (q (q (q (w 0x110c0db413f8056 0x21bc1f28aa5076e 0x8a406c8113022a 0x2ffc0bd8c9905c2) (w 0x134401583870012 0x39d208ac41901ca 0x153c3de87570d56 0x1344149844308b6)) (q (w 0x1ac3ee813f1072 0x22e20bdc0e5115e 0xf8c1ca83b11cf6 0x296472888a302f6) (w 0x4540f982d70b7e 0xac03587dd070e 0x106409f883900aa 0x183c16789f0822b))) (q (q (w 0x6061ca8e7a82f7 0x116c2a786c70f79 0x39440c083e30886 0x2f20dbc8af09a2) (w 0xd841af86630bb6 0x27340538677069a 0x36ac3de845b171a 0x10342a787570d9a)) (q (w 0x29e45784d10886 0x6dc053818107c5 0xb5c45c8a591146 0x15640ed81f503e6) (w 0x15842b486010c0e 0xe1c004817b022a 0xac149806b0fba 0x4fc41c80e500aa)))))) (q (q (q (q (q (w 0x145c2e18cc2814f 0x234c47b8d10817b 0x13442a487570e96 0x343208ac8af0a32) (w 0x3b0409580750a32 0x20e445f886d0402 0xa4c08a40758fba 0x1f7445c813f1072)) (q (w 0x296445180e500d6 0x29c2c5805505ae 0x9b473a87bc822b 0x16fc2ab86a904ca) (w 0x183c17585670de2 0x2e3428082e1055e 0x233408984350cce 0x8040958bf70ffa))) (q (q (w 0x1f741c3848300ea 0x22bc015829300d6 0x22e409f883901ca 0x45608a80a70b16) (w 0xedc08984950199 0x228c52c84770176 0x29c2c588b9022a 0x394457813f1072)) (q (w 0x29e03587dd0792 0x393445c82f100e9 0x120c08982d70ffa 0x228c03580550526) (w 0x1d2066c0a7193e 0x228c149806b0906 0x1d645c80a7193e 0x88c15b8d7b1b65)))) (q (q (q (w 0x76c1758d1f043e 0xb84760812b0402 0x1a9c47e86c9086a 0x1f7445f886d0d42) (w 0x341a072c8391172 0x52c75f80030572 0x21b4241812b0402 0x1ff407288e708d6)) (q (w 0x327c45188b900ea 0x20e403587dd0526 0x29c0668cfd0c22 0x236421980108007) (w 0x27f41dc8d5907c6 0x180c1c380090b16 0x7b474b407588f6 0x33f469780750006))) (q (q (w 0x29c0158387019a 0x4ac100813c8007 0x442dc88b9022e 0x2a141d985671072) (w 0x183416b8599072a 0xe4c1f08a1908d6 0x332c22c8995181a 0x327c4518003115e)) (q (w 0xe1c0048055014e 0xe015806b0fba 0x2cd40e1866d1aa1 0x1561f683d9078e) (w 0x19cc46682d51195 0x22e445787dd0d3e 0x10e42a986090c06 0x183402a8011086e))))) (q (q (q (q (w 0xc0358995181a 0x16642c583e1002a 0x22bc665845907d2 0x1e0a02ac3870056) (w 0x15d4349820303fa 0x249c321875f0f36 0x37ec19285c30c52 0x13e43fe88cb01ce)) (q (w 0x20e402a84d109f6 0x162c2cc83951172 0x332c22c83e907c2 0x1f744368387115e) (w 0xc01588bf00d6 0x251c08c842480ab 0x2bba03ac61d0792 0x29e32386430bc2))) (q (q (w 0x21d46dd81df0125 0x1a5c053879b0d26 0x152c200816910ba 0x1d428688db107e) (w 0x1ac40bf817d0ebe 0x1a8c6d488a3049e 0x22fc073879f0e9a 0x2fa03ac83910da)) (q (w 0x22e2049c3e11766 0x24c1ca83b500ea 0x21b441c8da91146 0x5e4268853d117e) (w 0x39c3cf874d0d46 0x4ec4a340759196 0x18741db83e916fe 0xac035838714b2)))) (q (q (q (w 0x47c00d40a78b32 0x228c05380928037 0x21b41c380750036 0xa4c45f806b0fba) (w 0x15429e80030056 0x6e0bc84d11196 0x232c092851917f9 0xa4c02a806b0fba)) (q (w 0x1ff45c68ba71146 0x3a4a00dc4d10036 0x37ca03ac2fb11ce 0x1d41f5809388e6) (w 0x29e21088bf10da 0x22e405fc52311d9 0x20e42cc8a090ab2 0xc45f8387014e))) (q (q (w 0x1d2c47b87570d56 0x1545d388a3186e 0x29e03587dd0526 0xa6c150826d0f79) (w 0x18fc2f98df2819b 0x242405380e58b62 0x2e9c4518c370e9a 0xc943fe8b8d0a02)) (q (w 0x15403587dd0036 0x6e26880031196 0x35a2053c3b11105 0x60c1f080cd0886) (w 0x2f44518a59075e 0x20e405388b90b86 0xc0158293070e 0x233426888cb00aa)))))))) (q (q (q (q (q (q (w 0xf92053cb8d0036 0x22e405e88a3075e 0xa4c1c38a090ab2 0x134446580550056) (w 0x14045c6801b119a 0x3342cc80a6819b 0x24a46b680da814f 0x29c3fe89d30f1e)) (q (w 0xc1c3801b119a 0x258a00dc8cb00aa 0x232c28c890d0be6 0x17472440a7872a) (w 0x49428c88e907a2 0x33603a86f880bb 0x201c41c879300b9 0x2a3c00b80190222))) (q (q (w 0x29c27384d50ffa 0x23642d783950772 0x3934504856103b6 0x21b41c385590b16) (w 0x232c0158293117e 0x6c64f88a30006 0x29e03587dd00aa 0x1aa44b38ebf1b41)) (q (w 0x4444a6883881b7 0x41d3886f00ba 0x22e445f886d007e 0x15446581251842) (w 0x228c053806b0fba 0x6c5478293193e 0xf4400e8e488003 0x146409288e911ca)))) (q (q (q (w 0x39627180e480bb 0x3ac75f891d0591 0x1e6402e80e512ba 0x21d43fe800101b6) (w 0x146445c88bf10da 0x1e4c05381251842 0x232c03587dd00aa 0xc00d8c9f1146)) (q (w 0x3a7c06d41158526 0x1b7437288f701b7 0x22fc4368793022a 0x22e400188cb0526) (w 0x1ac3ee8125014e 0x327c45180550a32 0x28f406d41158036 0x432f8a4e81b7))) (q (q (w 0x22e44658293074e 0x1ac3ee8125014e 0x327c45180550a32 0x110c74a40018036) (w 0x3ac0ef8e431072 0x402e867d072a 0x36c3cc80e50e3a 0xc01588bf10da)) (q (w 0x4946748c210a32 0x327c45188cb0526 0x1ac3ee80550036 0x3a7408a80a71172) (w 0x1ac3ee80030526 0x327c45180550a32 0x242c07240018036 0x3a2a00dc5190806))))) (q (q (q (q (w 0x2c1c00140558db2 0x17603587dd0002 0x4642f6877f0291 0x12bc2e180690542) (w 0x10c445c88390f7a 0x162c2cc844308b6 0xebc46683e507c2 0x327c06c8e51174e)) (q (w 0x1ac3ee838714b2 0xae000802b0526 0xae015805d1145 0x17628b85c30581) (w 0x1a12034c4771589 0x147c1a140a78082 0x3966268b7881b7 0x4560838477154d))) (q (q (w 0x63208bc5351cc1 0x179a087c097021e 0x4e40ad411f888e 0x4bc1e2413b80e2) (w 0x230209ec61907ce 0x112c1e7413f84f6 0x14ac1f5417b86f6 0xfdc09e41818a4a)) (q (w 0x104c6f4413d8076 0x1c2a0c1c507006a 0xeb4238804101e6 0x21440bd84910f9a) (w 0x2112020c45106f6 0x5ee2e185f319de 0x24a40dbc5c3145d 0x80e3ce87d68387)))) (q (q (q (w 0x228a11bc3771145 0x260a132c885181e 0xec6e342758bca 0x14b43c2427b8f0a) (w 0x2efc057825284fb 0xcfc49040af87da 0xae60e28d9a8527 0xb0609c89791109)) (q (w 0x6bc09183491205 0x24a41428a28859f 0x21ba142c34711fa 0x1ce199807f00e6) (w 0x2aaa009c62b0025 0x34ca03fcb2717be 0xad40ef85c70e5a 0xb1c16685f90566))) (q (q (w 0xf3c00e80a68567 0x137c155401d87ae 0x29e2b5803b1196 0xad64b28cb90ffd) (w 0x160a166c6e91145 0x632169c57f1c1a 0x242447041838306 0x237444c42d792b6)) (q (w 0x17ec54f42fb912e 0x3ac0318de486c3 0xdae0f6833280c7 0x158a1c9c6171731) (w 0x117406b43af8b2e 0x286c1b88435065a 0xbcc41e8a4d03ae 0xcd428441d7821a)))))) (q (q (q (q (q (w 0x34ac60584c112fa 0x5842d581c70096 0x434179813917ea 0xdc6526883d0826) (w 0x20f41b8839103ad 0x8f4199439186aa 0x7d41ae82e2847b 0xec608482f302ca)) (q (w 0x190c15789090fc5 0xec45482df0402 0xe3c5a08629115e 0xee633588ae871f) (w 0x13ac1c783c79166 0xcd421a81550fea 0xb441b83330632 0x1c17983b11d42))) (q (q (w 0x2c3a1c7c88d0212 0xd521d8c10903ea 0x23ca1c7c391071e 0x13ac4f282e9055e) (w 0x23343fe86290692 0x20dc21a83190cea 0x55408c88950cda 0x71c339815f02ca)) (q (w 0xbcc084838f0cea 0x297400b438f8722 0xb8a1c8c2f3038e 0xcd416e43d7886a) (w 0xbcc52e875487b3 0xf6e1aa838f0722 0xaf41ed835d05b9 0xd541c8875501f2)))) (q (q (q (w 0x2c7a1c7c2f3071e 0x34ac3dd83330a1a 0x58c43e807100ee 0x17b21c8c1390b02) (w 0x21f419984550542 0x1e943bc8d6b0b2e 0x7143dd83491abe 0x22a445985c30722)) (q (w 0x19c458889390cd6 0xf821c8c2f30076 0xb6a1edc415081e 0xf7630882f306ba) (w 0x39aa1f1c9c50665 0x183c16e43e78c1a 0x187c1e089d887eb 0xe4445743ff8272))) (q (q (w 0x22e21c8c38f06aa 0x26fc2e085c307fe 0x221419982a108aa 0x19d43de88cd0692) (w 0x1434298807115d2 0x4e40b180771a56 0xe4417981c70b02 0x75a1c7c355071e)) (q (w 0x2be21c8c2f302ae 0x92c40b43ff85e6 0x41421a8b0e881f 0x7c619881f08827) (w 0xf6209dc13b1679 0x106617980f9057a 0xbcc08683711565 0x5ce29981728847))))) (q (q (q (q (w 0x19e2212c6110129 0x5a21cc08f0012 0x18a4516444b80ee 0x339446687fd08b3) (w 0xe3c17981ed0826 0x6b42c2445b86aa 0x7b445c84130ffa 0x233444284510492)) (q (w 0x10e422d81550ce2 0x2b9c3fe41ed871e 0xbcc338889509c2 0xad2124c53d03d6) (w 0xbcc0f6824915f2 0xe3c29e81eb06aa 0x9262708a2c83db 0x26ec4ad80e11339))) (q (q (w 0x21cc2f9874d0b92 0x6b412488d510aa 0x114428f88bf09c2 0x38dc05140e18692) (w 0xaec02584b71096 0x4ec0ad81f30c22 0x4142098afd0e82 0x2d2444280e10ffa)) (q (w 0x4e401f853d05e6 0x22541d8841910de 0x31ba025c8cd0846 0x22e430f85590b16) (w 0x221416083f112ea 0x1ff43de80e10692 0x147c02581bd038a 0x1064437803f103e)))) (q (q (q (w 0x233421188950762 0xd540f68333071e 0x28e29e86768097 0x3862c08a5d10dd) (w 0x28a07cc0f90c09 0x75a025c38f0096 0x139c3c440a386e2 0xcd40aa84350ffa)) (q (w 0xe3c02588cd0632 0x22144ba84b28097 0x4ee4378139103e 0x75e09b813910dd) (w 0x71452e8a7d14e9 0x2e6417d41ed85e6 0x338c2a5874b1252 0x1434124ca89056a))) (q (q (w 0x3641178d2b08d6 0x5c09c8bf502c6 0xbcc57c8b4914ba 0xaec18b42fb8146) (w 0x94c0f98276862f 0x132414c80a1062e 0x14e42d6884b0996 0x314425885af00a2)) (w 0x11ac31f8c750966 0x184411740a18be6 0xec17989db02c2 0x13bcb110c32))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138555109843145),(1,136353737678900),(4,163),(5,119860593524869),(7,7707939642804406692979977426542714),(8,117112150016204),(9,1711436583985127484),(10,123709488275657),(11,9798992004),(13,4612122915425166295065),(14,1012734087004457316413960527890),(17,2804229396311583113222),(19,567635518703615654761033194116099912826885),(21,16644743369),(26,116561655931021),(27,139649050722388),(28,8560307180278673342613),(29,2040039),(30,905307647674196020),(32,3791573151165230773121329915319335584210108469),(37,1144050655062310964),(39,13825794191),(42,58488181990143065298188617976775966749),(46,15237582618668124790806),(49,18135842833758628912242693),(51,1121476580557750324),(52,1013428127953821849),(53,14295834777),(57,1116972981668618280),(58,1012719580152844824450391343129),(63,479138343962291097193928092543165833510944),(73,436899747497435161),(74,101167016550452),(78,1013422626637553797),(80,10491510526638420505438496747028409961970505659449002677137583810611404852),(81,968391028141752372),(82,1144041313375207625),(83,1135034113918247005),(87,4219253760957356236317245979197585),(89,122607224619151),(90,554663635899333946507105730693),(93,968391031362994228),(94,38388006922706997792661536),(95,846835615589746799793427546137),(96,68627642574071256218776735125933989913),(101,129660319644891343849947155),(102,479164098140097501676431540513022643798041),(103,309517049491786097645614063637),(104,6936696433976968110220),(105,9408915962161720909971),(106,12013756469),(107,968358592548855860),(109,210015244525627),(112,614083246664772770601980952628),(114,21103644608692608973194857235114926084),(122,46525130010744942251767831227258896409),(124,846777895284269108),(126,86321663098932),(127,117111478526099),(128,117107988783156),(130,86321931657268),(132,84122639835188),(134,117108257234996),(135,66497856775238581174181940),(137,117108525670452),(138,968391028410359901),(139,9408843900169972523205),(143,1657385143260274761),(148,9408947489558740263112),(151,1108009218089869447),(154,1540282755446284295),(157,614092616356500707783503544392),(158,1121520016971981000),(159,111234383827305894330892335),(160,963868736682508340),(162,38388006922706997457100825),(170,138548733771828),(171,7859141721853539688500),(183,5172559208745083154613084496306308),(185,9408843898516745183378),(189,115465624749957576580194387),(192,15053115179580162408514),(193,41875225651923098187490784342059417740),(197,66497856833787026402918545),(205,37780887443024900887068680),(210,3468267136524231065622),(219,210015244574817),(225,227057674805345),(229,51510160965148391581751650419803832326),(230,51509734987502575367690101888523583492),(231,3800466176181677662233),(232,26643054691),(234,1010265461440143035058579062816),(235,1117010915356762244),(236,227057674862689),(240,1315079681447624741),(241,1315075283132653572),(242,309517956960900548364993863684),(243,95119098552372),(245,1008923425862000692),(246,118207768830004),(248,95118024548404),(249,11611185204),(250,11074052148),(251,774711505958502453),(257,8486186890872299528216),(259,3800358069446904061959),(260,262474118076930293647676858374),(265,9408879931166014693577),(266,126455515512999),(267,126455112851590),(268,126455716831366),(276,959370085729984564),(278,465523892125557326400481637227177852452868),(279,74357535124984168784773257),(280,2213847995569993334804),(283,17047683286),(286,8560118009300698333224),(288,37480611401557445557133340),(290,3210116313280722411545),(292,42208100558338227889657399563533303828),(293,10939588632),(295,15790975927630359339028),(296,572013783833550889),(297,102266259734690),(298,3800466176181677588502),(300,114861530230045052840542253),(301,92915846799445),(302,1013428127953821748),(304,114859316620756203868667949),(305,4021673968383801278492),(306,103372308125991632708026390),(308,38388006895676051561906205),(310,7637744766371566289032),(313,138554371514557),(314,51513832133292224438463236082606850073),(315,75263565217723213885374516),(317,119860593524838),(318,9150598493086072553676),(319,29319919527918515348176916),(322,1860056473280094255),(323,1612345296145604655),(324,70126183868677649702387846),(325,905316444706906164),(326,136901614182452),(327,1035944471051493460),(328,108312164081716),(329,170430141259829),(331,1540284404982276118),(339,7010609525906390327441),(341,14227914836),(345,487335526858812054641160536118980480671764),(346,1135023664799686749),(348,7674750854955567030414),(349,12550823988),(350,12013690932),(351,76776087812551869449257115),(352,9150584977884982599752),(354,2576175537922622588514282166984740),(358,136353804181589),(359,572010482546974740),(360,103915862663220),(361,5172623585556725316543522345894022),(362,572025879065436185),(363,15385147566806989971524),(364,136903560470614),(365,846777896962129972),(366,846777896961998900),(367,828760198978109492),(368,846774597487591476),(369,846777896022474804),(370,15237506057473788264511),(376,12416524340),(377,12416393268),(378,16711622708),(379,240188780772654411993527296020),(380,1121512868938063999),(381,2832537685717732686287424970957926222265065524),(382,1873550777474326545),(387,170428396429334),(388,127008023060646),(389,93998483759847569669636122),(391,572025878663045193),(393,136904768676024),(394,193520556802065),(395,9224227824150619832372),(404,4686035996358532907030),(406,12685107252),(408,12684992564),(409,1376296),(410,16980090932),(413,139100905775156),(417,210015244501051),(422,140200551743650),(426,14362550358),(432,27808430027330176501858324),(435,5172623587672345500868573914349703),(436,2804229396311381688324),(437,11073388584),(439,3911169165218134999084),(441,896305396087570564),(442,950348591616016516),(443,17047683159),(447,1459208065542299652),(448,1459212463857246212),(452,959382182840967301),(455,84119082680372),(456,7933059302537571647540),(457,314470019017617731374547206164),(468,12027664488512367419398),(469,4686022494356817559590),(470,812187196989031197201966637124),(471,1121526064755318948),(472,103364361756724),(476,17114595424),(478,999917328669024391),(479,9076838540037728886919),(481,1396172512689463321),(482,1035941177416278150),(483,15033417824),(485,89463204195910830438817830),(486,1040442027995627655),(488,29319919505397767626555414),(489,1531271707766267924),(491,828752501926953012),(492,1139511872741081140),(493,1067465825119158408),(494,950349692134432820),(497,103364025548840),(499,609136322579948175583037423751),(501,15053020595190753755202),(503,923326993851793540),(505,5050929122191642716425972788396084),(506,1022420481855356980),(508,12987079838376689066057),(509,31133234447846166000902212),(510,8560212598639050236040),(511,118208037330996),(513,1585320401457225760),(514,114860939934234693262360653),(515,1711436586065436741),(516,15385147574503101579341),(517,70126220915305778919956615),(519,15436374040),(523,4612122919274396909628),(525,2535541389237231488941044099448852),(526,15385147559110341468186),(529,968391030490734644),(530,116010826178612),(531,572004986734059568),(532,519972560685230347577418159904106148741164),(533,10920936402532599889945),(534,128452427041132916653998094),(535,3210003713942310035476),(538,12684861492),(541,4612149942521160179785),(542,41875732756736285334026118061593526428),(544,16040190086),(549,761192459464155268),(550,114860054490519153861533704),(556,572025878663102493),(560,4685968444013859799120),(562,124826276785102179809828868),(563,123159329702032),(564,1071984270166769830),(570,38388006922706997926920272),(574,1108003719121936531),(576,1040471),(580,12544348973408069525572),(593,3468379739159299039239),(595,1062184593451192374615928389652),(599,122060220711062),(604,31133418946815949248544841),(605,812186593374775202268605653062),(606,7268791877096472420489),(607,7859245309593845407878),(609,29319845686869884097708052),(611,76775866352537745550262422),(614,8523382168584002486419),(619,7708083209994834683936434410405892),(631,16980279380),(632,1117016417478754461),(633,139103053717710),(638,7416311779893550694533),(639,11363433067675876794373),(642,76171514123198172359172303),(643,1135030266232471708),(645,572017632325574681),(657,188022595969049),(673,1932097572160774176),(675,841831266642862133021270769670),(683,16913375373),(694,136353803935839),(697,3800421132487279058966),(699,31133418946813199529541654),(700,1544788003401547784),(701,6789122479187260792853),(702,995412629462950021),(704,7933005276386017091719),(706,572013784035098656),(708,990911779219087566),(711,572013784034877465),(712,136903425523796),(718,7464738912279246918664763927240721),(722,210023767433310),(723,572025879065714729),(724,1657393387718156329),(725,959367886237016214),(726,139654017630414),(730,65804250032556289356926093745115840553),(731,4686035998007800537108),(733,4686035998007800348697),(735,138554371571884),(742,14093884496543895789647),(743,572024229797994543),(744,311994441502579288907440308268),(747,517249969381982002508687944186045084901422),(750,309514329408777521576945041428),(751,74357498236005668173193351),(753,3449175),(754,6287861445940965746732197856190489),(757,136903559970902),(766,67),(767,309517956629025802519428153390),(784,7261407202490122826640569569476646),(785,3579091739247060221960),(791,1720444884026613847),(792,1585320401322614801),(793,9335160511064878801074),(795,1148555905367113890),(804,9187325323304106098740),(809,1585320401322582033),(810,7748194937404919201580806190940204),(813,572025879065714726),(814,38388006895683748143300637),(818,1135034664614502596),(823,68312426258419626032734356),(829,1144000075715584033),(830,1787965337157812228),(831,4612100396326377136148),(832,124824616366432827151122451),(833,1823994134176776196),(834,1842008532686258180),(835,1040455223410835663),(836,1751958533056086060),(837,554659404659050867546205044872),(838,1544788003401547844),(839,3800452665382795550742),(840,2548009),(841,3547445),(842,24181209932196912868540424),(843,3350797),(845,990909026278645893),(846,14352044320389790793794),(852,3514649),(853,3547417),(855,3350811),(856,3514653),(857,3547421),(858,1387177410411536413),(859,3547423),(861,3252517),(863,1396172515172589609),(864,252559716987521837668862312452),(868,3481897),(870,3547433),(871,14499618272979467206722),(872,14942340130748496445506),(873,1783483730447679532),(874,1022571721710216170903888797710),(875,1819512527466643500),(876,1842030525603495980),(879,120960574496901),(880,68725181423645),(883,1589823999675252804),(884,8523538517),(886,1144051210187161672),(889,3137895),(890,4686036005155095838768),(891,14647043593583743614985),(893,3350845),(895,3252549),(897,3252551),(899,38387453493360439626801177),(900,3318087),(904,1589853690113278014),(905,3800466180030908145689),(906,272377942061635888737165819929),(908,129661352860747545828704270),(909,124826092304153396034289690),(910,14610298737421724516418),(911,1585320401323032655),(912,37783433354946641343520793),(913,1720444885033271375),(914,7859141725703172726920),(915,1143994578694602878),(917,15385147558010427047996),(918,2150190453584585897409895756611588),(920,905324690440110225),(922,572025878662783005),(924,13023838211936069525533),(926,9187469457735715815476),(929,1261061224729354257),(930,2150173130585465956269840052797468),(937,3579060196456140087321),(940,6287809446113082419602002656018436),(941,29319919527918515213860884),(942,3579060206902842753046),(944,3449191),(948,4612122915425703338009),(949,911161349673136999998436245570),(951,37782953658532082641051652),(952,89767428002753391838396436),(955,3023157),(956,3481969),(957,1657381293090267177),(960,1860053722890649650),(962,136354073264332),(963,69824827531317),(965,210560637878294),(966,959367887042273332),(968,209464347951152),(974,69825901010985),(975,15385147560757058314260),(982,66498779121447266145042484),(983,1585320401323089999),(984,1121513418694115409),(985,32039670540121858879045636),(991,462801633149624998881082190203459379568646),(995,1396168115448332321),(996,9187478468785342161058),(997,1040449724912705683),(998,1477234008990973960),(1005,38387896242240905932324934),(1010,4990005140187388196255666880643097),(1012,9298280526568509481108),(1014,27808430103891370167156756),(1021,572013783833829449),(1025,210015244632123),(1026,1052286514151670351336936407106),(1028,13578199798119408197654),(1029,14021056788617746817097),(1030,1878069769794920477),(1031,14942245541958624911366),(1032,29319845686892426971840520),(1033,10330505473188882989061),(1036,63140905975325053363014234425057034286),(1037,136351925542928),(1038,1121518367436087446),(1040,1261030437329993735),(1041,74357498236005667703390343),(1042,3579082721602243395592),(1043,1400689310013571110),(1044,7261357683377394136913486696366124),(1045,574471886228703599404045074567),(1046,1787965337627713540),(1047,4612122919274396745760),(1048,38388006922706997926600733),(1050,14094969866804146077743),(1055,12986944728738600034321),(1056,238048294379556),(1057,67103426737414140121596054),(1059,1144045711421718729),(1061,139653010940109),(1062,14631420108),(1063,6789122479188201316487),(1065,12987079838376689000521),(1066,572017632325795872),(1068,1720444883154198590),(1070,15053020599039849799746),(1072,138003139313814),(1076,1585320401255964704),(1077,1720545490481430553),(1079,136349240836228),(1080,38386973864497126689980448),(1081,4685909893919564873760),(1083,170428463259667),(1097,841874185760249485565018914868),(1104,93096475552692756623466521),(1110,12618144956902162350105),(1115,2150158270771006118239077379776518),(1122,9187591054926795743357),(1124,1531292598890307652),(1128,12581143382363686453321),(1129,3547447),(1130,1585336894333091869),(1131,309514329740841444447195701270),(1133,1148554259388358860),(1134,210015244755038),(1135,6789203547829985910836),(1137,1720444882952806462),(1141,84627943648308485461057558),(1143,1844845557902167146504),(1144,959370086669557812),(1145,828760197904244788),(1146,1148544913002610895),(1147,3383639),(1148,28412966854740718129430536),(1149,3579060206902842671112),(1150,3383607),(1151,38388006895661207953580057),(1152,154485544861718),(1153,2287634973514098982932),(1154,7859159753297231028276),(1155,210015244755041),(1156,3416445),(1157,3121505),(1158,37783433354953239219109920),(1159,154484739457046),(1160,10330613578271906013204),(1161,11474446831480069406758),(1162,436896998315434009),(1163,3468379716618840866835),(1164,1589840493758890006),(1165,1022420481855488052),(1167,76169705905376451137118295),(1170,1148539965200285846),(1171,15385147558008749203476),(1172,3383679),(1173,7748194943147759584626310600212524),(1174,572025878327517244),(1175,1396172512890789910),(1177,3121521),(1179,11363757328498918924313),(1180,138555176222816),(1181,16711123040),(1182,1139527817807241268),(1183,1013430326977044532),(1184,31133234447846165530746900),(1185,16711139452),(1186,12416393256),(1187,1108007568553975958),(1188,3137889),(1189,38387896242242555669512224),(1191,64987179143083960426365063),(1192,16980574334),(1193,16644030588),(1194,1032316),(1195,3800421132488621236246),(1196,2548021),(1197,3416405),(1198,262474421489161483201370275844),(1199,1062973770363863209),(1202,954848891298914397),(1203,3514721),(1204,15827743316089871400992),(1205,1878030185027371028),(1206,4686036001307006148633),(1207,12415467544),(1208,8117535783463230349364),(1210,7933005284632488460420),(1214,1112492474402766900),(1215,210015244755047),(1216,959379434061930644),(1217,1387155418031357977),(1218,136905774579798),(1219,7379386762146062336052),(1220,4686036004056188305456),(1221,3023207),(1222,1116976830227316788),(1223,11437445244293854076953),(1224,70427788251386837885681716),(1225,262470492037476332793191841836),(1227,103912170749980),(1228,959370087072161844),(1229,120960709206164),(1231,1139528917520195737),(1232,29319845655349634978226196),(1233,1044947826982305928),(1234,3416373),(1235,1711436586065240109),(1236,117111478444084),(1237,25692699261630871540932613),(1239,29319845709414273399390228),(1240,959379434061930643),(1241,3514709),(1242,9297843613625530097688),(1243,1860056472005361702),(1244,3383655),(1245,314466089898014508338383159316),(1246,7416419867934143488133),(1247,4685968442363652587568),(1248,10330559500991047294984),(1251,3449161),(1252,8322211925),(1253,3121461),(1255,1391681012522254396),(1256,37783433282875301464145940),(1257,14020097521897922011165),(1258,1860056472005361705),(1261,1121499673254854708),(1262,828750302635261961),(1263,1040449725516660871),(1264,314474553006017673191443873838),(1265,118211795386501),(1267,8523395679379461972100),(1268,3210102802481169088534),(1269,136903425769556),(1270,6789122481387425824901),(1271,2213847997219260776468),(1274,8302025711409318494260),(1275,4990005140189343627692524196593672),(1276,3137847),(1277,103915527094324),(1278,70126036425325599721046068),(1279,4686022485557972975654),(1280,76170813038785297184989271),(1281,959350843269759108),(1282,3394583749617892139028),(1283,95668719894569),(1284,1135034664614461636),(1285,1711491561848275004),(1286,1661854653530554376),(1287,1661854653530554404),(1288,1589839394113216572),(1289,136899398991896),(1290,37783433305410893599178784),(1291,2892087),(1295,11990861078954968186946),(1296,1481734860644581396),(1297,2793801),(1298,1585336894332993561),(1300,170428463489062),(1301,1477220814515544081),(1303,210015244632161),(1304,7859141735599247138868),(1305,93695662009124756369096708),(1306,990910129816969369),(1308,572025878663102544),(1309,572024229194014758),(1310,3514711),(1311,3468379744108309430294),(1312,16979255381),(1313,15385147558008749203492),(1314,37782916796576829731733536),(1315,139654620438613),(1316,37783433354950489835978772),(1317,1585320401322975264),(1320,122408425186410819356295234),(1321,9187523500929902125108),(1322,3210012724991264759828),(1323,139654687866976),(1324,118211795820692),(1325,33551491928950896100589612),(1327,572025878662783014),(1328,193520556818449),(1329,139104865665236),(1330,574472488588427835350440443989),(1331,9372080965826292457557),(1332,1950141653927010324),(1333,463918595072901145),(1334,117111142899764),(1335,309517048606306346713332465668),(1336,12101501001654193168409),(1337,170432825442329),(1339,1711436585126035539),(1340,1032474032692810695355735900166),(1341,4058720597062371901472),(1343,11363577184513824161817),(1344,9371513496330056687701),(1345,3481929),(1346,7859209280796557885492),(1347,572010484694687769),(1348,109960827248721),(1349,8117414155484079988869),(1350,29319845686869884097691656),(1352,1396172513494769689),(1353,1950115267057360918),(1354,1720444882952634419),(1355,2287567419519688425480),(1357,959382179619610757),(1358,14508622639543973983731720),(1359,27808430166941764950343700),(1360,1711436584051908637),(1361,170427658059801),(1362,70125556787483128968265780),(1364,117112081981461),(1366,139652338819167),(1367,1878069772278399068),(1368,1044959372659425413),(1370,38388006841633956014825492),(1371,10920801280799883444249),(1372,1261023840260243464),(1373,15384998935372755279892),(1374,12544348967910376710169),(1375,1477220814649696264),(1376,1720444884832018526),(1377,10330613577174004998166),(1379,1112492474402897972),(1380,66497856833787026402869393),(1381,631419243840446821342454792354),(1382,1535771458297954312),(1384,1108009218089869510),(1385,486428896494166033),(1386,3468402264857574031380),(1387,130305819648052),(1388,38388006841633956014825497),(1389,103915527094429),(1390,129757540024389),(1391,532374972757682964120619630737),(1392,8264825944947502260245),(1394,1387137825576951828),(1396,828754151395762311),(1398,69827377684565),(1400,7933059319581075726472),(1401,446499651826177397732060062507843207897096),(1402,828750302635278469),(1403,106397573627091220791820296),(1404,968375085491757108),(1405,9335092943325028974645),(1407,1044959371853865012),(1409,1035945576267300947),(1410,9076843046387410083975),(1412,139098422173749),(1413,1477220814515675153),(1414,5756068781163868618805),(1415,846766900167999540),(1416,1121523864993734708),(1417,1143993478645424169),(1418,69825498578969),(1419,14362534021),(1420,1657394489109307440),(1421,6494006103054195196039),(1422,1585336894333091865),(1424,1720444885033402430),(1425,1148536116574019785),(1426,138004548583588),(1429,196821105041475),(1430,1585320400853245984),(1431,202317320953929),(1432,10330505466592283009046),(1433,170428463464473),(1435,208915598762076),(1436,1711436584052031547),(1437,1711436584052023325),(1438,846777894948618292),(1439,1040453574143393993),(1441,130857387614409),(1442,990910129817288852),(1443,12987070831176628543513),(1444,968384431541919796),(1445,84633957858827069777190932),(1446,990910129816248341),(1447,1040449725718405270),(1448,9298118361792853803060),(1450,1121499671577124916),(1451,118203875909655),(1453,76170591758968490734878868),(1454,8043748802220925706402),(1456,59243416400322270162124933),(1457,9408839394920943370390),(1458,886467830881747137868582928404),(1459,563003284903133216),(1460,144293848102692641370713890090665956753412),(1461,24181209923189713613799432),(1462,12101424440460393521157),(1463,1040453574143418569),(1464,572025878662783001),(1465,572025878662660121),(1466,1144052852139499615),(1467,1261048029516038151),(1468,119688342092277903713206338),(1469,314474552489441279634735104029),(1470,1787975236655292420),(1472,9076798001593969721415),(1474,29319919442325929816432660),(1475,3468379719917845553172),(1476,12987070831176427577376),(1477,240188780329932554224498057238),(1478,121510330744989),(1480,1135030266232430748),(1481,53332153114649),(1482,1044949476249747589),(1483,1013420427345698868),(1484,29319919527918515347783700),(1485,7564070402610823307400),(1486,8523395679379461947524),(1487,38387896273767753061204000),(1488,1720444885033402462),(1489,66498484090639526938181777),(1490,170427859386395),(1491,1148536116775346377),(1492,76774168810668620150808601),(1493,421967749342159459622477478531062644752388),(1494,544758000149532182776164556934),(1495,1585320400517718048),(1497,140202431144134),(1498,123709353992340),(1499,1076486768202145926),(1500,119859250946199),(1501,1585320401457348681),(1502,7010609525906457469073),(1504,4686036004056188289104),(1505,170427658084359),(1507,10330613570575056158737),(1508,574473698252238837059125805209),(1510,15975623494759893843988),(1512,1540298698834763798),(1513,29319919527919614859411478),(1514,38388006895683748747452445),(1515,309514329740872988338164047894),(1516,1585320401322975261),(1517,6789122481387425898629),(1518,1657384043010195473),(1520,136905708085432),(1521,21104030009140724628202379155176013868),(1522,124255820685381),(1523,609136020496080754009288392838),(1524,9187514494832574906515),(1525,1612345298024783945),(1526,1720444883556876350),(1527,4058720595962860273696),(1528,963871486065713285),(1529,1121504071704191140),(1530,828750302635262087),(1531,4685936918815998025753),(1532,9150490364358582894632),(1534,309514329740872988338164072470),(1535,135805256892580),(1540,990909026547056772),(1541,1108003720128938134),(1545,1720444882952806479),(1547,17114325164),(1549,120960709206212),(1550,572004986734059528),(1552,4612122917624860639254),(1553,4612122909927339950112),(1554,1126035162276708530),(1555,169328817643540),(1556,120960574963845),(1557,1715931938080210966),(1559,6789163015433608175749),(1560,63473212966838806133918459002341507116),(1561,10330568523584135995417),(1562,12544222866020157857817),(1564,1720444885033271343),(1566,436899747228958749),(1567,990909029500035205),(1569,981873239855931538),(1570,1117016417478811854),(1572,75264118773201901591314632),(1575,66497856775238581711192197),(1576,1108003719927685270),(1577,123314344747336099095494722),(1581,170432825565209),(1582,117112082899092),(1583,4990042279903893536822650238845076),(1584,1878068121400131637),(1585,238052790673433),(1586,1040449725516685447),(1587,1387155418501259293),(1589,1108007568553951367),(1590,9076816017641746686098),(1598,8560081976655523029127),(1603,138003609215111),(1606,574459795051856895719146324103),(1612,138554371571901),(1613,1108007568822427783),(1615,120960709206217),(1616,140202431144086),(1618,3579060207452598640665),(1621,10330559509787341668357),(1622,16711950460),(1624,990909029500035206),(1626,463918595274326057),(1627,572024229798068262),(1629,93098061391700600899706884),(1630,9408911461862038323398),(1631,314468809833471633322033012780),(1634,262463237744544753136515039236),(1635,15089819494550180372486),(1636,15385147560759206117436),(1639,1860038328989499417),(1640,1261055727976554521),(1641,37783433282871452972195881),(1642,1585320401457192977),(1643,15385147558008279416877),(1647,188022998622293),(1648,138552828133500),(1649,85771571437601),(1650,136903627571369),(1651,72238003631869661215703088),(1653,1860047126156558374),(1656,14093884498193163231319),(1657,10920936384940078211079),(1658,14093884498193632993367),(1659,1531277205459083284),(1660,12987070831177568526409),(1664,1130524467044843668),(1665,4612122914324513988633),(1666,136905707946153),(1668,623989487689469876100127727749),(1669,138555176239228),(1673,117108525670534),(1674,1540282755445891091),(1675,9371914347487110922366),(1676,76171440372250674405605533),(1677,1148538315932745878),(1678,462804790350056340991316879557594156417028),(1680,89471283784231328468238340),(1682,1013411081496985736),(1683,226506778181712),(1684,122060220457095),(1685,122060220211335),(1686,2576128491667288936085707345477676),(1688,1116979029519540358),(1690,9187383869000824160409),(1693,38387453493361538199175216),(1694,1657385142522028080),(1695,6789163015433339715719),(1697,139652204519508),(1698,4686036001307006246953),(1699,3023159),(1700,309514329408655926586499080214),(1701,170437120811061),(1703,119687567288493311217205314),(1706,262470492295739760873408970758),(1707,1396163717401845785),(1708,9076870068535266394247),(1709,828750302635253896),(1710,1396172513494868009),(1711,1720444885033345086),(1712,1387177408666705940),(1714,572025878461456409),(1715,60754426100887967289737362),(1717,136903627710648),(1719,37782953658532082238308398),(1720,64987179224154252015452292),(1721,8301994201055266668677),(1722,12101528030949210136644),(1723,6789122479188067106948),(1724,1860038328989302809),(1727,188022797295635),(1729,5172638438418754747518206948327572),(1731,1711436585126027349),(1733,10920801280799883427865),(1736,11363757328498919055401),(1739,1720444885033345118),(1740,202317522141229),(1743,227055460081702),(1745,905332389907071057),(1746,1585388571379499040),(1747,14647097636781151133702),(1751,9076843046387410583591),(1752,17614360255194815450199064448174727207),(1753,1783483730447704105),(1754,119688268305299409180672066),(1755,1711436585126035507),(1758,1612349146650951721),(1760,911234490275600572310266429481),(1761,88520954478620),(1762,262470492037476332793527386156),(1765,12986944728738600452113),(1767,609131486839280781825302331417),(1768,1589797059492610056),(1774,193522570108945),(1775,15089819494548301324294),(1776,32039854985043498058162180),(1777,1720444884831682607),(1779,1116978479696093205),(1784,963883583378350223),(1786,309514329408786528776199782420),(1787,262463237744567271133242507268),(1788,136904633729126),(1789,16644841598),(1790,16644841596),(1793,12654826762671814287367),(1796,70126184003803232857030790),(1800,170435509895190),(1802,2535563671855448907461402672087084),(1803,16912449632),(1804,3457034754751937715054166334824410208079593478),(1806,9150287675434296074322),(1807,436899747228983325),(1812,2072702),(1814,4685936917165052960809),(1818,12101501001654193168391),(1819,122608030015634),(1820,628938221288788741240998477897),(1829,66498779238544706290983045),(1831,67405252188283597323616392),(1832,1139547059999383758),(1835,14905446626656480772125),(1836,436896997510029337),(1838,1265564827779670048),(1840,119861063303365),(1841,123160269340877),(1842,69825901289545),(1844,1396185707030372393),(1845,609136323133350497794323972231),(1848,139102919499972),(1851,1117002668414541833),(1853,463918595072925721),(1854,463918595274252313),(1856,8486204919017993150497),(1858,10920688686960707051525),(1862,1720444883556851799),(1865,15089733919008555704326),(1869,1044949476249731207),(1870,3468379728164182761491),(1871,12618036868861837647879),(1878,12986944727638283509792),(1883,9076811512392852299977),(1885,13023815693936053395461),(1886,4612122915423555657753),(1890,8302016735000147902669),(1891,122060220711091),(1893,572013784035156041),(1895,4612240021110173220910),(1896,4685968447310246879273),(1898,1612349146650976263),(1899,1531274456545263635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2592513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9243a689090141 0x2a2415a853d0a96 0xa6404a82528143 0x310c308831700a2) (w 0x34a464384af0b5a 0x14341de8c9b18d6 0x103c30c8d6b0142 0x19c40aa81430076)) (q (w 0x28c0f682f315f2 0x3641ab83630352 0x2d5400b813904ee 0x19c430c82fb06ba) (w 0x1460f6803b1622 0xfb442583c51d8d 0x183c16885670b7e 0xec41ae8b4911be))) (q (q (w 0x14400281f10522 0xbcc025803b0ce2 0x12e1c7853d06aa 0x182c7638bb70cc5) (w 0x1874179803d11e6 0x207c1a68109000a 0x58a01ec66b0662 0x11fc1b98d2b06ba)) (q (w 0xf40eb8925095e 0xf6335881f05e6 0x58c57480450531 0xfbc1ad835d0cc2) (w 0x27ec179805183ae 0x236c40f8331069a 0x10d40ba80d70cd6 0x25601e8533065a)))) (q (q (q (w 0x2c41ad86610531 0x27ec041807d042e 0x2860028331069a 0x284051c35d02c9) (w 0xf429a80950212 0xf6335881f05e6 0x25608482f30145 0x119c52285af083d)) (q (w 0x1ef4283888508a6 0xe44042802f0052 0xc6429e809500fa 0x236c19a815509ce) (w 0x19ac21a87fd035a 0x5d406b8051000a 0x10d4179853311b6 0x27ec198834d065a))) (q (q (w 0x237a017c66b103e 0x279c331860b06ba 0xbcc01e85d5005e 0xcc41a689fb0c3a) (w 0x2faa017c66b103e 0x17c43a58ecf1372 0xf650a854f148a 0xd54025802f071d)) (q (w 0x3640d689ae805f 0x224a028c1050ffa 0x2164ad890914ee 0x55204acbd90ff9) (w 0x2552050c4df0cce 0x2b7402840a38c9e 0x7cc2de82e31236 0xbcc211889508a2))))) (q (q (q (q (w 0x2c4212813a8163 0x28430e80d791b6 0x7c41c78423112a 0x12c335881f069a) (w 0xbcc01780f906aa 0xb0405887848213 0x328408480b1877a 0xd340f881d710de)) (q (w 0x108c44a80a1103e 0xd541c7804b0cd6 0x426179802f01f2 0x3e40f880b110dd) (w 0x75c65080d705e6 0x2254050861d03e2 0xd54025866b0846 0xbcc01780f9071e))) (q (q (w 0xa8401082208163 0x22e4199837f0402 0x1a241e6895f0e02 0x123c59d8aa106f2) (w 0x9e4366895b1212 0x20fc12987570e9a 0x1ef418b81db01b2 0x11ac30683dd02c2)) (q (w 0x1cc44ba83db0c12 0x221409d80e100f2 0x1ff440f88bf0c3a 0x3e40b9850d0146) (w 0x225405083ff05e6 0x10041c7802f0846 0x14025866b11b6 0x213a010c3550272)))) (q (q (q (w 0x2c2c1f14079838a 0x27da028c45100a2 0x58416e805b0c22 0xde420f85af010a) (w 0x1ef4233809f00a2 0x1d343a789c700f2 0x841e48451012a 0x187417980050272)) (q (w 0x14f4051863b0a0e 0x6b446d80b10212 0x225405083ff0ffa 0x19ac1c7802f0846) (w 0xfba010c3550096 0x207c46d80210762 0x3e41aa804b0cd6 0x224a010c2f3005e))) (q (q (w 0x2540b0874d12b6 0x24941608d2b08d6 0xbcc07c802110de 0x28c1d881d707fe) (w 0xbc21188950142 0xd54025866b071e 0xbe24489c88043 0x12e0de810517e9)) (q (w 0x1b46e8405185e6 0xa9c3de82a10c62 0x221440f8377069a 0x8442c3408589ce) (w 0x3e4025886e812b 0x8470e82f30762 0xac44a846d09be 0xbcc16e404b8042)))))) (q (q (q (q (q (w 0x50402682b8813f 0x15140af88850886 0x1d2c3de881b19f2 0x14645e988f70362) (w 0x22bc26f813319be 0x19b425082f30cd6 0xaec010846d1392 0x137c61e409f813e)) (q (w 0x11b44e488af0ffa 0x27c0de866b0143 0x1ff204fc66d0042 0x12c1298051010a) (w 0xccc4aa81f3167a 0x19ac457889503d6 0x76c17980210576 0x2c3c0e9866d0c9e))) (q (q (w 0x241444a404b813e 0xbcc04f804b0c92 0x14628c888c8097 0x17041ca809504a5) (w 0x21541e881f3167a 0x25f476584511172 0x4cc28b81d307ea 0x2560358884810b)) (q (w 0x22bc3fe81ad010a 0xf6415d84ef0ce2 0x2c3c025803705e6 0x2160aa80211392) (w 0x1844179897d07e5 0x139c4b287fd11e2 0x23743d3896707f2 0x21fa04fc0210a2e)))) (q (q (q (w 0x2f2051c03b17c2 0x2f843f781ad09ce 0x84179897d0146 0x28404a88948147) (w 0x256010809f0146 0x80404fcd050665 0xabc3d488d305de 0x14a446e83491152)) (q (w 0x22bc01d89db0266 0xbcc4be8021012a 0x20045408e1e812b 0x8404a80371166) (w 0x216042804b161e 0x19dc5aa83b11aed 0x2140de804b05e6 0x29042408036810b))) (q (q (w 0x12c5878021010a 0x57c0a082dc8097 0x8425082f317ea 0x5a025c04b038e) (w 0xb65fa8165005a 0x22ca042c4810041 0x37ea04ac0210902 0x1ff444a84eb125a)) (q (w 0x55421a83190042 0x12c00b89a9066a 0xbcc0e38bf5172e 0x2fd404840a38cea) (w 0x71c1798d2502ae 0x271c3bc859c8123 0x1e6c3ca87970d9a 0x22143de8a0b08aa))))) (q (q (q (q (w 0x2443fe889509d6 0xcd40aa84350632 0x28c33a83330096 0x1544057884c8123) (w 0x1f403887ad176a 0x291c6a18d25127e 0x19b41ad80090122 0x10d417980210cea)) (q (w 0x71c025832d0662 0x1e340ab844a8123 0x2252051c2f31a4a 0x19b433a80a3148e) (w 0x2002048c0910042 0x193c04a40a3987a 0x25604883c70122 0x146409984e717ad))) (q (q (w 0xc64010866b0ffa 0x12c19a8155086a 0x169c43f40af812a 0x28c41bc80370c46) (w 0x16c26889a914da 0x2fc439e80670282 0xccc5fa816502be 0x554179848303d6)) (q (w 0x128404a8aad06ba 0x24433b803b0042 0x19e0258335015e 0x259444c84590fe1) (w 0x11b457680a28123 0x10d403389650122 0x2bc025833502aa 0x2332025c021012a)))) (q (q (q (w 0x291a033c66d0cea 0x263401080670c9e 0x387a033c6750096 0x22cc44c880112ca) (w 0x19ac33881550b4e 0x19c08681050042 0x2844c640918096 0x2560338021020a)) (q (w 0xa2c199804b0122 0x12a048c1430496 0x3b2c4c340a1931a 0x84033888d0122) (w 0x2844f5804b021a 0x10a2050c04b021a 0x34b44dc8929050e 0xc7c39485210b62))) (q (q (w 0xe743fd8a49064e 0x21f42758ab507a6 0x18a42db88ab0fea 0x1b62057c9c908da) (w 0xccc2d4877b1676 0x1de43cc837b07d6 0xfec287851504b6 0x114425c872f1366)) (q (w 0x2004540888919ee 0x19ac05788b3118e 0x3642fe89c908da 0x244033804b020a) (w 0x33da057c0210142 0x24444240b191a2 0x3640584091815e 0x84050846d0096))))))) (q (q (q (q (q (q (w 0x19c05788af0122 0x19e03b83328043 0x37e2025c0950095 0x84025803b010a) (w 0xac42b983328043 0x1c141bf84888097 0x1e842278cc712b6 0x1f6c5608475074e)) (q (w 0x18a426f846d1d96 0x1de2db80f30a2e 0x21601d8e651151 0x24623684a11c71) (w 0x6c40b2808b0f81 0x4cc56a8bd301b2 0x128455680a3037a 0x1dc048888908da))) (q (q (w 0x19ac18080210bfa 0x2bb445e407789be 0x1de335803b00ee 0x1dc048c66b14ad) (w 0x1dc3c3802080ef 0x2561808ce480ef 0x35aa050c07706aa 0x28e03b83550602)) (q (w 0x28c057c66b1111 0x21f46a2887e8147 0x2c6199803b0042 0x170c6cb86f31b79) (w 0x28c6b580b0817b 0x1dc1aa83010142 0x259c18a40a18cea 0x804051c2250d96)))) (q (q (q (w 0xccc589806d09be 0x1f0445e835519ca 0x1dc180803b0cd6 0x1e400b40b18142) (w 0xc0401d8be915ea 0x2f6c68b40d7838a 0xc04335880101ae 0x2841e4807706aa)) (q (w 0x8437080b1038a 0x35e33588b28163 0x2fa2058c0b10121 0x34fa070c03b026e) (w 0x80451d40f98272 0x2c418780a0820b 0x42633a88a88143 0x30bc00b410d8076))) (q (q (w 0x50667283328277 0x357c3d488d31aba 0x43405880210692 0xc0403b83550142) (w 0x2866b5888680ef 0xccc3ff80f90275 0xd242c28e2d035a 0x841e4845101c2)) (q (w 0x147c01d88bb0602 0x27241aa86711272 0x19c418080a100ee 0x28603b89c906aa) (w 0xad45ba80f10725 0x2840d481bd0ffe 0x84241864f0b86 0x19c449c803b1176))))) (q (q (q (q (w 0x1dc3388d0b00ee 0x84128814080ef 0x19ac5ba88bb119e 0xec33883011272) (w 0x3b2c03588868143 0x19ac467803b1176 0x24e4050835519c2 0xccc3ce80208143)) (q (w 0x2224099804a8163 0x28633880a08097 0x21e2070c4811179 0x22344f58ecb05f2) (w 0xc0467283550cea 0x223207cc0770556 0x28433a89eb14be 0x3e419982010042))) (q (q (w 0x1ac07cc0770556 0x1ed45448dca8277 0x12640b284d10112 0x274c3f781bd020e) (w 0x341448489670c06 0x145c67a87a10f4e 0x3e418080211d96 0x556050813b0b86)) (q (w 0xc040aa8ce506a9 0x8142938dc482ab 0x15d46af8d970c5e 0x55e2e189b91252) (w 0x5ce3218aa90595 0xb40b284bd01a1 0x370c3fa85ab020e 0x1b740b98319064a)))) (q (q (q (w 0x76c0f481570f1e 0xebc2b0839d0562 0x19d4300860310fa 0x2541aa8d050b2e) (w 0x16bc2d885b302aa 0xc0401085fd0b3e 0x4ec050862901f2 0x12643018d04805b)) (q (w 0x1fd204ac0f90602 0x1fbc2f384510cea 0xc942688095020e 0x1e3c3b986410c7e) (w 0x25607c80210142 0x254068c92912fd 0x284314813b005a 0x82016c0b10b86))) (q (q (w 0x241a04ac0a10e6a 0x16ac08c83490f16 0x28418080950fee 0xec01082b101f2) (w 0x3b1413d4095805a 0xb404a81088163 0x165c199402d8076 0x22f435f8020812b)) (q (w 0x1bbc335803b005a 0xaa45e441098666 0xe342b185bf0486 0x165c6828bf30c02) (w 0x28431d803b0212 0x3e4335802d006e 0x191a084c0770602 0xa2209dc32509ce)))))) (q (q (q (q (q (w 0x166c0478363191a 0x12a0aac8891a6a 0xb445e802100d6 0x12e07c866b0076) (w 0x19ec1ea810713b9 0x24412a84510352 0x2a0c01d88bd073a 0x3e433581330212)) (q (w 0xec0aa802d0602 0xc04335802d006e 0x345a025c04b00ee 0x1de23b822f1536) (w 0x139c2a5879f0e99 0x19ec28680d91512 0x1e40b089751002 0x1c9c60585ab103a))) (q (q (w 0x50c20780211a2e 0x1dc57880910142 0x19ac01689850626 0x12c1aa83010076) (w 0x10f4284410981f2 0x30a40b28c5d037a 0x28431d810b0712 0xc4c03b84770cea)) (q (w 0xb40258355130a 0xec07c83010cd6 0x17c4414402d8212 0x2a8459d864302d2) (w 0x1acc48489b902fa 0x20fc3ab874d0e96 0x233446d840109ce 0x842fe832516f6)))) (q (q (q (w 0x1ff40b080d90352 0x114c63288b90b56 0x58c0e388af110a 0x4e403c802d0f7a) (w 0x31f2025c3950a1a 0x26fc14d82330aba 0xd2471685c30666 0x114c0108533119a)) (q (w 0x58c0e388af110a 0x4e403c802d0f7a 0x199c29c40778a1a 0x232c728849700ee) (w 0x71c21b80570096 0x319445c813902c6 0x1dc738404b805a 0x232c02c843f0a72))) (q (q (w 0x302c30e88cd16f6 0x221422985ab0ffa 0x1e43de81c7115e 0x58c0d480210a1a) (w 0x193202cc02d0272 0x26dc693407786ba 0x233403b85af0b86 0x2fb44a4883e8143)) (q (w 0x1640fc80a109a2 0x23341a48b7b1196 0x12c60588610c3a 0x1ff40d480210a1a) (w 0x114c63288b90b56 0x58c0e388af110a 0x4e403c802d0f7a 0x16611c83328097))))) (q (q (q (q (w 0x2842ad855f0402 0x232c728849700ee 0x23341a4851f17aa 0x24946438d29077a) (w 0x22bc44284530096 0x843fe88b90f7a 0x1e42d58c65005a 0x1ac09c8163038e)) (q (w 0x1de3e580168097 0x31c262840d0015 0xd7c0c6818504da 0x3862005c09706b2) (w 0x34c2050c0cf025a 0x3e601681bd0b02 0x42627381b51429 0x5562d884e31781))) (q (q (w 0x55e29985351099 0x37e20b0cb250c99 0x2af44e441698076 0x5d601d8c4882e7) (w 0x84a094c61d0251 0x1f45b041858a6a 0x7a600489e683a7 0x27f20f5c5a10ba1)) (q (w 0x172c4f041ed8012 0x7962cf81e483e3 0xd9a108c61b05a5 0x6bc00d42138c36) (w 0x7360ef81cc8037 0x1952007c63b001d 0xc0c199421786da 0x8be15483328443)))) (q (q (q (w 0xcca0f3c1e70665 0xab41994239854a 0x92e2cd83328493 0xcca12ac58d0665) (w 0x164c199425b8b32 0x9ee17f833284ef 0xcca143c2f10665 0x23419940898112)) (q (w 0x23e0478332811b 0xcca041c0830665 0x82c199407b80f6 0x83610683328417) (w 0xcca107c20f0665 0x21c19941ef83de 0x8ae1158332810f 0xcca144c28d0665))) (q (q (w 0x8cc1994235846a 0x8ee11d83328467 0x7da10ac21b0429 0x167c21441f78436) (w 0xa2e1b585648437 0x15942b0827103ed 0xa4604783e4851b 0x10c1ce88130d81)) (q (w 0x53400f82c88087 0x3b5c341429981d6 0x20d44c942a5901e 0x18a4271851b0a7e) (w 0xec01687d6854f 0x207c42188848553 0x3ab2156c3f707da 0x14bc13e42b98892)))))))) (q (q (q (q (q (q (q (w 0x1ef473b8abe84fb 0x171408f42d1910a 0xb4e47b8522823f 0x11606380450185) (w 0x9bc019c03303ed 0xf5a061c567083e 0x19b411b426f8226 0x136c6b742378cea)) (q (w 0xbc60418d7285bb 0x12a179c52b1add 0x66432b404b80ce 0xb1c0be85f5032e) (w 0x177c5ca801682fb 0x162c2ac88470866 0x65e1da861f1686 0x30fa0ccc7cb0c9e))) (q (q (w 0x13d40b742f98afa 0x5be5d382f91766 0xe1412181f70acd 0x90c0594215842a) (w 0xf842b3845f03ee 0x1262059c3db070a 0x5a0fbc8f5171a 0x1892121c08700f6)) (q (w 0x88604a86150442 0x2ac217dcbe71815 0xbfe12a855903de 0xc061db80471815) (w 0x35aa181cc291619 0x1804332430f84f6 0xe1c2ca8be1154a 0x92c13d8624862b)))) (q (q (q (w 0x24a40bd8780862f 0xb54454417b9372 0x1f2c0cb431f8076 0x11dc4a2804a864f) (w 0xf041f384c68097 0x294a196c61f18ca 0x1834146433186d6 0xbee23b82fa851b)) (q (w 0x162198c0950661 0x22ba10cc23d0432 0x7ac2f34333805a 0x92c31241eb8b52) (w 0xe1c1468496869b 0x79c11e428d8b2a 0x126105804904a6 0x79e73085011689))) (q (q (w 0x10e68a80430951 0x5a024c0490469 0x8f2041c0670106 0x2202105c26b04e2) (w 0x121c00e4271965e 0x7c3e6435781c6 0x1b5200fc6851aaa 0x7c629435d8b8a)) (q (w 0x3640c1401f89a6 0xd466484910632 0x60e26f895b06f2 0x10721b1c4450e3d) (w 0xe942b743678a26 0x26c056884c86db 0x27b2022c045018a 0x356c6b8409b837a))))) (q (q (q (q (w 0x11245d740ad937a 0x684289816c818b 0x15c10c41a1834e 0x17141b6405780b2) (w 0x16c43b785f106d2 0x332400986470c86 0x2ef202cc90909be 0x23411e41a78492)) (q (w 0x2e4c44e436d8492 0x6bc20180be86e3 0x146446889100a2 0x1f5205fc1231585) (w 0xe2c03b43338666 0x83c1da82770522 0x268c42640778612 0x9dc0478bb3030a))) (q (q (w 0x15ec5e94291876a 0x11b422b81b104fe 0xde416b43738a32 0x2b5c17143778b5e) (w 0x158c2b28039082a 0xa1c2ac825506d6 0x4d46bf86c086ff 0x14645304389868a)) (q (w 0xe3e1d08e348717 0xe3c1b185130f7d 0x137c2fe8cf91016 0x6ee0dd8ba2871f) (w 0x111c030839b07a9 0x2adc08e8a6e8723 0x20b46d9439b91d6 0xe6e2fe88eb0736)))) (q (q (q (w 0x2cb4062886901e9 0x2e040800a818b 0x1aac040c9670189 0x23245f28d8681eb) (w 0x1b4a1d2c90912b6 0xebe519833f068a 0x2cf201cc91b0071 0x16a21d8c43501fa)) (q (w 0x7946db43bd888e 0xf16100862083cb 0x281a03fcb8900fd 0x162c2ac88230baa) (w 0x18741c28b430612 0x1860308d548613 0x2ce21e3c2b11b21 0x70434543cd863a))) (q (q (w 0x134023868a87a7 0x25d44d88b5c808f 0x245d382f902de 0xf5e08589e2809b) (w 0x6ea1ecc1231571 0x42c00b43dd820e 0x338c0448af102ca 0x2eb458643e18352)) (q (w 0x102c043840d0932 0xed45a783e507be 0x21e004838308ee 0xf7e0de894506c9) (w 0xd4337803302c1 0xce326818d0c0e 0x1861e7806107a9 0xb1c16481dd0655)))))) (q (q (q (q (q (w 0x172c14e8d3c82c3 0xb1c12082c88657 0x36c39189928483 0x146c43843e38a3e) (w 0x1144373854c87cf 0x1d5c5348c0a87db 0x11441f6854d072a 0xfbe2c7887e87db)) (q (w 0x5a1f8c02b1109 0x3ee23b80fb18ca 0x35ba1f9c2550ac5 0x170c4c486f5088e) (w 0x2b604780ac87eb 0x2e12181c3030931 0x1daa1fcc51f035e 0x283c58c43fb8eee))) (q (q (w 0x3b4465f829f03ba 0x221a14fc5c30402 0x134464f83f916e2 0xffe268899b01b2) (w 0x1f5c3ef86290209 0x1f24286803b07fe 0x416338800909a2 0xffe3ea831f1271)) (q (w 0x27a082c671020a 0x1864082840184f6 0x22ec26f888e820b 0x35bc448829e8807) (w 0xd1c1a084df09c6 0x1e9a14fc5c31da2 0x90207ac7a901ea 0x102e44b88c301de)))) (q (q (q (w 0xf1c27f88911755 0x24bc08e840b09be 0x5e44ea88270dba 0xd0410082b1056a) (w 0x10362e18ed1068e 0x225c20584dd07f5 0x144429f851b053e 0xac47688347081a)) (q (w 0x170c15a81790bfa 0x1f4214fc03b0806 0x9ec0a043fb936a 0x100e34982408283) (w 0x309c6b083231325 0x200c6cc82a68817 0x1b7437189290ef2 0x170c1038e930816))) (q (q (w 0x173c2a0853f0562 0x144427183eb0c52 0xa7c0a042078a36 0x2dc1ea429f87f6) (w 0x111c1cc842d0546 0xfd434489930db6 0x1e8c4e387a50b86 0x2b943c840b79b2e)) (q (w 0x2da151c5b3134e 0x1ea434982a31ac2 0x2de31485c31b2e 0x19c4082829f07fd) (w 0x306c2998116820b 0x6bc1f641178f92 0x327c1c681571112 0xde43e4850d0c32))))) (q (q (q (q (w 0x244cd80d91836 0x226214fc4d102af 0x48c47742a794ce 0xe641d088b687db) (w 0xa7c33582a687eb 0xfec08b87e0853f 0x4142688e29053e 0x41608280910012)) (q (w 0x45e3fe80e7059d 0x2c5214fc3f91109 0xb3e44282a788a2 0xe021fdc8af0056) (w 0xfec3ee43ff804a 0xfee31d8955020a 0xfec44a8a870fb9 0x4144a88105115e))) (q (q (w 0x24a44d3892a87f7 0x18a43a6874b1212 0x103e5b888ca881b 0x41445787dd07f6) (w 0xcdc0e0818a8827 0xcbc71b81868317 0x1c0e08e4b012e 0x10fc72740078222)) (q (w 0xffc07582c8812f 0x2dac4d281118702 0x19640980650d46 0xc8c35181e312d5) (w 0x17c74989ef0296 0xac4032838116d6 0x6bc465886d0246 0x1a7435e8701115e)))) (q (q (q (w 0x22fc28e86d107d6 0x196457845110da 0x133c05481670345 0x236c3c283d30c6a) (w 0x2d141f5838d0842 0x17c06c82491d26 0x53c0a587bd00b6 0x1d5c35586b7178e)) (q (w 0x21b445f80650a9a 0x6bc44a84770ffa 0x22bc22883c90246 0x196000888480bf) (w 0x135427184d100be 0x139c20988cd0fba 0xfec46584df112a 0x44202fc105115e))) (q (q (w 0x1a8c34e89a50e02 0x2e2c5988b6b0a3a 0x6bc03782b10246 0x19443688bf08a2) (w 0x137c26a84e3112a 0x1f741fd805f1196 0x22e202fc105115e 0xc0c5ce806585aa)) (q (w 0x11dc3ee84d11852 0x232c3fe84eb112a 0x416004805f0ce6 0x446296852f0b11) (w 0x232c275889509a2 0x17c3fe81050ce6 0x31ac30f8064820b 0x19623b84991a26))))))) (q (q (q (q (q (q (w 0x44433988cb09a2 0x1aec65d418789a2 0x1ea46f1840a8383 0x14ac37588d3134a) (w 0x18a46b28c5b0692 0x1364077886d117e 0x23340c3889509d2 0x233408286731196)) (q (w 0x2db2082c05f0fba 0x19b4082418786fa 0x2a0c579410580be 0x172c5f143038d92) (w 0x17c33a8104865f 0x226416a82aa80bf 0x30a40258a02820b 0xcde44a84770932))) (q (q (w 0x4b4098801f0591 0x24641f38693138e 0x37740d887570e9e 0xd2428f82b108a2) (w 0x56c1078d30803f 0x22412481d70476 0x1a2a1c0c1bd1516 0x10841cc87190152)) (q (w 0x1ef43bc80890ed6 0x6c43d287a70536 0xd242c28a2f1a76 0x147c2e184510bfa) (w 0x137426988b9115e 0x6f44a280ad110a 0x13843fe8667119a 0x1344465805f066e)))) (q (q (q (w 0x46417740a9915e 0x15fc69881f902be 0x215446985c11ab2 0xd246ee81b10eae) (w 0x9542ac83810f7a 0x199c46680a90c3e 0x221422882b10672 0x1ff40de8945015a)) (q (w 0x17c465833709c2 0x942054c8af09a2 0x22e44aa80ad8a3e 0x11dc24c8c2901f6) (w 0x94602f84d1112a 0x1ef42c382a119cd 0x160028a8b140e 0x58409686810db9))) (q (q (w 0x5c01f8cc70d0a 0x5dc1268305000a 0x1344235847f1356 0x13843fe83390bfa) (w 0xd24158851f1196 0x17c05688b90c3e 0x87a002c6fb02ce 0x264c0fc81dd0ee2)) (q (w 0x17042e585c90b0e 0xa6c40d8d3b060a 0x25640b04177917e 0x7e437d83051452) (w 0xefc7358c5304a6 0x2415884e10842 0x5dc2638b1b0132 0x7c1e0832d0f7a))))) (q (q (q (q (w 0x364698815302b2 0x137426988bf0bfa 0x187c1a4851f037a 0x17c05688b90ab2) (w 0x13843fe8667119a 0x2a445782511196 0x11f40028c6c82a7 0x213421083bb18a6)) (q (w 0xcc06a85b90c66 0x17f41e481530312 0x6f419c8483117e 0x2b445c85590c3e) (w 0x1ff433388cd00be 0x1344465825109c2 0x1ef2002c8af0152 0x34c400f81d700f2))) (q (q (w 0x22fc2fe80d90206 0x7e02f84e10ffa 0x6340b2802903ad 0x2214002801f02be) (w 0x233405688b9064e 0x232c19c84d10cce 0x94427087fd037a 0x1602f88af0152)) (q (w 0x5940af81370105 0x1ff200fc05f128a 0x137c2738895146a 0x17c26888af000a) (w 0x12c1788a02800b 0x75c03381628053 0x13ac3fe81031a62 0x251400f8029112a)))) (q (q (q (w 0x1433988cb038e 0x7c46de401f80be 0x35741ca83410c82 0x23f44dc879b095e) (w 0x309c36e86930222 0x19b445c88cd0c52 0x36408580fb03ae 0xc9400f85fd09a2)) (q (w 0x232c275889509b6 0x1264002805f0ce6 0x1344275889508ee 0xa600286731196) (w 0x17c01481150ff9 0x1e63ce88cc8067 0x7c002866d1172 0xf1c6b0836e8153))) (q (q (w 0x28ec3498c6103f6 0x237431487a90f42 0x19b4235850d119a 0x2a42b58c6503d2) (w 0x7c33988cb117e 0x34c408180d9000a 0x40e01487fd00be 0x30a03cc66d00f1)) (q (w 0xd40f4827d0822 0x13440c68c4f0aae 0x1564019801f0ce6 0x1ff4054866d064e) (w 0x1408181c70052 0x71c0af835900be 0xd602f80050206 0x14ac6b0835707d5)))))) (q (q (q (q (q (w 0x23745908443065e 0x2a0c3d48553078e 0x1bbc469827d134a 0x75c174809d0dd6) (w 0xc9c44280350232 0x7c0e388bf0bfa 0x225427484d90562 0xd2433988cb0066)) (q (w 0x2a433688cd09a2 0x17c00280290ffa 0x1f72002c05f005a 0x7e4578951022e) (w 0x22545258c9f1109 0xc943cf8d030e9a 0x6d4002801f1196 0x1f743fe80e7115e))) (q (q (w 0x22e42c789548053 0x4fc4c940338c76 0x26e43bc8beb14b6 0x17c4315862d0b66) (w 0x2854522874b0ea2 0x22142288a4b1846 0xfc201ac86d117e 0x6d4493874d1496)) (q (w 0x141c465832501ce 0x143fe8029003e 0x22ba00fc8af0fba 0x318c3ab40298066) (w 0x199c46680051496 0x17042854033910a 0xed4658805308d2 0x6bc0198b4f04ee)))) (q (q (q (w 0x199c46685030052 0x2a1c44a4029915e 0x7c4a888af0052 0x90447140298fba) (w 0x1d2c14286931252 0x9fc2a285f30eae 0xa420740338562 0x2a8a029c7dd115e)) (q (w 0x3744698bab040a 0xc8c261875701d6 0xd42288a4b063a 0xac443688bf110a) (w 0x368c26140358246 0xe0c4d880d917f2 0x5bc17c87851302 0x48c01a8b23009a))) (q (q (w 0x6bc0048477000a 0x23f45d540359172 0x1a841a28471004a 0x281454f87ed1a92) (w 0x22fc0028123017e 0x3bc45c82b110da 0x22546818323063a 0x232c00f81af006a)) (q (w 0x23343ee88af0052 0xa0c0d0402580a6 0x1ab4369834505da 0x335c0a783cd0dee) (w 0x234c35586b71212 0x130c3ab874d01ba 0x48c15884511496 0x5bc04388da806b))))) (q (q (q (q (w 0xd44428b6f04ee 0x5e443688bf000a 0x264a01ac0090fba 0xd14237851d089e) (w 0x281454f88d70bba 0x340c18e83230246 0x1401a889501de 0x23343ee886d117e)) (q (w 0x1f740298025035e 0x22bc01488cb003e 0x964e78c26803f 0xa618e83230da5) (w 0xac01ac9a11109 0x143fe81b501ce 0x13600f88af0fba 0x1bc01a8b4d1021))) (q (q (w 0x140c0d7888508a2 0x7c45787dd000a 0x11345be8db280a7 0x1b3448489c71b16) (w 0x1d343a7831d0586 0x204450a80eb0eae 0x1bc45f80351496 0x18a40d7888508a2)) (q (w 0x1446680531196 0x22bc0268483003e 0x14d40f340538fba 0x4645b18d1b11b6) (w 0x1d5c1ca86ab1662 0xd4525882501b2 0x6bc442806f000a 0x7c45787dd00a6)))) (q (q (q (w 0x3782026c02b009a 0x15c428d87650a86 0x22e42e1872d0726 0x29fc27f81db15f6) (w 0x17dc238846f06f2 0x256c24584910bf6 0x232c43688bf134a 0x6d401a83c90dc2)) (q (w 0xc6c190889501de 0x1446a874d0e72 0x1d340624053912a 0x14c4a8405f8d46) (w 0x225445786e11196 0xd2c2fd840280a7 0x2c744dd8b990eae 0x225407788bf0a3e))) (q (q (w 0x13402988af000a 0x14e31d87dd003e 0x23ac5388b570a89 0x1144351870f0e9a) (w 0x22bc0d78052810f 0x3bc14f40538fba 0x22bc3ee8895003e 0x2fe4ad8d1c8153)) (q (w 0x304c2d884710242 0x2e6446b874d1d76 0x147c58e80f5121a 0x18a405483c9035e) (w 0x22fc46680531196 0x1444a80ef10da 0x1f7400f804d115e 0x140d7803480a7))))))))) (q (q (q (q (q (q (q (q (w 0x225407788af003e 0x48426140358fba 0x101c3b783690892 0x11c423784ff0c7e) (w 0x122c24885fb0be6 0x3bc4d2895b1212 0x6bc02f80a9835e 0x199c46580350792)) (q (w 0x14026889500a6 0x22bc3ee886d117e 0xd1454b401f803e 0x1d5c1e6807f198a) (w 0x1a8c355890919ae 0x3ac15881231662 0xd60d7806f01ba 0x2334026c6290049))) (q (q (w 0xc943ee80e7000a 0x19b400f86731196 0x192029c01f0ffa 0x232c3ee80658222) (w 0x14c00f84fb0ce6 0x702029c01f1bf6 0xa14248802906fa 0x1a8c35089a512b6)) (q (w 0x1fe31480ef004a 0x30e1be8a21030d 0x1b5c248837d0549 0x1b7437282851366) (w 0x29e437540c581de 0x2ddc6b28c5b0a56 0x232c07788bf00fe 0x1f7444a801f0ce6)))) (q (q (q (w 0x14c4668005110a 0x522029c01f0cda 0x1e6c34981ab02fa 0x190c35486b10f42) (w 0x14192824f124e 0x19203fc6290fba 0x1fc032c7fd09f6 0x7c33988cb0fba)) (q (w 0x1fc073806480ff 0x1f7403786731196 0x7c6fd801f110a 0x122c2388b6880cb) (w 0x26944ad828509fe 0xac407786a30d42 0x72c348839a80ff 0x474062898309fe))) (q (q (w 0xac403f88eb16ee 0x3bc33f8323063a 0xd2c179407f8c52 0x11bc0f8821b1742) (w 0x24a4245880b0c7e 0x1a8c350895b1212 0x3bc33f8323063a 0x1443688850c52)) (q (w 0x18fc38d81f0818b 0x24a43cc865911c6 0x40e31487291366 0x111c33e8db3137d) (w 0x12442a3837d0b92 0x63c08d81210206 0x2d2c47581930322 0xc7443688bf018a))))) (q (q (q (q (w 0x1f7407788850cfe 0x232c0328895000a 0x7c6fd801f0ce6 0x24129405380a6) (w 0x316004863680cb 0x2b6a081c00913f5 0x241ba410b8012 0x45e0048aca822b)) (q (w 0x133208dc0091509 0x2425f41218012 0x52600487c8827f 0x2a920a9c00915bd) (w 0x244ba41618012 0x5de004831482df 0x65a004c0090091 0xb5445c8b3f08fe))) (q (q (w 0x232c3ee866d119a 0x3592024c01f0ce6 0x19b446680490a1a 0x7c33988cb0fba) (w 0x1263708894803f 0x22e200fc01f00a5 0x152c30f874b0386 0x23340eb851f18a2)) (q (w 0xf8423b866713c6 0xcdc02584f3027e 0x22142288005112a 0x85a025c01f128a) (w 0xb2c0bf825f01ca 0x146c61840538562 0x14c190831b042e 0x24a424585f308de)))) (q (q (q (w 0x1d2c34986b312b6 0xdf41bd87570e9a 0x3c422889af0a9e 0x21b445f8005035a) (w 0x255444288af0ffa 0x12e457804b0c76 0x14e436f8121002d 0x277c62884b109e6)) (q (w 0x152a029c61f08ee 0x22e402981ad0e22 0x1428f8349015a 0x193c4428451003e) (w 0x28a2029c895115e 0x151c3b581ff0ca2 0x1dd44d985110082 0x151442986eb0e1e))) (q (q (w 0x319c39c8abb0dca 0xeb2020c0f108a2 0x1c241bd84911446 0xc840788e571326) (w 0x351c19540e58636 0x146c07241219cd2 0x24a410b40e58a22 0x9fc1bd874b08de)) (q (w 0xc84072875b0a8a 0x48407884510082 0x22fc00284a1015a 0x14c31d888510da) (w 0x18ec0258955115e 0x34240eb40418ffa 0x187423b82fb0252 0x75c07d8d828097)))))) (q (q (q (q (q (w 0x3960d6826880a7 0x22bc44284511196 0x143420d40fb8ffa 0x12c5ad8c6b01b2) (w 0x232c19280050252 0x7c0d684770c3a 0x14a025c7fd115e 0x7c23b804b07ae)) (q (w 0x233444288af08a2 0x104465804901f6 0x6dc45c40418ffa 0x152c3a5892900ee) (w 0x12600f851f000a 0x31c0b2803103ad 0x1ef40e282490e62 0xc6047844308ae))) (q (q (w 0x6b4018804912a9 0x10445787fd128a 0x2542024c63b003e 0x22bc02488b9015a) (w 0x255400f80410332 0x11fc49240498c76 0x8640f781d7002e 0x96c04783c90582)) (q (w 0x1d5c5e680568097 0x143446d854b1346 0x1412d82b10096 0x3c400f8031011e) (w 0x394466802b112a 0x7c4a28031035a 0x16c41e2404b864a 0xf3432186470026)))) (q (q (q (w 0x1a4c3af879b1542 0xc944368c67101a 0x22e4025806b112a 0x12e00f87fd000a) (w 0xa4401880e51199 0x7a018c01f128a 0xc243c24053864e 0x14e02981851766)) (q (w 0x232c02583b50062 0x22bc3fe80410092 0x10629a82ac8063 0x18a432180d10f1d) (w 0x1445c866d119a 0x8ca024c6731196 0x9f40f4404b8492 0x225406c83d7176a))) (q (q (w 0xc9400f86b5184e 0x18a4321879b0d26 0xc94024866d119a 0xc400286731196) (w 0x147c23040318ffa 0x221422880050093 0x22e446685c3115e 0x57c07b808280af)) (q (w 0x20c04d406b82c6 0x25bc035813703ae 0x7c01881bd0286 0x1b415080a280d7) (w 0x20e33388ca80ef 0x256c4848a83071d 0x6546ae86eb0dde 0x28e2288cf90a9e))))) (q (q (q (q (w 0x67c1b3835d1325 0x202c1e6877b033a 0x1de46ae892f174a 0x234c4ad890919ae) (w 0x1d5c3a6874b0ea2 0xac410084510146 0x75a051c8950106 0x41c23b8c5f13c6)) (q (w 0x7c01881bd0c3a 0x21b4002806b0146 0x221445c88af117e 0x2b4035405780ae) (w 0x253a051c8af119a 0x12cc30680b3042a 0x5640b782c107b6 0x187407c80f71a62))) (q (q (w 0xc40de84fd00d6 0x28c0208ca10f0a 0x7c02b83c91172 0x1b2c28689688167) (w 0x16c23f8225124a 0x115c059815d1ace 0x6f400281b10542 0x1ac00f80310402)) (q (w 0x22e445780570146 0x22c0a98b9a8167 0x1e141c280b30f7a 0xf2401880411942) (w 0x22e402b80a3003e 0x1dec2ff854a8083 0xa8422b8bdd0572 0x2c3de408b8362)))) (q (q (q (w 0x1de44b383cd0116 0x1bac37786f11212 0x75c4978d31137a 0x1402081190272) (w 0xc404181bd10da 0x28c457806b003e 0x19f2005c8b900ae 0x2a020c131025a)) (q (w 0x2e45c806b00f2 0x16d202bc5d500c9 0x1de46d380db10b2 0x1d2c3a881311252) (w 0x17242a289190066 0xd24024851f1472 0x12622888bf10da 0xd8c2868b8100c1))) (q (q (w 0x1bc4541896719f2 0x11c466282e70dde 0x122c0ef846b08de 0x256c4d284510592) (w 0x24241e682b119ae 0xa741e5801c80f3 0x144c4c983eb00c2 0x2a0c4b38cf906c6)) (q (w 0x114437786f10d92 0x38c6628a29003b 0xf34405807901e6 0xac44ad890919ae) (w 0x1e618e8d6e80c3 0x1d3467c87c70a9d 0x22e15884510dd6 0x33140e980770f79))))))) (q (q (q (q (q (q (w 0x122c164847103b6 0x6415888bf10da 0x331400e82ec80ef 0x75c00c807701c6) (w 0x1841e6880b0232 0x256c4848cd70306 0x21b4002808b134a 0x187c018801f117e)) (q (w 0x225445788850016 0x66465806b0562 0x1043ac8a1706c5 0xb2423781df1326) (w 0x10636982b10916 0x369c662801d1785 0x1b4c02080f301c6 0x256c4848cd71016))) (q (q (w 0x153a00ec2b1134a 0x743a68cf9032a 0x1400c833f068a 0x114403588bf10da) (w 0x232c44a8885115e 0x28e40fb88cc8033 0x267c08384771196 0x22bc228800b000a)) (q (w 0x7600f8031110a 0x225402489510031 0x22140bc8005003a 0x7c01881bd115e) (w 0x1704181401980d6 0x1a4018401d8ea2 0xa2020c019003e 0x1ea432181d11bc6)))) (q (q (q (w 0x1bac469890918c2 0x11ac257811905d2 0x15ac34383bb0a5e 0x190a024c2b10c52) (w 0x242417483cd0142 0x1e840ff88d30d26 0x18a446e89ff0f52 0x26a030c3490562)) (q (w 0x118c545807d06b2 0x14340f48553013a 0x225402484f100c2 0x232c46683490082) (w 0x1403586730cda 0x6fc00588bf10da 0x6600f80310032 0x2c00c83b500a5))) (q (q (w 0x1444402400b80d6 0xe4c1bd87510a36 0x147c0d783928033 0x36c6d9401f8b86) (w 0x1d2c1d089290cfa 0x1bc5258bef104a 0x6bc07580dd08a2 0x224442d888f07f2)) (q (w 0xc643c803b051e 0x1dec14e81fd1419 0xc601887d08083 0x11442a78019135d) (w 0x12656684908033 0x1a4c469820104e9 0x1860d789a080a7 0x1a6158820107d9))))) (q (q (q (q (w 0x1f92035c1410015 0x11dc2288619035e 0x20b4480882080ef 0xdec38e82410a8e) (w 0x146c28889a512b6 0xcc04380c30092 0x22f444781210562 0x1bc54681b5116a)) (q (w 0x2262019c5fd08a2 0x170c2e2895b0a8e 0x29c438a870f0b42 0x46409384af072a) (w 0x1bc158820111de 0xac41208d5c8093 0x234c3498779165e 0x14342a287570ea2))) (q (q (w 0x6d401980410092 0xec228806f151a 0xc444c40338c76 0xc407780328063) (w 0xd2018c66700ee 0x18407788971122 0xc603b80310bfa 0x1f8401d80ad0fad)) (q (w 0x14035866b0062 0xec1f740318016 0x222401887cf0016 0xc6005866b0062) (w 0x19c449c831f1165 0x44427b884c8067 0x19d400540358a5e 0x2cac34982b28093)))) (q (q (q (w 0x27443af879b03ba 0x18631489270c86 0x2c01880490065 0x190c549879a8067) (w 0x1f0c49c83250c52 0x207427d84f90232 0x1f5c3ea80350292 0x1f543f0813d0076)) (q (w 0x1ac01880050066 0x1d9c5b240338016 0xd602982010e66 0x22cc44685c315c2) (w 0xec43188ab1152 0xc403580330ce6 0x223a024c00b000a 0x17f445a88bd00fe))) (q (q (w 0x2264077806880a7 0x1bc01d805305aa 0xc400280491272 0xce019800b00d6) (w 0x2c035803b0405 0x221a019c0330fc2 0x21fc3e7867305aa 0xcc43e88890076)) (q (w 0xee4019c00b0062 0x2c01986690062 0x1e3a018c00b005a 0x2a1c447403382f6) (w 0x24dc4e5813a8093 0x143408c894680a7 0x1a647e89d5125e 0x233c01d80ad1175)))))) (q (q (q (q (q (w 0x24ec035800b0ce2 0x2dc445e40778016 0x1794528882680ff 0x18fc16486d70b62) (w 0x1e3c36e8341166e 0x1a47688cd30b9e 0x17f415885c30c52 0x141474d40698402)) (q (w 0x14c4008b8d1a26 0x29641c385690b5e 0x1a4376803702ae 0x186401d848300fe) (w 0x14f431d82b10792 0xec02488bc80a7 0x209c61588188093 0xb2427f85e5105a))) (q (q (w 0xd0410085fd0562 0x9401485c31da2 0xea2034c6290b9e 0x24bc6de85cd024e) (w 0x1b7447e89b91252 0x170c014870300d2 0xa631480250b9e 0xa42d18033166d)) (q (w 0xa615884a10c52 0xf2449780a90dd5 0x12401488990246 0xa61e4861900a6) (w 0x3640778a590209 0xc400580050052 0x1f82014c07700d6 0xec01487d7015a)))) (q (q (q (w 0x22ca014c06b0016 0xec00a88a905aa 0x17f44558034802b 0x295c2e1867501de) (w 0x284c00a810d0b22 0x2c00280770052 0x452002c03100d6 0x19ac002401588fe)) (q (w 0x16005802d0016 0x233400284811145 0x358415189928017 0xa62eb879b0d26) (w 0xc61d185270fb5 0x1a52019c0830015 0x37474986f7073e 0x1d746a7842f07d6))) (q (q (w 0x21b409584510a82 0x144518885117e 0x12633688ae806b 0x138c0244035806a) (w 0x10a01ac03500a7 0x35e43bc86a91012 0x1b8c37288fd11ee 0x4ac6138a550dba)) (q (w 0xe7c34681348087 0x1d740a388fa80d3 0xde40348e9307d6 0x4ac02180d9093e) (w 0x221445f886d08a2 0x1445187dd09a2 0x4ac073823080d7 0x3a4a03bc0051146))))) (q (q (q (q (w 0x1d1c25480431c06 0x1d142768397088e 0x4ac45f886d00ee 0x221403580051146) (w 0x23e2021c7dd0906 0x39643a28397088e 0x21b4021806f0336 0x120c0198885117e)) (q (w 0x228c3ee812b0562 0x2c01a8053000a 0x12201ac7dd0066 0x1400588a30a32) (w 0x28f414c822c8087 0x1bac37889a50d52 0x128c652820880a7 0xbac6ab8345035e))) (q (q (w 0xac422884e300a6 0x124191831d0256 0x22fc43680350086 0x14442800b1146) (w 0x12201ac0330fba 0x2c019803509aa 0xd40538048806b 0x2c45c80330c76)) (q (w 0x14e002856c806b 0x22bc02981af17f9 0x1f7409580350066 0x2c33680051146) (w 0x204c060838880d7 0x1a4c47b8ccf1af2 0x4ac3ab874b0d56 0x2eec0244077863a)))) (q (q (q (w 0x22fc436804300ee 0x1f7401a88850016 0xcc03580051146 0x10c3898048806b) (w 0x1f7400288a30016 0x225201ac885006a 0x228c46587690002 0x19b40054001800a)) (q (w 0xd43ee8001115e 0x600288a31612 0xfca01ac2490475 0x28f474f40438ab2) (w 0x1b5c5d586830de2 0x11943c786dd04c2 0x18a415880eb01ba 0x16ec1a083470a2e))) (q (q (w 0x274c4858bba8093 0x95401a406b89ce 0x377417787bd03f2 0x138c3d4840d11a6) (w 0x21b451c88dd0692 0x3b2c45c8417117e 0xac428b888508a2 0x335201ac0051146)) (q (w 0x2243de88dd1292 0x145c4428001006a 0x287a01ac0051146 0x17bc2f684bb0b8a) (w 0x198c2ec804680ef 0x1274301847b022a 0x10c402240479a02 0x11e423d81150022)))))))) (q (q (q (q (q (w 0x11c731849d0023 0x56c00283df0216 0x305a022c001020e 0x112023c3531592) (w 0x2e43de8047016a 0x1ff408380770536 0x16c26884e309ce 0x35d41ea854506f2)) (q (w 0x23dc54187790e96 0xe7413281a90e76 0x22fc43688b90aee 0x105c01a88cd0002) (w 0x228c44284510a7a 0x190a022c483000a 0x1d2c48488f717a2 0x5a03bcbbb0e9a))) (q (q (w 0x160c65e820f01a6 0x129423582550ab2 0x1d2c1e888f7072a 0x186c2288cd50362) (w 0x83412a823a80ff 0x20e12481a70216 0x20c03fc07f0f79 0x1ff40de810702b6)) (q (w 0x14451807709ce 0x26403f40838002 0xd3c60b810b031a 0x13440ad8b170106) (w 0x139c3fe81bd020e 0x400288a300ee 0x844115856280ff 0x17cc00782550ab2)))) (q (q (q (w 0x1d2c48488f7094a 0x2243de8cd50e9a 0x41c0de807f00ce 0x1dc26884e70ffa) (w 0x228c4428001008a 0x3e01a88cd000a 0x3c44a84df00ed 0x2514019888500a6)) (q (w 0x3e00288a30002 0x4c32387af0edd 0x23dc484872b0e96 0x337c56a80f30e6e) (w 0x14451851909be 0xd61e4802b112a 0x16a2007c033001e 0xb12022c9a71266))) (q (q (w 0xe5c60e8427043a 0x138c0228cbf0b92 0x18a41948077082e 0x29ea033c4510a2e) (w 0xa840d88a61003a 0xc2a00ec45100da 0x59c4c98293067e 0x3140c4804504f2)) (q (w 0x198c04c83590c4e 0xac421085d304da 0x354109407f8c36 0x110408581bb0312) (w 0x13c6f885870baa 0x6f430d807f0d16 0x45a03fc35f020e 0x30940c58189061a))))) (q (q (w 0x18d4265804f1be2 0x4404b85370d16 0x1c731861b0ab2 0x22fc436807f06be) (w 0x6f42ac80051146 0x2b22003c001020e 0x3022008cc1706a2 0x44003869b00e2)) (q (w 0x6f4083801d0f7a 0x138c05384e70ffa 0x146403b841709a2 0x156403388cd0c36) (w 0x21b415885731172 0x228c31d8001117e 0x2214228853d000a 0xf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644243509),(1,136353737678900),(2,1761333),(3,5030532813638759697326057447563286),(4,574460400068223070638363279400),(5,17047683125),(7,9150021942712698470422),(8,631415918003112234862741979281),(9,1711436583985127484),(10,118211661054084),(11,9798992004),(12,21104009724252520777973577443891740692),(13,563003285574361113),(14,609136323132855062247726456849),(15,38387195238943407558828052),(16,1253428),(17,2804229396311583113222),(18,4612235508163488948244),(19,567635518703615654761033194116099912826885),(20,1393962650982297069066432189158415471860891668),(21,16644743369),(22,2039961),(23,1531277205459083332),(24,4686022490507453284431),(25,16644014133),(26,74960816970227923833757718),(27,139649050722388),(28,574468258676400430279296196660),(29,2040039),(30,20771276762516662503198412539448115232),(32,463914745238724616),(33,129757875568680),(34,4612235501565949354025),(35,77077138428100542385520785),(36,172884213733461341704739432225991085465621),(37,6789149506832943874088),(38,4686035995257209266196),(40,7140255016105331658526279252738073),(41,136345952182325),(42,58488181990143065298188617976775966749),(43,1148549312122667180),(44,69293270692442990413374057413527879684),(46,15237582618668124790806),(47,1029998152798707368943816015897),(48,21104029996760417504036330792485724180),(49,18135842833758628912242693),(50,12483674284),(51,172884213733446483401436949795904655007766),(52,3579091736498281152519),(53,38388006895683749485649949),(57,1116972981668618280),(58,1012719580152844824450391343129),(59,309514329740872988339036717078),(60,309517956370694817696423780398),(61,110510113611816),(64,8701846998428679695807542055927833),(66,9187487424849319223369),(68,84122371432488),(70,110510650499112),(71,110511187370024),(72,16711139424),(73,436899747497435161),(74,16712015912),(79,136905707946024),(82,1144041313375207625),(83,1135034113918247005),(87,136902620463176),(88,8302016735000147902566),(91,11602063187185789368881088565024489938038848552980),(93,968391031362994228),(94,4686036001306805059625),(95,567611759361705387738036258646578765545476),(98,140204578291884),(101,129660319644891343849947155),(102,479164098140097501676431540513022643798041),(103,309517049491786097645614063637),(107,136904231075936),(112,139653412601943),(122,948294110205872270800473817113),(126,86321663098932),(127,117111478526099),(128,117107988783156),(129,12685000756),(132,37783433305404295186980889),(135,66497856775238581174181940),(137,117108525670452),(141,959376132037197876),(143,1657384043413102665),(151,1108009218089869447),(160,16711868456),(162,38388006922706997457100825),(170,4686036001307006468173),(171,75263749806794124657696793),(176,8560248631284561641524),(180,16711139430),(183,968384434159108228),(185,1531271707766267929),(186,9187478466036428816584),(187,9298280526568308015156),(192,15053115179580162408514),(203,1144041313375166610),(210,3468267136524231065622),(211,7010609525905182302248),(230,6287809446716622969688733140688914),(231,3800466176181677662233),(234,1010265461440143035058579062816),(236,227057674862689),(240,1315079681447624741),(241,1315075283132653572),(242,7707625162204890013832922853056516),(245,61147043699233844846019327730840354857),(246,8560307180824805031988),(248,38388006958742391747002426),(249,11611185204),(250,11074052148),(259,172884213733461341705034701739357238632473),(261,8744801627218558124072),(272,140204443901992),(276,959370085729984564),(279,11879686184),(281,6789194543930004275240),(282,8560118009300832780328),(283,1843414),(284,11879702568),(285,8560118009300832550952),(286,8560118009300698333224),(289,110510717607976),(290,3210116313280722411545),(292,11879456808),(293,136904835670056),(298,15638257704),(300,114861530230045052840542253),(301,15638011944),(302,1013428127953821748),(305,4021673968383801278492),(306,103372308125991632708026390),(311,959367886706810932),(312,202323562160225),(313,138554371514557),(317,16711622696),(323,12415565864),(324,136901613223976),(325,1044959371517657128),(326,75263749797780328735481897),(327,1035944471051493460),(331,1540284404982276118),(332,93097618525725993520513029),(339,69825498521625),(340,16710942744),(341,14227914836),(346,1135023664799686749),(349,12550823988),(350,12013690932),(351,76776087812551869449257115),(358,136353804181589),(359,1117002667274280985),(360,12102181115021880770585),(361,227055258755097),(363,15385147566806989971524),(364,136903560470614),(365,846777896962129972),(366,309517956481375282138479706141),(367,828760198978109492),(368,846774597487591476),(369,846777896022474804),(370,15237506057473788264511),(378,16711622708),(379,240188780772654411993527296020),(382,1873550777474326545),(383,127007888285736),(384,9076766475296462413959),(387,170428396429334),(391,136903627710504),(393,136904768676024),(395,136905708085288),(408,1121513415471693864),(409,15033171992),(410,16980090932),(413,139100905775156),(417,210015244501051),(422,1121531560635858984),(426,14362550358),(432,27808430027330176501858324),(437,11073388584),(438,8560194574892410216488),(440,8486466100308254302233),(441,3732359554130909231241624115912721),(443,15385652018895737552981),(447,1040448075577327656),(453,193520556761105),(456,1477224113386102791),(466,15385602461157894611029),(469,4686022494356817559590),(471,119695093600579740726640644),(472,101165606944820),(478,13577366631639259914281),(481,1396172512689463321),(486,1711436584052023349),(489,554659404659050865896937603208),(492,153933574250504),(494,66498779315121293119135889),(497,63473212974266446627939200879198322732),(501,15053020595190753755202),(506,17614360255191490793514664174337335317),(510,8560212598639050236040),(512,16712122408),(514,114860939934234693262360653),(516,15385147574503101579341),(523,4612122919274396909628),(533,10920936402532599889945),(538,12684861492),(541,4612149942521160179785),(550,114860054490519153861533704),(570,38388006922706997926920272),(576,1040471),(595,1062184593451192374615928389652),(604,31133418946815949248544841),(605,812186593374775202268605653062),(619,7708083209994834683936434410405892),(632,1117016417478754461),(675,841831266642862133021270769670),(700,1544788003401547784),(706,572013784035098656),(711,572013784034877465),(722,210023767433310),(723,572025879065714729),(731,4686035998007800537108),(733,4686035998007800348697),(735,138554371571884),(743,572024229797994543),(750,309514329408777521576945041428),(753,3449175),(757,136903559970902),(766,67),(809,1585320401322582033),(813,572025879065714726),(814,38388006895683748143300637),(818,1135034664614502596),(830,1787965337157812228),(835,1040455223410835663),(839,3800452665382795550742),(841,3547445),(843,3350797),(846,14352044320389790793794),(852,3514649),(853,3547417),(855,3350811),(859,3547423),(861,3252517),(868,3481897),(870,3547433),(871,14499618272979467206722),(872,14942340130748496445506),(884,8523538517),(891,14647043593583743614985),(895,3252549),(899,38387453493360439626801177),(905,3800466180030908145689),(910,14610298737421724516418),(912,37783433354946641343520793),(914,7859141725703172726920),(929,1261061224729354257),(937,3579060196456140087321),(942,3579060206902842753046),(944,3449191),(948,4612122915425703338009),(956,3481969),(962,136354073264332),(984,1121513418694115409),(985,32039670540121858879045636),(998,1477234008990973960),(1005,38387896242240905932324934),(1012,9298280526568509481108),(1025,210015244632123),(1029,14021056788617746817097),(1045,574471886228703599404045074567),(1047,4612122919274396745760),(1048,38388006922706997926600733),(1056,238048294379556),(1070,15053020599039849799746),(1077,1720545490481430553),(1081,4685909893919564873760),(1083,170428463259667),(1104,93096475552692756623466521),(1110,12618144956902162350105),(1122,9187591054926795743357),(1129,3547447),(1134,210015244755038),(1147,3383639),(1149,3579060206902842671112),(1150,3383607),(1151,38388006895661207953580057),(1153,2287634973514098982932),(1156,3416445),(1158,37783433354953239219109920),(1159,154484739457046),(1160,10330613578271906013204),(1161,11474446831480069406758),(1162,436896998315434009),(1163,3468379716618840866835),(1165,1022420481855488052),(1167,76169705905376451137118295),(1172,3383679),(1179,11363757328498918924313),(1180,138555176222816),(1181,16711123040),(1182,1139527817807241268),(1184,31133234447846165530746900),(1185,16711139452),(1186,12416393256),(1189,38387896242242555669512224),(1193,16644030588),(1194,1032316),(1195,3800421132488621236246),(1197,3416405),(1198,262474421489161483201370275844),(1203,3514721),(1206,4686036001307006148633),(1208,8117535783463230349364),(1215,210015244755047),(1218,136905774579798),(1221,3023207),(1223,11437445244293854076953),(1224,70427788251386837885681716),(1225,262470492037476332793191841836),(1227,103912170749980),(1228,959370087072161844),(1234,3416373),(1235,1711436586065240109),(1248,10330559500991047294984),(1251,3449161),(1252,8322211925),(1268,3210102802481169088534),(1269,136903425769556),(1274,8302025711409318494260),(1276,3137847),(1280,76170813038785297184989271),(1282,3394583749617892139028),(1284,1135034664614461636),(1288,1589839394113216572),(1290,37783433305410893599178784),(1298,1585336894332993561),(1301,1477220814515544081),(1303,210015244632161),(1305,93695662009124756369096708),(1308,572025878663102544),(1310,3514711),(1311,3468379744108309430294),(1313,15385147558008749203492),(1316,37783433354950489835978772),(1317,1585320401322975264),(1320,122408425186410819356295234),(1329,139104865665236),(1330,574472488588427835350440443989),(1333,463918595072901145),(1336,12101501001654193168409),(1337,170432825442329),(1345,3481929),(1350,29319845686869884097691656),(1352,1396172513494769689),(1354,1720444882952634419),(1358,14508622639543973983731720),(1367,1878069772278399068),(1379,1112492474402897972),(1384,1108009218089869510),(1385,486428896494166033),(1386,3468402264857574031380),(1388,38388006841633956014825497),(1392,8264825944947502260245),(1403,106397573627091220791820296),(1407,1044959371853865012),(1409,1035945576267300947),(1410,9076843046387410083975),(1418,69825498578969),(1424,1720444885033402430),(1432,10330505466592283009046),(1433,170428463464473),(1443,12987070831176628543513),(1448,9298118361792853803060),(1453,76170591758968490734878868),(1459,563003284903133216),(1461,24181209923189713613799432),(1465,572025878662660121),(1468,119688342092277903713206338),(1475,3468379719917845553172),(1478,121510330744989),(1480,1135030266232430748),(1481,53332153114649),(1487,38387896273767753061204000),(1492,76774168810668620150808601),(1500,119859250946199),(1501,1585320401457348681),(1504,4686036004056188289104),(1520,136905708085432),(1522,124255820685381),(1525,1612345298024783945),(1531,4685936918815998025753),(1535,135805256892580),(1552,4612122917624860639254),(1561,10330568523584135995417),(1562,12544222866020157857817),(1564,1720444885033271343),(1567,990909029500035205),(1570,1117016417478811854),(1612,138554371571901),(1621,10330559509787341668357),(1622,16711950460),(1626,463918595274326057),(1627,572024229798068262),(1640,1261055727976554521),(1647,188022998622293),(1653,1860047126156558374),(1656,14093884498193163231319),(1657,10920936384940078211079),(1658,14093884498193632993367),(1674,1540282755445891091),(1676,76171440372250674405605533),(1680,89471283784231328468238340),(1686,2576128491667288936085707345477676),(1701,170437120811061),(1706,262470492295739760873408970758),(1711,1720444885033345086),(1717,136903627710648),(1719,37782953658532082238308398),(1727,188022797295635),(1739,1720444885033345118),(1743,227055460081702),(1746,1585388571379499040),(1751,9076843046387410583591),(1752,17614360255194815450199064448174727207),(1754,119688268305299409180672066),(1760,911234490275600572310266429481),(1767,609131486839280781825302331417),(1775,15089819494548301324294),(1777,1720444884831682607),(1779,1116978479696093205),(1786,309514329408786528776199782420),(1787,262463237744567271133242507268),(1788,136904633729126),(1789,16644841598),(1790,16644841596),(1796,70126184003803232857030790),(1800,170435509895190),(1802,2535563671855448907461402672087084),(1803,16912449632),(1836,436896997510029337),(1838,1265564827779670048),(1842,69825901289545),(1851,1117002668414541833),(1853,463918595072925721),(1854,463918595274252313),(1856,8486204919017993150497),(1858,10920688686960707051525),(1862,1720444883556851799),(1865,15089733919008555704326),(1870,3468379728164182761491),(1883,9076811512392852299977),(1886,4612122915423555657753),(1893,572013784035156041),(1898,1612349146650976263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2592513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x221445f886d00cd 0x13e00288a3119a 0x22141ce857904c9 0x1c0b240679146) (w 0x6f426f8895020e 0x146403b84e70ffa 0x400288a3110a 0x1c5c0ef8840800f)) (q (w 0xde403487cd0cfa 0x5c064847b093a 0x743de807100fa 0x1464000886d0ab2) (w 0x186c02d80051146 0x23ec033871d1172 0x1ff4083800700b6 0x138c26f84e7112a))) (q (q (w 0x146420b807709a2 0x21b44428451009e 0x3c0198001117e 0xcc01a80051146) (w 0x1409988a2800f 0x284425c4007800e 0x1c3a007c4510a8a 0xfdc1e940359486)) (q (w 0xc440328bb9052a 0x9240d3809902b6 0x68a027c1bd0112 0x1d5c4c986b70156) (w 0x1ef40d8838b0eba 0x6240c68167009e 0x13542718895020e 0x22fc43684d109be)))) (q (q (q (w 0x14640de853d110a 0x15646d782ee809f 0x18fc6b7834504aa 0x17cc1ca83970c36) (w 0xa5c25284a91172 0x234c48488f704ca 0x2eec3ab874d0e96 0x21b41588133009e)) (q (w 0xc7400588850632 0xcc19287fd0646 0x14640008945000e 0x732027c0051146) (w 0xa84113822503f6 0x156400e406780da 0x4cc34788b90c36 0x221400288a30a32))) (q (q (w 0x31200ec00b009e 0x174c4c9866304f2 0x198a034c61b0842 0x1e1431a817100ae) (w 0x186c45f886d00d2 0x37046cf877280af 0x1b3c4c9876d03f6 0x15c26587850842)) (q (w 0x440c4818d0132 0x18f4053810707ba 0x21b426884d509c6 0x18ec3278319117e) (w 0x4645c8519037a 0x7ec1cb8d6f03d5 0x367c3bc82970952 0x2eec3a5875111ee))))) (q (q (q (q (w 0x743de801100d3 0x21b428c81330d1e 0xc74005864f0002 0xcc19287fd0646) (w 0x114400288a3000e 0x19a008c885009e 0x234c36688f71afe 0x761c587570e96)) (q (w 0x1dcc4c981fb1b3d 0x132c29b85ef0842 0x2641b280570536 0xf740c4818d008e) (w 0x138c31e80a7020e 0x22fc43684d109aa 0x6f4451863b0a7a 0x743de80690632))) (q (q (w 0x21b4099868f1172 0x2c3278001117e 0xc943fe8323063a 0x1445180070066) (w 0x44442804f08a2 0x46015800b80a6 0x7600288cb14c6 0x1ef44698d4b034d)) (q (w 0xc6466f83730e7e 0x225426f80051146 0x2c4a2808f0e4a 0x1c19287fd037a) (w 0x28fa000c01d0002 0x11b426f8ad5019e 0xac40998011112a 0x1c00288a3117e)))) (q (q (q (w 0x6000801d00a6 0x140008237115d 0x158c11785be8003 0x139c50a4007847a) (w 0x3b2c3f7400b864a 0x21ea008c7f71002 0x7645387f300d6 0x197445e800f1111)) (q (w 0x74008832509ce 0x3e000803b000a 0x1fcc43d84510015 0x229400e85170c52) (w 0x3c500400b914e 0x2c000803b0a2e 0x3af4467400f800a 0x2c008800f0fc2))) (q (q (w 0x3e000803b000a 0x2a00ec6710001 0x2e3f987d3036a 0x1f82007c01d001d) (w 0x6d474087cf1d96 0x140058011001e 0x2e00e80010076 0x21f445980851135)) (q (w 0x2e00080050016 0x2e005802d0001 0x2e005866b0001 0x2f82007c02d0f85) (w 0xac447f898505b2 0x19c445283550fa6 0x460058001000a 0x152015c5171285)))))) (q (q (q (q (q (w 0xa0449487570b4a 0x2e1c48186a10d56 0x4ac619831b0642 0x18a019c0e70ea6) (w 0x174350404783be 0x17f4019404f8296 0x14e01687d88067 0x1f7a02ac02d0fc1)) (q (w 0x400e8057805a 0x44000802b0066 0xae3388056803b 0x19ac000801d036a) (w 0x145c418401d8002 0xce75e82a900aa 0xca02ec02d0fa1 0x4400e80010cd6))) (q (q (w 0x2fdc33588008023 0x13a00ec03b0fee 0x19c440087ff0092 0x1fdc095801d0cd6) (w 0xce3fc87eb0076 0x2031c9670199 0x1fcc0008033001e 0x365a007c011000a)) (q (w 0x145c3ff82eb13f2 0x8ec01b867103f2 0x234124836d0cd6 0x4ac00e824b04f6) (w 0xec3fb82b1122a 0x6e43d5802d0f86 0x1fcc007802d0f86 0x2c00080050022)))) (q (q (q (w 0x269449b893a8017 0x1fd466882b10d46 0x1400583331136 0x19ac453400b8002) (w 0x4633a8000801f 0xd543e9400b8016 0x24a41728d5e803b 0x149c6b740338b86)) (q (w 0x365c74688030c82 0x1b7434989290f36 0x170c15885cf058e 0x88402a40378c52) (w 0x1df408f899280cf 0x18f418e8323040a 0x27a425384e909b2 0xac40958941048a))) (q (q (w 0x22ea034c39d08da 0x15a035c03b0ce2 0x24ec33889430b1e 0x199202bc00100d6) (w 0xe1c1f484970c1a 0x1b661f828c80d7 0x81c01480790049 0x5542e185110a36)) (q (w 0x9631485cf08a2 0x9423a84d5016d 0x18a42e7845102aa 0x12ec18e8034804b) (w 0x1bfc2d98d6f03c6 0x2de41fa8bc10d7a 0x144428d820714a2 0x18a42e7845102aa))))) (q (q (q (q (w 0xfd41ea402981d6 0x1e8c26a8147138e 0xa46cb84751296 0x11443148155004a) (w 0x15c44f885f001e 0x21ec000803b113a 0x125a007c483000a 0xa6301863b1a32)) (q (w 0x3c125834d070e 0x2c002889b05b2 0xf8a007c00100ae 0x242449489a71872) (w 0x2894610874d0e96 0x18a409281af0036 0x22a443f84510a2e 0x401d8867116a))) (q (q (w 0x257201ac057001e 0x4ac4568299052e 0x101428b8d150562 0x1a4c48485e312ce) (w 0x1e843d187a70d56 0x3b2c67a88810f52 0x1c62e186290a2e 0xd40388e6510f9)) (q (w 0xc5a01ac057001e 0x15c0058035118a 0x146400740358002 0x3c01a81690e26) (w 0x401a80af0002 0x38241d98b8c801f 0x3fc121806b07ca 0x1ae125803b070e)))) (q (q (q (w 0x15c31d8005001e 0xd406b80010016 0x13541fa400f8002 0x29c457b81511496) (w 0x1b9454186a912ce 0x21ec450806f0dc6 0x217c44f803b113a 0xd6002800100ae)) (q (w 0x1e541fa89c714e1 0x264c18e83cd00c2 0x1042a085110a36 0x18a4022815500de) (w 0x6bc01a404188a2 0x16540148be0806b 0x15c005838705b2 0xa601a80050002))) (q (q (w 0xec01ace5910fd 0x3a744ae40458002 0x6bc0238b67105e 0x146472c8e7b1102) (w 0x1b24742895c808f 0x3a4c14e86a7122e 0xfac4c98db100ea 0x24a030c3a3074e)) (q (w 0x220400d806109aa 0x6bc191831d10ae 0x39ec02385191cb2 0x3c0148057008a) (w 0x11628b81688037 0x1fa445e80d90099 0x1b426885010cd6 0x7c2023c63b0076))))))) (q (q (q (q (q (q (w 0x15245cf874b05a6 0x219c03684d1121a 0xec023831d008a 0x6bc01d8df90c52) (w 0x11e3548062808b 0x11402386f1131d 0xa400d81af0bfa 0x40058057001e)) (q (w 0x19ac5fb88c6808f 0xa400d8045008e 0x40058057001e 0xa629480908037) (w 0x365c3d488d3131d 0x244014803b1152 0x15c002801b1136 0x1f82007c00f0002))) (q (q (w 0xec3eb8ecb0cd6 0xaa400dcecb00ce 0x11601687ce8053 0xccc00e80010052) (w 0x40358005001e 0x1402b863b0016 0x1f5c1588cb48053 0x3c00e87cf0076)) (q (w 0xb40008029000a 0x19ac02a402d8002 0x1ec2026c517008f 0x134405e8475072a) (w 0xaa4335806d00aa 0x74014802d009a 0x15c00780050666 0x3e00880010016)))) (q (q (q (w 0x2612014cba91179 0x3bc16c809f004a 0x227c44e888b10f6 0x401d889b10be) (w 0x96007800500ae 0x22a4016c915111d 0x3bc034404d8076 0x3b2c43188ab111a)) (q (w 0x51443c4061809a 0x186026806110fa 0x19ac44c89151165 0x15c000806100c7) (w 0xaa2012c025001e 0x74022805d0876 0x1401280618666 0x9600780570002))) (q (q (w 0x19ac453804108e9 0x137c077806f151a 0x2274445887b08a2 0xec44d885f113e) (w 0x1401280570002 0x245443c4041801e 0x1040268e7d10fa 0x184012800f0002)) (q (w 0x3c02b8001000a 0x19ac00f88a6804b 0x227444580ef09be 0x401d80051136) (w 0xb200fc00f00ae 0x69c3db402d8076 0x13c18c833d0372 0x4ac42d80370b76))))) (q (q (q (q (w 0x10613d802d00c6 0xb4020804900c5 0x45c9885b1122 0x7c02b800f0016) (w 0x28f44b380508017 0x223c4c786f10d52 0x400587690076 0x2e00f800f00ae)) (q (w 0x385469683a30fb5 0xb6314846d09d2 0x2b5452485b11a59 0x173c18e8323005a) (w 0x2442368629006e 0x2b8445588630256 0x223401d88a90286 0x15c000801f0016))) (q (q (w 0xe9c05f400b801e 0x11d43ed87a1089e 0xc467a80e301e6 0x18a42e185b70a2e) (w 0xaa402384df08da 0x74007805d00a6 0x15c1e485fd000a 0x9400583330002)) (q (w 0x196c02a40018022 0x37dc10f40058402 0x65c23f8eb68017 0xcc2007c61f014a) (w 0x401040118002 0x26645828016803f 0xa2c20a8c99000e 0x156412a804305fe)))) (q (q (q (w 0x4143836b0c3e 0x9611c8064800f 0xcec49e861105c1 0xf92016c0010226) (w 0x2ec1db85950602 0xc60008619070e 0x1ffc4cb81131321 0xbd41898dcf036a)) (q (w 0x24e400f87df08ee 0x18642008031110e 0xb3a01bc0011196 0x1f7433988af0006) (w 0x25540008037003e 0x233201bc0370ce2 0x1d5c333854d0a2e 0x11440da89110d56))) (q (q (w 0xb417187fd01b2 0xc442836b050e 0x433988af066a 0x228c33988af1cb2) (w 0x1f744658003110a 0xb60008037003e 0x19ac0bb891f119d 0x24e401b85eb0512)) (q (w 0x4016803b1176 0x2d445c8882a8083 0x126c24b83950226 0x584332860d1cf6) (w 0x32b444383870b2a 0xdc2f5801f0fbe 0x104016803b1176 0xdc2f581cf0002)))))) (q (q (q (q (q (w 0x22ec49c801f0fbe 0xde020802d0076 0xb601b86710059 0xdac1c38bff0699) (w 0xde00080950512 0xb82020c91b0ac5 0x1f72024c2af03b6 0x1592010c0010042)) (q (w 0x18ec12a804304e6 0x136000836b005a 0x13e15e810105bd 0x146000828704dd) (w 0x91c13582870011 0x105411485bf03da 0x954021804d0516 0xdac016863b0ab2))) (q (q (w 0xabc70840098002 0x36412482df0466 0x53c0a5805b1cee 0x1d5c46986ab0246) (w 0x1443fe81b5168e 0xb44578451050e 0xc442836b0042 0xb7432040438002)) (q (w 0xb6c5f583190c86 0xba415785f9056e 0x81446989090ec2 0xeac3d487a10f46) (w 0x170c09183491abe 0x22e433688cd0c52 0x9743fe8287000e 0xb431d88a30086)))) (q (q (q (w 0x22141b580210bfa 0x13a003c0010006 0x16c025404d8002 0x1a84386814f05a2) (w 0x37ea025c001050e 0x29ac0fc804b0066 0x4ac44288b9073a 0x92403982328067)) (q (w 0x6cc53587bd03f2 0x2445c8033073a 0xa1c028804d0ffa 0xc44280070086) (w 0x4010802d06d6 0xbac024842a800f 0x1a8435388fd0d92 0x6bc0a780010402))) (q (q (w 0x25c2004c06f0246 0x1aac1bc87571b4a 0x48c0d7814f16d6 0x97445784510002) (w 0xc442806f0ffa 0xce0008021000e 0x292c3ab86ab07b1 0x1bc01681b509ce)) (q (w 0x840038003110a 0xce00088a30066 0x18a4021c349196d 0x37ec025c2010093) (w 0xcc4578007005a 0x4bc08d8ad0809b 0x1a1c62280b10932 0x22bc02688b90c3e))))) (q (q (q (q (w 0x445184770066 0x1c0108e590067 0xe0008003110a 0x22bc6fd84810065) (w 0x12c15440038006 0x504016866b00aa 0x3262003c01d0006 0x18045ff8563071a)) (q (w 0xa2404a8401158e 0xc016863b06d6 0x2dcc44440338002 0x19d4335820110fa) (w 0x10a026c03b10fe 0x12c01640438402 0x12c15388a88097 0xc018804d0076))) (q (q (w 0x12e0018675005a 0x408984350011 0x14340d782f68013 0x5d42608b5b01b2) (w 0x55c26880091722 0x13423b863b0a7a 0x12c01680030062 0xc633a80028013)) (q (w 0xc406b80091bf1 0xcc003803b0096 0x12445340078006 0x2274100802d0cd6) (w 0xa004c0030076 0x1c00440318cd6 0xe744ab40078066 0x6c3e740098266)))) (q (q (q (w 0xc1548011006e 0x6e17a81768023 0xc016863b008a 0xaa400880090002) (w 0x6a004c003000e 0x4001802d0c76 0x4401880288023 0x24001803b17ee)) (q (w 0x5da008c033000e 0x4001802d0c76 0x4417a80350037 0xc01d80090066) (w 0x12004c001000e 0xb415480330cd6 0x169c44440058006 0xbd400d887d0cd2))) (q (q (w 0x14001802d1cfa 0x40048033000e 0x22a433480e0800b 0xc01d8009000a) (w 0x82c0204003800e 0x41b5823d04ce 0x1ec15d823d004a 0xdac21a83b105b6)) (q (w 0x16000828704b6 0x4171891b14c9 0x266ef8546800f 0x460a58361121d) (w 0xc6419a86471195 0xa2c2b4891b0b5e 0x256c4848c3506f2 0x13843de86530e9a)))))))) (q (q (q (q (q (q (w 0x1414387fd06da 0x96c1b58003112a 0x54309401b8002 0x8200ac00115fe) (w 0x23f4435401b8036 0x147c0a580f50d42 0x2254012c123035e 0x692014c8bf0006)) (q (w 0xd0c54a86af02da 0x147c07a887310ba 0x48c0d78349162a 0x22542fe802901be) (w 0x8400d88bf0006 0xb64a9802982f2 0x11bc2248d6f155d 0xd1419f86a30be6))) (q (q (w 0x28140a58df50bba 0xc60d7812309be 0x158a019c1af00bd 0x20201ac56506ee) (w 0x22e201bc1af0d52 0x183c01a858b0786 0xc44a82e1055e 0x16cc1d740358002)) (q (w 0xff4504837905ae 0x1d0c0a787bd00b6 0x19f40ea87570d56 0x5c0b7803f1bbe) (w 0x6bc09184df0c76 0xcc01880df01da 0x225445f80370de2 0x98c519403f8006)))) (q (q (q (w 0x18fc32182790b66 0xaf400a8627018a 0x137c091803f001a 0xcc484803101da) (w 0x225445f80370de2 0x36000861d0006 0x33cc02c83070015 0x2e4c451400b8402)) (q (w 0x22e42ac858b001a 0x76c0f981f50016 0x1bc43658765006a 0x3b406f8033006e) (w 0x48c21a803101b2 0x6c1e488bf0bfa 0xa446681790042 0xc44a802d09be))) (q (q (w 0xc44a9400d8002 0x22fc0018895004a 0x22540068de70bfa 0x840a1801b0006) (w 0x199c58a88cc801b 0x3444284510042 0x6bc2c240159196 0xb8c06c80308037)) (q (w 0x960008287086a 0xdac0128de70061 0x400188950286 0x6bc72e8b30804b) (w 0x225426f80250246 0x3400a88850006 0xb8a006c5fd0042 0x1aec1d740158072))))) (q (q (q (q (w 0x1b242158d2104ae 0x1a8435380ed11fa 0x48c5988011153a 0x6bc000820100de) (w 0xdac04a80068023 0xc02e40078002 0xc00a4025801a 0xdac14480950002)) (q (w 0x35fc01140158002 0x10242f183a7005e 0x1e843d187db12b6 0x18a467885170b6e) (w 0x743f089c908da 0xbd41e48d6b0cd6 0x28e4023401d8002 0x114228802b09be))) (q (q (w 0x9400f82a9003a 0x27242f5401d801a 0x1fc415a87068047 0x19c46b580051116) (w 0x19ac44c828f05ea 0x96000803b0006 0xc6421a81090fe1 0x9443c801508a2)) (q (w 0x19c444c88970c52 0x9600080030cd6 0x19ac4458bf71131 0xbd400182ab1ad6) (w 0x2262014c001004a 0x21e422886670036 0x6e00182ab0052 0x6c44b896d13d5)))) (q (q (q (w 0x6e00182ab004a 0x1fcc3dc84570211 0x1c002836d0632 0x2541b581450c52) (w 0xa246b5802309be 0x256c17e40258002 0x20041b681730f82 0xdac002866b114e)) (q (w 0x35ac01184df012a 0x3400e801b0512 0x2b643fb40298002 0x1c5818319086a) (w 0x137c0148629004a 0xec0018d6b0046 0x34144801d0036 0x421a40078002))) (q (q (w 0x3a40da8018804b 0x42e18997110e 0x190c0ec878e8033 0x19c415a80190c52) (w 0xc6400d85c3004a 0xf200cc003002a 0x10d400a402988a2 0x6d4014402b8002)) (q (w 0x40c444880104f2 0x255426f802b0cd6 0x5418c801b0032 0x18a408440198002) (w 0x10d422888bb0fee 0x640b4887f0ce2 0xec00380150632 0x400e85fd001a)))))) (q (q (q (q (q (w 0x6bc07a8a2e800f 0x8c17a8d6a8033 0x8045b980010036 0xbd46b583708047) (w 0x400d803b0046 0xd1419f81e48047 0x1d9426b82eb0016 0x37c48486f10d96)) (q (w 0xc4019803701da 0x410084df0246 0x250c1e4866b118e 0x8c0b4801b0046) (w 0x9c44c585708017 0x170c00c80238b46 0x66005801b0402 0x2c00c82a710fd))) (q (q (w 0x137c4a140198076 0x442d080228053 0x2c00d8029015e 0x646fc82010032) (w 0x3401d85fd000e 0x416d4007803a 0x3600081e08017 0x27d2008c0011235)) (q (w 0x469040198002 0x7600080fc8037 0xdaa011c001021d 0x414340298002) (w 0x6000837e8057 0x226a016c47f057d 0xb3444a402f8dd2 0xce00383328063)))) (q (q (q (w 0x22ba01ac30f115d 0xde00388b10ce2 0x1e3a01ac0070069 0x190c2fb81f919d6) (w 0xd6c2758ad9046a 0xc6401285c30fea 0x5404a827b1152 0xa401a88af0076)) (q (w 0xc003888d0066 0x22a200ac0370c52 0x54457803b0086 0xbc00380370c52) (w 0x560038003111a 0x16bc18c80110ac5 0x82017c63f0c86 0x25fc6fe40218282))) (q (q (w 0xce00a81411172 0xcc3d08909005d 0xac00287fd09d6 0x96c44a8dfd0c52) (w 0x540a080290006 0xe9418c8010800b 0x37f2008c9090026 0x2f92009c0150282)) (q (w 0x2fac08f83cf0aaa 0x1d844e384470732 0xbe3d287790f46 0xd670a8d6f04b1) (w 0x12346aa816b0195 0x1bdc5158026806f 0xdc23884850f66 0x81401a823f001a))))) (q (q (q (q (w 0x1af438e812305de 0x13ac6ef86970da2 0x242440583eb0012 0x2c157834912b6) (w 0x2427587fd004a 0x1de44058ed507d6 0x242400889c70ec2 0x1e9c01788d312b6)) (q (w 0x1ea43d087a30f4a 0x4c314802b0066 0x22fc45c88850b86 0x17f40018005112a) (w 0x1601081410052 0xc002800f0001 0x2a42000c0150c9e 0x1610083491226))) (q (q (w 0x2702004c6731c2d 0x1c004400b823a 0x3c4424009802a 0x19d444a400d8076) (w 0x7c33a87dc801f 0x4e33a88b88023 0x4400085c30009 0x340094005802a)) (q (w 0x1600a864f000a 0x18a400a80430025 0x5a006c0010012 0x740118019005a) (w 0x1ff427881c9004a 0x1c841e083bb0f7a 0x35bc6aa858715a6 0x7fc29585250b82)))) (q (q (q (w 0xabc2fd82b703f2 0x21dc46e8b211bc6 0x23f44948b3314e6 0x187c314863b0c9e) (w 0xec00f87dd117e 0xef46da40118692 0x1ea446984d71466 0x377c33e818111ba)) (q (w 0x1a72009c1230692 0x1bac0ed86b9074a 0xe4417682230036 0x32ac226801303fe) (w 0x1c343b9800b029a 0x443c786a10d86 0x18a42fe83490246 0x3c45f85590012))) (q (q (w 0x1f740378003002a 0x4006803b003e 0x19d40018031000a 0x37ec4574001802a) (w 0x35a001c001000e 0x19d40008003000e 0x6 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2592513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3960,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z945 27),Z1905,(R u121 Z2936 121)⟩,⟨⟨Z180,Z4108,Z180,Z180⟩,(R u21 Z1140 21),(R u121 Z2109 121),Z3323⟩,⟨Z495,(R u96 Z1439 96),Z2373,Z3632⟩,⟨Z710,(R Z1737 u50 50),Z2643,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1012 u52 52),Z1958,(R u128 Z3083 128)⟩,⟨⟨(R Z295 u69 69),Z4128,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u56 Z1201 56),Z2170,Z3432⟩,⟨(R u15 Z517 15),Z1517,Z2394,Z3670⟩,⟨(R u15 Z745 15),Z1775,(R u37 (R u21 Z2716 21) 37),Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z402,(R Z4157 u60 60),Z402,Z402⟩,Z1288,(R u101 Z2304 101),Z3505⟩,⟨(R (R Z564 u79 79) u91 91),(R u27 Z1566 27),Z2439,Z3733⟩,⟨(R u96 Z817 96),Z1811,Z2806,Z3917⟩⟩,⟨⟨⟨Z151,Z4084,Z151,Z151⟩,(R u21 Z1083 21),(R Z2058 u120 120),(R u128 Z3245 128)⟩,⟨Z466,(R Z1339 u122 122),Z2342,Z3566⟩,⟨(R Z615 u108 108),(R u128 (R u96 Z1651 96) 128),(R (R u114 Z2588 114) u122 122),Z3787⟩,⟨(R Z905 u50 50),(R Z1866 u108 108),(R u56 Z2862 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨Z184,Z4113,Z184,Z184⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),Z3330⟩,⟨Z499,(R u21 Z1452 21),Z2379,Z3649⟩,⟨Z720,Z1753,(R u114 Z2675 114),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1017,(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨⟨Z300,Z4134,Z300,Z300⟩,(R u96 Z1219 96),(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨Z521,(R Z1521 u32 32),(R u15 Z2401 15),Z3707⟩,⟨Z777,Z1787,(R u101 (R u85 Z2742 85) 101),Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u56 Z2019 56),(R u128 Z3199 128)⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2316 101),Z3512⟩,⟨(R Z586 u28 28),(R u27 (R u15 Z1572 15) 27),(R (R Z2458 u44 44) u64 64),Z3756⟩,⟨(R u96 Z823 96),Z1818,(R u56 Z2814 56),Z3923⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,(R u85 Z1105 85),(R Z2063 u120 120),(R u128 Z3296 128)⟩,⟨Z472,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2346,Z3572⟩,⟨(R u15 Z622 15),(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2593 114) u122 122),Z3810⟩,⟨(R u114 Z922 114),(R Z1870 u108 108),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨Z190,Z4118,Z190,Z190⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),Z3337⟩,⟨Z503,(R u85 Z1487 85),Z2385,Z3654⟩,⟨(R u15 Z730 15),(R u114 Z1758 114),Z2682,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1031,(R u101 Z1986 101),(R u57 Z3118 57)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4139,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2219 u108 108),Z3456⟩,⟨(R u27 (R u15 Z529 15) 27),(R u96 Z1537 96),Z2414,Z3713⟩,⟨(R u15 Z786 15),Z1797,(R u56 Z2767 56),Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4047 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),(R u56 Z2028 56),Z3231⟩,⟨(R u65 Z443 65),Z1319,Z2329,Z3519⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 Z1633 96),(R u128 Z2475 128),Z3761⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1840 u44 44),Z2832,Z3929⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,(R u85 Z1109 85),(R u57 Z2074 57),(R u128 (R u96 Z3303 96) 128)⟩,⟨Z478,(R u96 Z1431 96),Z2359,Z3578⟩,⟨Z654,(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u52 52) u59 59),Z3825⟩,⟨Z926,(R u101 Z1891 101),(R u57 Z2923 57),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R Z988 u91 91),(R u101 Z1939 101),(R u121 Z3028 121)⟩,⟨⟨Z287,Z4123,Z287,Z287⟩,Z1180,(R (R Z2166 u108 108) u122 122),Z3395⟩,⟨Z512,Z1500,(R u15 Z2389 15),Z3661⟩,⟨(R u15 Z737 15),Z1771,(R u114 Z2689 114),Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4031 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1039,(R u101 Z1996 101),Z3155⟩,⟨⟨Z370,(R Z4151 u60 60),Z370,Z370⟩,(R u57 (R u27 Z1251 27) 57),Z2276,Z3488⟩,⟨Z547,(R u96 Z1542 96),(R Z2432 u79 79),Z3719⟩,⟨Z795,Z1801,(R u114 Z2796 114),Z3908⟩⟩,⟨⟨⟨Z139,Z4080,Z139,Z139⟩,(R u21 Z1078 21),Z2042,(R (R Z3236 u59 59) u64 64)⟩,⟨Z459,Z1331,Z2335,Z3525⟩,⟨Z605,(R u128 (R u96 Z1645 96) 128),(R u121 (R u114 Z2516 114) 121),Z3769⟩,⟨(R u85 (R u65 Z875 65) 85),Z1848,Z2852,Z3934⟩⟩,⟨⟨⟨Z176,Z4103,Z176,Z176⟩,Z1129,(R u121 Z2096 121),Z3317⟩,⟨Z488,Z1435,Z2367,Z3602⟩,⟨Z671,Z1712,Z2636,Z3829⟩,⟨Z936,(R u101 Z1896 101),(R u57 Z2927 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨Z181,Z4109,Z181,Z181⟩,(R u21 Z1141 21),Z2117,Z3325⟩,⟨Z496,Z1440,Z2374,Z3635⟩,⟨Z715,Z1749,Z2644,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1960 37),(R u128 Z3096 128)⟩,⟨⟨(R Z296 u69 69),(R Z4130 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1203 u32 32),(R (R Z2191 u44 44) u59 59),Z3433⟩,⟨(R u27 (R u15 Z518 15) 27),Z1518,(R u15 Z2395 15),Z3680⟩,⟨(R u15 Z746 15),Z1782,(R u37 (R u21 Z2719 21) 37),Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),Z2011,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z403,Z4158,Z403,Z403⟩,Z1305,(R u101 Z2310 101),Z3508⟩,⟨Z565,(R u15 Z1569 15),Z2444,Z3735⟩,⟨(R u96 Z819 96),Z1813,(R u56 Z2811 56),Z3918⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,(R u21 Z1085 21),(R Z2060 u120 120),Z3263⟩,⟨Z469,(R Z1340 u122 122),Z2343,Z3568⟩,⟨(R Z616 u108 108),(R u128 (R u96 Z1652 96) 128),(R (R u114 Z2589 114) u122 122),Z3789⟩,⟨(R Z906 u50 50),Z1867,(R u56 Z2863 56),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z185,Z4114,Z185,Z185⟩,(R u85 Z1158 85),(R (R Z2140 u44 44) u58 58),Z3331⟩,⟨Z500,Z1470,Z2381,Z3651⟩,⟨Z721,(R u114 Z1754 114),(R u114 Z2676 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1018,(R u37 Z1974 37),(R u57 Z3111 57)⟩,⟨⟨(R u15 Z308 15),Z4135,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u96 Z1222 96),(R Z2196 u59 59),Z3439⟩,⟨(R u27 Z522 27),(R Z1524 u32 32),(R u15 Z2402 15),Z3708⟩,⟨(R u15 Z778 15),Z1788,(R u101 (R u85 Z2745 85) 101),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),Z2022,Z3204⟩,⟨⟨Z429,(R Z4165 u60 60),Z429,Z429⟩,(R Z1313 u58 58),(R u101 Z2317 101),Z3514⟩,⟨(R (R Z588 u28 28) u44 44),(R u15 Z1573 15),(R Z2459 u64 64),Z3758⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,(R u56 Z2815 56),Z3926⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,(R u85 Z1106 85),Z2064,(R u128 (R u96 Z3297 96) 128)⟩,⟨Z473,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2348,Z3574⟩,⟨(R u15 Z630 15),(R u37 (R u1 Z1672 1) 37),Z2594,Z3816⟩,⟨Z923,(R u37 (R Z1888 u5 5) 37),(R u56 (R Z2882 u52 52) 56),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z983 u91 91),(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z270 u5 5),Z4119,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),Z2150,Z3339⟩,⟨Z504,(R u85 Z1490 85),(R u15 Z2386 15),Z3656⟩,⟨(R u15 Z731 15),Z1760,Z2683,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1036,(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4140,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u57 Z1242 57),(R Z2220 u108 108),Z3458⟩,⟨(R u27 (R u15 Z531 15) 27),(R u96 Z1538 96),Z2420,Z3715⟩,⟨Z788,Z1798,(R u56 Z2768 56),Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2029,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u65 Z446 65),Z1322,Z2330,Z3521⟩,⟨Z594,(R u128 (R u96 Z1636 96) 128),(R Z2483 u108 108),Z3762⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1842 u44 44) u52 52),Z2849,Z3930⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u128 (R u96 Z3306 96) 128)⟩,⟨Z479,(R u96 Z1432 96),Z2361,Z3579⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨(R u114 Z927 114),(R u101 Z1892 101),(R u57 Z2924 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,Z989,(R u101 Z1940 101),(R u121 Z3036 121)⟩,⟨⟨Z288,Z4124,Z288,Z288⟩,Z1182,(R (R Z2167 u108 108) u122 122),Z3401⟩,⟨(R u15 Z513 15),Z1506,Z2390,Z3663⟩,⟨(R u15 Z740 15),Z1772,Z2693,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1040,(R u101 Z1997 101),Z3158⟩,⟨⟨Z379,Z4152,Z379,Z379⟩,(R u121 Z1268 121),(R u37 Z2278 37),Z3491⟩,⟨(R (R Z559 u79 79) u91 91),Z1545,(R Z2434 u79 79),Z3721⟩,⟨Z814,Z1808,(R u114 Z2797 114),Z3909⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R u21 Z1080 21),Z2044,(R Z3237 u59 59)⟩,⟨Z460,(R Z1336 u122 122),Z2339,Z3545⟩,⟨Z612,(R u128 (R u96 Z1647 96) 128),(R u114 Z2579 114),Z3774⟩,⟨Z883,Z1854,(R Z2853 u120 120),Z3935⟩⟩,⟨⟨⟨Z177,Z4104,Z177,Z177⟩,(R u21 Z1130 21),(R u121 Z2100 121),Z3318⟩,⟨Z489,Z1436,Z2368,Z3604⟩,⟨Z689,Z1723,Z2639,Z3830⟩,⟨(R u27 Z941 27),(R u101 Z1898 101),(R u57 Z2928 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z954 27),(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨⟨Z182,(R Z4111 u60 60),Z182,Z182⟩,(R u21 Z1142 21),Z2122,Z3327⟩,⟨Z497,Z1447,Z2376,Z3641⟩,⟨Z718,(R u114 Z1750 114),Z2645,Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1969 37),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z297 u69 69),Z4131,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1213 96),(R (R Z2193 u44 44) u59 59),Z3434⟩,⟨(R u15 Z519 15),Z1519,(R u15 Z2398 15),Z3684⟩,⟨(R u15 Z747 15),Z1784,(R u37 (R u21 Z2720 21) 37),Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4039,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1061 85),Z2016,(R Z3183 u58 58)⟩,⟨⟨Z404,Z4159,Z404,Z404⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),Z3509⟩,⟨Z566,(R u27 (R u15 Z1570 15) 27),(R (R Z2456 u44 44) u64 64),Z3742⟩,⟨(R u96 Z820 96),Z1814,(R u56 Z2812 56),Z3921⟩⟩,⟨⟨⟨Z156,Z4086,Z156,Z156⟩,(R u85 Z1103 85),(R Z2061 u120 120),(R u128 Z3291 128)⟩,⟨Z470,(R u27 Z1358 27),Z2344,Z3569⟩,⟨(R Z617 u108 108),(R u96 Z1653 96),(R (R u114 Z2591 114) u122 122),Z3791⟩,⟨(R Z908 u50 50),(R Z1868 u108 108),(R u56 Z2875 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z186,Z4115,Z186,Z186⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),Z3333⟩,⟨Z501,(R u85 Z1478 85),Z2382,Z3652⟩,⟨Z723,(R u114 Z1755 114),(R u114 Z2677 114),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,Z1983,(R u57 Z3112 57)⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,(R u96 Z1225 96),(R Z2217 u108 108),Z3445⟩,⟨(R u27 (R u15 Z524 15) 27),(R u96 Z1527 96),Z2409,Z3710⟩,⟨(R u15 Z781 15),Z1791,(R u101 (R u85 Z2746 85) 101),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u56 Z2023 56),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z434 65),(R Z4166 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2322 101),Z3515⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1583 96),(R (R Z2460 u44 44) u64 64),Z3759⟩,⟨(R u21 (R u1 Z842 1) 21),Z1831,Z2823,Z3927⟩⟩,⟨⟨⟨Z160,(R Z4097 u60 60),Z160,Z160⟩,(R u85 Z1107 85),(R u57 Z2067 57),(R u128 (R u96 Z3300 96) 128)⟩,⟨Z474,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2351,Z3575⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1677 1) 37),Z2613,Z3820⟩,⟨(R u114 Z924 114),(R u101 Z1889 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z984 u91 91),(R u101 Z1937 101),(R u121 Z3026 121)⟩,⟨⟨(R Z271 u5 5),(R Z4121 u60 60),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1169 85),Z2161,Z3341⟩,⟨Z505,(R u85 Z1493 85),Z2387,Z3658⟩,⟨(R u15 Z734 15),Z1765,(R u114 Z2687 114),Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1037,(R u101 Z1988 101),(R u121 Z3143 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4148,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u57 Z1245 57),(R Z2221 u108 108),Z3465⟩,⟨(R u27 Z532 27),(R u96 Z1539 96),Z2425,Z3716⟩,⟨Z790,Z1799,(R u56 Z2769 56),Z3906⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u56 Z2030 56),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u65 Z449 65),Z1325,Z2332,Z3522⟩,⟨Z596,(R u128 (R u96 Z1641 96) 128),Z2488,Z3763⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1843 u44 44) u52 52),Z2850,Z3931⟩⟩,⟨⟨⟨Z174,Z4101,Z174,Z174⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u128 (R u96 Z3309 96) 128)⟩,⟨Z484,(R u96 Z1433 96),Z2362,Z3593⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨(R u114 Z929 114),(R u101 Z1894 101),(R u57 Z2925 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4011 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1001,(R u101 Z1941 101),(R u121 Z3037 121)⟩,⟨⟨Z291,Z4126,Z291,Z291⟩,(R u56 Z1189 56),(R Z2168 u122 122),Z3408⟩,⟨(R u27 Z515 27),Z1507,(R u15 Z2391 15),Z3665⟩,⟨(R u15 Z741 15),Z1773,(R Z2698 u120 120),Z3880⟩⟩,⟨⟨⟨Z87,Z4033,Z87,Z87⟩,Z1041,(R u101 Z1998 101),Z3178⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3495⟩,⟨(R (R Z561 u79 79) u91 91),Z1553,Z2435,Z3722⟩,⟨(R u96 Z815 96),Z1809,(R u114 Z2798 114),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z149,Z4082,Z149,Z149⟩,(R u21 Z1081 21),Z2048,(R u128 Z3239 128)⟩,⟨Z462,(R Z1337 u122 122),Z2340,Z3563⟩,⟨(R Z613 u108 108),(R u128 (R u96 Z1648 96) 128),(R u114 Z2583 114),Z3784⟩,⟨Z894,Z1863,(R Z2855 u120 120),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z178,Z4105,Z178,Z178⟩,(R u21 Z1131 21),(R u121 Z2102 121),Z3321⟩,⟨Z491,(R u96 Z1437 96),Z2370,Z3613⟩,⟨Z694,Z1727,Z2641,Z3831⟩,⟨Z943,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3958 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z956 27),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨Z183,Z4112,Z183,Z183⟩,(R u21 Z1144 21),Z2135,Z3328⟩,⟨Z498,(R u21 Z1449 21),Z2378,Z3645⟩,⟨Z719,(R u114 Z1752 114),Z2646,Z3854⟩⟩,⟨⟨⟨Z61,Z4016,Z61,Z61⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1971 37),Z3105⟩,⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1216 96),(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨(R u27 Z520 27),Z1520,Z2399,Z3686⟩,⟨(R u15 Z749 15),Z1785,(R u101 (R u85 Z2736 85) 101),Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u56 Z2017 56),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z405,Z4160,Z405,Z405⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),Z3510⟩,⟨Z576,(R u27 Z1571 27),(R Z2457 u44 44),Z3749⟩,⟨(R u96 Z822 96),Z1817,(R u56 Z2813 56),Z3922⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,(R u85 Z1104 85),(R Z2062 u120 120),(R u128 (R u96 Z3294 96) 128)⟩,⟨Z471,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2345,Z3570⟩,⟨Z618,Z1659,(R (R u114 Z2592 114) u122 122),Z3792⟩,⟨Z920,(R Z1869 u108 108),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z187,Z4117,Z187,Z187⟩,(R u85 Z1166 85),(R Z2142 u58 58),Z3335⟩,⟨Z502,(R u85 Z1481 85),Z2383,Z3653⟩,⟨(R u15 Z725 15),(R u114 Z1757 114),Z2681,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1029,(R u101 Z1985 101),(R u57 Z3117 57)⟩,⟨⟨Z336,(R Z4138 u60 60),Z336,Z336⟩,Z1235,(R Z2218 u108 108),Z3449⟩,⟨(R u27 Z528 27),(R u96 Z1529 96),Z2413,Z3712⟩,⟨(R u15 Z784 15),Z1796,Z2753,Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u56 Z2025 56),Z3211⟩,⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1316,Z2325,Z3517⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 Z1588 96),(R (R Z2461 u44 44) u64 64),Z3760⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1839 u44 44) u52 52),Z2824,Z3928⟩⟩,⟨⟨⟨Z161,(R Z4098 u60 60),Z161,Z161⟩,(R u85 Z1108 85),(R u57 Z2070 57),(R u128 Z3302 128)⟩,⟨Z475,(R (R u27 Z1367 27) u59 59),Z2356,Z3577⟩,⟨Z651,(R u37 (R u1 Z1678 1) 37),(R (R Z2615 u52 52) u59 59),Z3823⟩,⟨(R u114 Z925 114),(R u101 Z1890 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z986 u91 91),(R u101 Z1938 101),(R u121 Z3027 121)⟩,⟨⟨Z284,Z4122,Z284,Z284⟩,(R u85 Z1171 85),(R (R Z2164 u108 108) u122 122),Z3380⟩,⟨Z506,Z1496,Z2388,Z3660⟩,⟨(R u15 Z736 15),Z1770,(R u114 Z2688 114),Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨⟨Z359,Z4149,Z359,Z359⟩,(R u57 (R u27 Z1248 27) 57),Z2222,Z3467⟩,⟨Z542,(R u96 Z1540 96),(R Z2430 u79 79),Z3718⟩,⟨Z792,Z1800,(R Z2778 u50 50),Z3907⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u56 Z2031 56),(R (R Z3234 u59 59) u64 64)⟩,⟨Z455,Z1328,Z2333,Z3524⟩,⟨Z597,(R u128 (R u96 Z1642 96) 128),(R Z2511 u50 50),Z3764⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1844 u44 44) u52 52),Z2851,Z3933⟩⟩,⟨⟨⟨Z175,Z4102,Z175,Z175⟩,Z1128,(R u121 Z2093 121),(R u128 (R Z3311 u120 120) 128)⟩,⟨Z486,Z1434,Z2366,Z3598⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),Z2630,Z3828⟩,⟨Z930,(R u101 Z1895 101),(R u57 Z2926 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4012 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1011 u28 28) u52 52),Z1957,(R u121 Z3039 121)⟩,⟨⟨(R Z294 u69 69),Z4127,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u56 Z1195 56),(R (R Z2169 u108 108) u122 122),Z3417⟩,⟨Z516,Z1510,(R u15 Z2392 15),Z3668⟩,⟨(R u15 Z743 15),Z1774,(R u37 (R u21 Z2710 21) 37),Z3881⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u21 Z1046 21),(R u101 Z1999 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z401,(R Z4156 u60 60),Z401,Z401⟩,(R Z1282 u91 91),Z2299,Z3500⟩,⟨(R (R Z563 u79 79) u91 91),(R u27 (R u15 Z1565 15) 27),Z2437,Z3724⟩,⟨Z816,Z1810,(R Z2803 u120 120),Z3916⟩⟩,⟨⟨⟨Z150,Z4083,Z150,Z150⟩,(R u21 Z1082 21),Z2050,(R u128 Z3242 128)⟩,⟨Z463,(R Z1338 u122 122),Z2341,Z3564⟩,⟨(R Z614 u108 108),(R u128 (R u96 Z1650 96) 128),(R u114 Z2586 114),Z3786⟩,⟨Z897,(R Z1865 u108 108),(R Z2856 u120 120),Z3938⟩⟩,⟨⟨⟨Z179,Z4107,Z179,Z179⟩,(R u21 Z1133 21),(R u121 Z2106 121),Z3322⟩,⟨Z492,(R u96 Z1438 96),Z2372,Z3620⟩,⟨Z697,(R Z1735 u50 50),Z2642,Z3832⟩,⟨(R u27 Z944 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
