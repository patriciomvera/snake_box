import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2596662 : Store4 := (node (node (node (node (node (lf 548883) (lf 4094042157) (lf 12839366271999003951132) (lf 3514795)) (node (lf 110511187435657) (lf 101716906541208) (lf 1612349146650951718) (lf 126454038577176)) (node (lf 7822122132367603810436) (lf 127008023060679) (lf 8523833403) (lf 14362894422)) (node (lf 157236471185422) (lf 5436465225) (lf 3244331) (lf 157236471185422))) (node (node (lf 2483200005) (lf 16040468655) (lf 69825498701915) (lf 3457393)) (node (lf 7674638256168252850316) (lf 103916399665309) (lf 1941739) (lf 15771861020)) (node (lf 712727) (lf 1044949476249747652) (lf 17249067233) (lf 13422649416)) (node (lf 10773096719422698307588) (lf 1008921229322191048) (lf 3391803) (lf 10773096719422698307588))) (node (node (lf 9597689991) (lf 97318457409704) (lf 140202833862875) (lf 3277179)) (node (lf 46731190509587) (lf 565315) (lf 9372022478413690945710) (lf 16643981347)) (node (lf 828746454143238280) (lf 1794255) (lf 3383707) (lf 139652339056726)) (node (lf 96218610196615) (lf 14765695172) (lf 3342663) (lf 96218610196615))) (node (node (lf 40134926016521) (lf 101716973625493) (lf 1153045214564843680) (lf 117657408552976)) (node (lf 99516071190675) (lf 14295867589) (lf 2089209) (lf 12080144436)) (node (lf 51131384569877) (lf 5436465223) (lf 3326235) (lf 51131384569877)) (node (lf 8560118005452542083208) (lf 6376087635) (lf 3539285) (lf 8560118005452542083208)))) (node (node (node (lf 1597573) (lf 15906218149) (lf 14832853205) (lf 3424615)) (node (lf 42333143965709) (lf 4094124083) (lf 15638257865) (lf 139648178307096)) (node (lf 47830433718291) (lf 8486430125394151096454) (lf 17181802716) (lf 15436636262)) (node (lf 123705863905425) (lf 6510223437) (lf 3457327) (lf 123705863905425))) (node (node (lf 11074183301) (lf 3288719401) (lf 6510338135) (lf 3359091)) (node (lf 1543675923) (lf 12685058221) (lf 1941709) (lf 12080930868)) (node (lf 83573018345606) (lf 1044949476249747592) (lf 3187075) (lf 117661971955796)) (node (lf 11342749829) (lf 6107603027) (lf 3408193) (lf 11342749829))) (node (node (lf 11208417415) (lf 3557187603) (lf 140202699612375) (lf 3408255)) (node (lf 46731190542357) (lf 1614019) (lf 202317522370608) (lf 98967321215016)) (node (lf 3959660571) (lf 5436448837) (lf 3293455) (lf 136354475212896)) (node (lf 1384489) (lf 120960574849172) (lf 3457353) (lf 1384489))) (node (node (lf 92918464454791) (lf 101167217803412) (lf 15906709669) (lf 136349106503696)) (node (lf 117110136283283) (lf 47834058006599) (lf 2089175) (lf 117659824472116)) (node (lf 88521223397525) (lf 6375989319) (lf 3490079) (lf 88521223397525)) (node (lf 483373) (lf 122060556427418) (lf 3473751) (lf 483373)))) (node (node (node (lf 1335443) (lf 3288719375) (lf 15101305037) (lf 3244397)) (node (lf 1171471) (lf 12685107355) (lf 15638012073) (lf 10469531676)) (node (lf 1677910023) (lf 44535120437257) (lf 140753327849660) (lf 16643981379)) (node (lf 319523) (lf 6510223377) (lf 3506485) (lf 319523))) (node (node (lf 1105927) (lf 3288702993) (lf 69825364451415) (lf 3408249)) (node (lf 10403094675) (lf 12819316910) (lf 7449927759) (lf 13423108168)) (node (lf 153933305790484) (lf 876621) (lf 3260675) (lf 15772319828)) (node (lf 3154452519) (lf 1744981) (lf 3522881) (lf 3154452519))) (node (node (lf 22541666164743) (lf 33538661720085) (lf 193520556818524) (lf 3539327)) (node (lf 29139004465157) (lf 46734143692805) (lf 202317387923504) (lf 116559507521576)) (node (lf 120409073885339) (lf 7315497029) (lf 3277077) (lf 136354877866086)) (node (lf 1333091880732491784) (lf 1540282755446358086) (lf 3244363) (lf 1333091880732491784))) (node (node (lf 110512261111943) (lf 20804157462) (lf 15839592612) (lf 92369177608216)) (node (lf 99516071190661) (lf 56629748359175) (lf 3080313) (lf 15772057652)) (node (lf 121506572181645) (lf 7449731087) (lf 3309861) (lf 121506572181645)) (node (lf 1925293) (lf 51133398294557) (lf 3277149) (lf 1925293)))) (node (node (node (lf 1409359877) (lf 11142328842871013425166) (lf 14832803997) (lf 3342703)) (node (lf 10035389090457605734408) (lf 4094074925) (lf 893035) (lf 117658213859356)) (node (lf 5838659603) (lf 1477224663142137864) (lf 210015244730462) (lf 116561655005256)) (node (lf 1368227) (lf 123709085556937) (lf 3424567) (lf 1368227))) (node (node (lf 1543626759) (lf 3288670225) (lf 6376054863) (lf 3506553)) (node (lf 15944596496403) (lf 21475328048) (lf 69826438291535) (lf 15435874339)) (node (lf 101715094462613) (lf 1695949) (lf 3449251) (lf 126458199326806)) (node (lf 56627600613383) (lf 1531270608053633044) (lf 3342661) (lf 56627600613383))) (node (node (lf 40133852209157) (lf 1387137825643986964) (lf 141302345490641) (lf 9664225296)) (node (lf 83417800140907063963435012) (lf 13758963909) (lf 811091) (lf 11275165736)) (node (lf 51129237069845) (lf 15906480325) (lf 3473689) (lf 17046683755)) (node (lf 128105521225897) (lf 12617996332616565440534) (lf 3359055) (lf 128105521225897))) (node (node (lf 92919001325701) (lf 101716973658265) (lf 61029808136231) (lf 109961363914776)) (node (lf 117108525670533) (lf 98531217785703672605851654) (lf 17249018089) (lf 13423370312)) (node (lf 8117414157133615890572) (lf 16040730831) (lf 3424553) (lf 8117414157133615890572)) (node (lf 1532067) (lf 51132995575837) (lf 3408225) (lf 1532067))))) (node (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 123709890978005) (lf 3539297)) (node (lf 110512261177481) (lf 136351858458792) (lf 13208364209366475784230) (lf 10201423896)) (node (lf 1237015) (lf 118210990497927) (lf 13946306040904549089338) (lf 15033172035)) (node (lf 88521223381137) (lf 6510223439) (lf 3260715) (lf 88521223381137))) (node (node (lf 4630683653) (lf 16040452239) (lf 6510338139) (lf 3482023)) (node (lf 7674638256168252850312) (lf 12685107381) (lf 1958123) (lf 136349911810076)) (node (lf 5838659591) (lf 936859236700815496) (lf 17249018081) (lf 15772221512)) (node (lf 10773132750418740527108) (lf 941365585509941392) (lf 3277117) (lf 10773132750418740527108))) (node (node (lf 10134560903) (lf 97318457409680) (lf 123710025162959) (lf 3416479)) (node (lf 46732801122323) (lf 581699) (lf 7449747505) (lf 16644333688)) (node (lf 828750302635278472) (lf 1794243) (lf 3178761) (lf 126458870415456)) (node (lf 127005338443943) (lf 14765695124) (lf 3375433) (lf 127005338443943))) (node (node (lf 40134926082057) (lf 103915996881045) (lf 1153045214430625952) (lf 123154966773776)) (node (lf 117108257235091) (lf 14295801989) (lf 2040039) (lf 13087703092)) (node (lf 51131384569869) (lf 6376005711) (lf 3522845) (lf 51131384569869)) (node (lf 8560118009301034123400) (lf 8255168603) (lf 3359063) (lf 8560118009301034123400)))) (node (node (node (lf 1204359) (lf 15906349229) (lf 123709890928845) (lf 3457383)) (node (lf 86321394720901) (lf 8254890043) (lf 15638257833) (lf 10940022812)) (node (lf 1677910023) (lf 8486466157489704943750) (lf 17181802684) (lf 876611)) (node (lf 88521156264080) (lf 6510223433) (lf 3375413) (lf 88521156264080))) (node (node (lf 13221666949) (lf 3288719401) (lf 69825498701903) (lf 3391859)) (node (lf 1812111379) (lf 12685058205) (lf 1941677) (lf 548899)) (node (lf 117657878806662) (lf 1044949476249731208) (lf 3195139) (lf 123159530176596)) (node (lf 12148056197) (lf 5704933395) (lf 3440961) (lf 12148056197))) (node (node (lf 13356032135) (lf 483379) (lf 140202699579599) (lf 3441023)) (node (lf 29138736029701) (lf 1630403) (lf 1657385143260282928) (lf 11274838056)) (node (lf 6107144219) (lf 6241787981) (lf 3457297) (lf 139653010145376)) (node (lf 1333091880732508196) (lf 1761367) (lf 3490121) (lf 1333091880732508196))) (node (node (lf 110510650499207) (lf 103366241058964) (lf 15637979301) (lf 139647641436176)) (node (lf 86321931657349) (lf 56630151028807) (lf 1892567) (lf 123157382692916)) (node (lf 103914654638235) (lf 7449731143) (lf 3522847) (lf 103914654638235)) (node (lf 10994736881380318609442) (lf 1810525) (lf 3490135) (lf 10994736881380318609442)))) (node (node (node (lf 1597587) (lf 7449485359) (lf 123709890863261) (lf 3309933)) (node (lf 9961593105863934074886) (lf 1548349) (lf 136904835670185) (lf 13087506460)) (node (lf 47830433718279) (lf 1477224663142154308) (lf 2089087) (lf 16644595832)) (node (lf 417827) (lf 123709085573321) (lf 3522869) (lf 417827))) (node (node (lf 1543577607) (lf 401453) (lf 6376087639) (lf 3424633)) (node (lf 10403111059) (lf 21475328048) (lf 7449927727) (lf 14228414548)) (node (lf 1261021641035644936) (lf 745551) (lf 3293443) (lf 136353669906516)) (node (lf 56628003282983) (lf 51132995510293) (lf 3547567) (lf 56628003282983))) (node (node (lf 40133852209159) (lf 11363464594523139899412) (lf 1585320401457348688) (lf 10939924496)) (node (lf 46731190509573) (lf 11953832472922519257092) (lf 1007715) (lf 117659019165736)) (node (lf 102265051635858) (lf 7315628109) (lf 3375385) (lf 139653412798566)) (node (lf 101716705222823) (lf 1540282755446358038) (lf 3260747) (lf 101716705222823))) (node (node (lf 84122371432581) (lf 170427658059798) (lf 15570862244) (lf 98966247473176)) (node (lf 117108257235077) (lf 56630687948871) (lf 3080313) (lf 136351522422836)) (node (lf 8117288054694580748428) (lf 100949364644900102929432590) (lf 3211559) (lf 8117288054694580748428)) (node (lf 1433763) (lf 53332555767885) (lf 3293533) (lf 1433763)))) (node (node (node (lf 2483101701) (lf 11879702695) (lf 14832738461) (lf 3375473)) (node (lf 114910844690577) (lf 4094074909) (lf 909419) (lf 123155772080156)) (node (lf 5838659603) (lf 114912455614661) (lf 210015244632158) (lf 117661166649416)) (node (lf 1351717) (lf 114912724066449) (lf 3473719) (lf 1351717))) (node (node (lf 2617434119) (lf 401425) (lf 8523604055) (lf 3539321)) (node (lf 29138736029715) (lf 2621488) (lf 69826438291503) (lf 15436374118)) (node (lf 101715631349909) (lf 1679555) (lf 3482023) (lf 14362173526)) (node (lf 6912598055) (lf 12544200348022960848916) (lf 3211591) (lf 6912598055))) (node (node (lf 40134925950981) (lf 1387141674136010772) (lf 1153045214564942032) (lf 13087408144)) (node (lf 83418980732527781374738436) (lf 14295834821) (lf 811059) (lf 15771959336)) (node (lf 51131384569883) (lf 13758931085) (lf 3490073) (lf 17047576702)) (node (lf 6789194545579406164104) (lf 122060220711062) (lf 3375445) (lf 6789194545579406164104))) (node (node (lf 110511187370117) (lf 136901614280873) (lf 1612349146651181126) (lf 116558433779736)) (node (lf 117110136348821) (lf 98531217821735768159698950) (lf 17249018041) (lf 14227767363)) (node (lf 157231907782670) (lf 13893165199) (lf 3457321) (lf 157231907782670)) (node (lf 1925307) (lf 12839366271999406669852) (lf 3440993) (lf 1925307))))) (node (node (node (node (lf 1204357) (lf 7315234853) (lf 15101305051) (lf 3342691)) (node (lf 110512261243017) (lf 136351858360472) (lf 1071984270166769830) (lf 15771828248)) (node (lf 1677910035) (lf 127007083520135) (lf 17248919741) (lf 15033983072)) (node (lf 123705863938201) (lf 53331750395977) (lf 3309867) (lf 123705863938201))) (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 53332690001999) (lf 3506545)) (node (lf 7674638256168252833928) (lf 12685107357) (lf 1941613) (lf 139648446742556)) (node (lf 118207768879251) (lf 8560226109437932765320) (lf 141304291852512) (lf 136352864600136)) (node (lf 99517145063557) (lf 1008921229322190992) (lf 3350935) (lf 99517145063557))) (node (node (lf 13355786375) (lf 434227) (lf 140202833862871) (lf 3359103)) (node (lf 15944596496389) (lf 680003) (lf 7315529777) (lf 17046683683)) (node (lf 828750302635262088) (lf 1053962173398220994) (lf 3211529) (lf 15033262176)) (node (lf 127004935774343) (lf 14295793812) (lf 3408201) (lf 127004935774343))) (node (node (lf 79790579942186610048679940) (lf 103366442524836) (lf 13060772241828601151522) (lf 126453501706256)) (node (lf 99516339626131) (lf 7822338331541218279556) (lf 2040023) (lf 109963242962996)) (node (lf 10478164998020038606868) (lf 7449747535) (lf 3359007) (lf 10478164998020038606868)) (node (lf 8560118009301034107016) (lf 14967087323) (lf 3408215) (lf 8560118009301034107016)))) (node (node (node (lf 1335431) (lf 1433647) (lf 15101305045) (lf 3506535)) (node (lf 112710479126669) (lf 11585104750433446281242) (lf 16712016073) (lf 92369446043676)) (node (lf 204823) (lf 1646665) (lf 17181671612) (lf 1925187)) (node (lf 123156108116112) (lf 53331750363153) (lf 3391797) (lf 123156108116112))) (node (node (lf 13221798021) (lf 3288719377) (lf 6510338127) (lf 3252619)) (node (lf 1812127763) (lf 12684992669) (lf 1957999) (lf 1335363)) (node (lf 1253401) (lf 647245) (lf 3227907) (lf 126458065109076)) (node (lf 6641602578041397330052) (lf 6107619411) (lf 3473729) (lf 6641602578041397330052))) (node (node (lf 1122313) (lf 417811) (lf 1843297) (lf 3473791)) (node (lf 46730922074117) (lf 1613893) (lf 1657385143260282928) (lf 13087604776)) (node (lf 10404369013426366930962) (lf 7315529805) (lf 3522833) (lf 15435915366)) (node (lf 1333088032240467976) (lf 52232641470535) (lf 3539273) (lf 1333088032240467976))) (node (node (lf 92919001325703) (lf 846777897163456660) (lf 15906414757) (lf 85772107743256)) (node (lf 99516339658901) (lf 56630687899719) (lf 2039929) (lf 126455917625396)) (node (lf 86322065875085) (lf 5302181903) (lf 3178789) (lf 86322065875085)) (node (lf 1417379) (lf 53332555817045) (lf 3539287) (lf 1417379)))) (node (node (node (lf 873787397950718084) (lf 3154436111) (lf 15101304989) (lf 3342701)) (node (lf 113261375774854) (lf 4094124085) (lf 1117020816129196200) (lf 109961632350236)) (node (lf 5838675991) (lf 1477220814650114056) (lf 1720444884832075870) (lf 17046683715)) (node (lf 811043) (lf 114912858284177) (lf 3359031) (lf 811043))) (node (node (lf 2617319431) (lf 3288670225) (lf 8523604059) (lf 3449251)) (node (lf 84672462880915) (lf 21475328048) (lf 8523735119) (lf 14362632278)) (node (lf 153933305790472) (lf 745539) (lf 3326211) (lf 139652204838996)) (node (lf 2751782919) (lf 1531274456545771588) (lf 3178821) (lf 2751782919))) (node (node (lf 40134925950983) (lf 1387141674136125476) (lf 193520556818512) (lf 92368640737296)) (node (lf 46732801187861) (lf 11953868503918561476612) (lf 1007699) (lf 123156577386536)) (node (lf 119859250946194) (lf 14027432133) (lf 3408153) (lf 16643981419)) (node (lf 101716168319113) (lf 1540278906820018198) (lf 3293515) (lf 101716168319113))) (node (node (lf 92918464454789) (lf 20804059158) (lf 15839297700) (lf 10201096216)) (node (lf 117110136316053) (lf 56630687883271) (lf 3080313) (lf 139650057355316)) (node (lf 8117414157133615939732) (lf 14027448519) (lf 3227943) (lf 8117414157133615939732)) (node (lf 1532079) (lf 53332555767837) (lf 3318163) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 12819243183) (lf 1826911) (lf 3408241)) (node (lf 6493974569610265067656) (lf 4094009373) (lf 876643) (lf 126454307012636)) (node (lf 188423) (lf 128107132035271) (lf 1153061708313116862) (lf 123158724870216)) (node (lf 29140078370853) (lf 123709085556881) (lf 3506487) (lf 29140078370853))) (node (node (lf 4764917767) (lf 97318524493969) (lf 8523604047) (lf 3187075)) (node (lf 46730922074131) (lf 21475328048) (lf 110621361574202983892762670) (lf 1335403)) (node (lf 720660063086346376) (lf 1794253) (lf 3514795) (lf 15772336214)) (node (lf 6912532487) (lf 1531274456545656852) (lf 3227975) (lf 6912532487))) (node (node (lf 22541666230281) (lf 103916265447589) (lf 1013431976714698912) (lf 109960827043856)) (node (lf 83418980840616371454885892) (lf 117111478853765) (lf 679987) (lf 136350717116456)) (node (lf 33537050976269) (lf 8707854109071898083468) (lf 3522841) (lf 139654620758136)) (node (lf 8560118009301034123428) (lf 6376104027) (lf 3391829) (lf 8560118009301034123428))) (node (node (lf 110512261111941) (lf 136901614280857) (lf 1612349146651181094) (lf 117657945423896)) (node (lf 117110136283269) (lf 118211393167559) (lf 140754200363192) (lf 14228676692)) (node (lf 157236471218198) (lf 1712209) (lf 3522857) (lf 157236471218198)) (node (lf 1053944579064430754) (lf 12839366271999406604316) (lf 3473761) (lf 1053944579064430754))))) (node (node (node (node (lf 1335429) (lf 7315365933) (lf 123709890977949) (lf 3359079)) (node (lf 24740957921293) (lf 1531963) (lf 16712016103) (lf 136349643374616)) (node (lf 1677910035) (lf 127008023109831) (lf 17248788669) (lf 15435874371)) (node (lf 123705863938193) (lf 5436448841) (lf 3326251) (lf 123705863938193))) (node (node (lf 10000343173) (lf 1450033) (lf 69825498701911) (lf 3539313)) (node (lf 1204243) (lf 103915996946589) (lf 1639370194860736556) (lf 11275624488)) (node (lf 118207768879239) (lf 1044945627757707400) (lf 3162371) (lf 139651399532616)) (node (lf 12148088997) (lf 5839167571) (lf 3375425) (lf 12148088997))) (node (node (lf 13355835527) (lf 3959857203) (lf 140202833862863) (lf 3383707)) (node (lf 29139004497941) (lf 811075) (lf 202317522370640) (lf 17046986878)) (node (lf 1269787) (lf 1679437) (lf 3244303) (lf 15772418144)) (node (lf 1035923583015338118) (lf 120960574849172) (lf 3424585) (lf 1035923583015338118))) (node (node (lf 79791760605864921497911300) (lf 103366442524820) (lf 15906709701) (lf 15771762704)) (node (lf 117108525670547) (lf 1630279) (lf 2089191) (lf 116560312827956)) (node (lf 10478164998020038557708) (lf 5436465167) (lf 3440927) (lf 10478164998020038557708)) (node (lf 385069) (lf 14967070875) (lf 3424599) (lf 385069)))) (node (node (node (lf 1597575) (lf 3288719399) (lf 123709890928797) (lf 3539303)) (node (lf 112710479093893) (lf 12819341499) (lf 16712016041) (lf 98966515908636)) (node (lf 5838675991) (lf 40136939708425) (lf 15839494332) (lf 1925315)) (node (lf 303139) (lf 5436416017) (lf 3473717) (lf 303139))) (node (node (lf 7231862348606289805445) (lf 401455) (lf 8523620447) (lf 3375481)) (node (lf 10134659219) (lf 851282596235411612) (lf 8523735143) (lf 1597603)) (node (lf 1261021641035644936) (lf 745549) (lf 3252619) (lf 14227955796)) (node (lf 1368103) (lf 5839151123) (lf 3506497) (lf 1368103))) (node (node (lf 13745036271623) (lf 1482805) (lf 1585320401457348688) (lf 3506559)) (node (lf 46732801155093) (lf 46734412161093) (lf 202317522141232) (lf 109962437656616)) (node (lf 120407060603027) (lf 6241755205) (lf 3178773) (lf 15772467302)) (node (lf 1333091880732508168) (lf 52232641372183) (lf 3162443) (lf 1333091880732508168))) (node (node (lf 110511187370119) (lf 20804157478) (lf 15839592644) (lf 10939990040)) (node (lf 117108525703317) (lf 47833655336967) (lf 3080313) (lf 12080472116)) (node (lf 103914654638229) (lf 7449862223) (lf 3227941) (lf 103914654638229)) (node (lf 1532077) (lf 53332555816989) (lf 3178845) (lf 1532077)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 14832804045) (lf 3285391)) (node (lf 26939175854089) (lf 4094124061) (lf 1925227) (lf 116558702215196)) (node (lf 188435) (lf 1477224663142154248) (lf 210015244730478) (lf 17047249022)) (node (lf 1351843) (lf 123709085573265) (lf 3408183) (lf 1351843))) (node (node (lf 4764803079) (lf 401449) (lf 69825364418639) (lf 3473785)) (node (lf 1220629) (lf 2621500) (lf 8523735087) (lf 15033720928)) (node (lf 153933305774088) (lf 12175328519692063703106) (lf 3350935) (lf 123159664394326)) (node (lf 6912548903) (lf 1531274456545771540) (lf 3260741) (lf 6912548903))) (node (node (lf 22541666164741) (lf 1387141674136125460) (lf 193520556802128) (lf 98965710602256)) (node (lf 46732801122309) (lf 117111747322053) (lf 1007667) (lf 126455112319016)) (node (lf 1286173) (lf 14832771277) (lf 3424537) (lf 16644923512)) (node (lf 128104447385737) (lf 1540282755446259734) (lf 3342667) (lf 128104447385737))) (node (node (lf 110510650499205) (lf 170427658059798) (lf 1892455) (lf 13087473688)) (node (lf 99516339626117) (lf 98530627489893313900199942) (lf 3080313) (lf 13422362691)) (node (lf 8117414157133615939724) (lf 14966989007) (lf 3375401) (lf 8117414157133615939724)) (node (lf 1925295) (lf 53332555702301) (lf 3375457) (lf 1925295)))) (node (node (node (lf 4630618117) (lf 11879702671) (lf 53332690034775) (lf 3441009)) (node (lf 7674566190327676371080) (lf 11658617006051033448476) (lf 1007723) (lf 10469859356)) (node (lf 5838659591) (lf 114912455614601) (lf 17249067257) (lf 126457259802696)) (node (lf 29139809902597) (lf 123709085524113) (lf 3522871) (lf 29139809902597))) (node (node (lf 4765048839) (lf 97318390276241) (lf 123710025195735) (lf 3219847)) (node (lf 29139004465171) (lf 1597507) (lf 1144045712696787118) (lf 1925283)) (node (lf 828750302635278484) (lf 1695939) (lf 3547567) (lf 136353804124246)) (node (lf 88859811084653856798556166) (lf 121510330671253) (lf 3293511) (lf 88859811084653856798556166))) (node (node (lf 40133852274697) (lf 103916265447573) (lf 1153045214564941984) (lf 116557896908816)) (node (lf 86321931657363) (lf 13490495621) (lf 1666398938913718322) (lf 139649252048936)) (node (lf 51129237020685) (lf 1695823) (lf 3293467) (lf 51129237020685)) (node (lf 8560081976655523119240) (lf 6241869851) (lf 3490133) (lf 8560081976655523119240))) (node (node (lf 92919001391241) (lf 136901614182553) (lf 1612345298024710182) (lf 123155503644696)) (node (lf 6641530511650192507012) (lf 113812943986823) (lf 8523833435) (lf 14362001475)) (node (lf 157236471218190) (lf 53331750412361) (lf 3195179) (lf 157236471218190)) (node (lf 3288703013) (lf 12839352759550854397980) (lf 3490145) (lf 3288703013))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf42281c49f0a05 0x1064351475f85da 0x1d86149829b0a1e 0x1d8e2ab86350bf5) (w 0x14623b2c3a707a5 0x178c1eb476789aa 0x4d43b4c5530a82 0x1db621483d68ed7)) (q (w 0x9143b7c0cf04ad 0x1dce32385e28ee3 0x136c13947758b86 0x14f4305859d08fe) (w 0xf5c2f485eb0a76 0x165229dc2ed036e 0x1de62a987778c8e 0x1dee122813104e2))) (q (q (w 0x6c4137477d819e 0x15b42c081a103d6 0x149c29685290a5e 0x454098477f8006) (w 0x1e0e25785168f03 0x5a60b480b102a5 0x5cc0bc829102a9 0x1e1e3b985528f0b)) (q (w 0x14643c4c4d704e1 0x14f4325859d0f17 0x1e362f385eb0a72 0x9c23c7c4dd07a5) (w 0x1e4e0908791848a 0x19123cac3a7076d 0x4841ea47978c8e 0xf4a3cdc3a70f33)))) (q (q (q (w 0xe9c090843b0f1a 0x110c17e83da8f3b 0x3f416e83c48f3f 0x1db6087876c8f43) (w 0x13cc32286470c5d 0x1e9607a83c28f47 0x9fc3d3c49309f9 0x1bac36485230f53)) (q (w 0x176a3d5c6f30dca 0x16a23d6c5e30c8e 0x191c2fb47af8c86 0x11543d9c6450f63) (w 0x150431484de8f6b 0x9e413e86dc8c53 0x182c31185e88f6f 0x1eee3bb858a8f73))) (q (q (w 0x17e42eec6430bb9 0x178e3d885e28f7b 0x16bc3dfc6010bfd 0x16323e1c4550f83) (w 0x1efc22947af8f5e 0x135428a47c58c9e 0xf023e4c3d10f8f 0x9fc37942d785ae)) (q (w 0xf6a3dbc7b70d92 0x9ec3d347cb8606 0x1f3e32385a68f9b 0x169a3e8c5210a19) (w 0xaec13787d38eee 0x1a8c13f868c8fab 0x85610a826e8faf 0x94a3ecc24504b1))))) (q (q (q (q (w 0x13943a04253848a 0x191c30d47db89c2 0xaea3efc6070fbb 0x3d439a47e18fa6) (w 0x14f431c47e38dea 0x17fe2ff87e589e6 0xcdc2c285f50ba9 0x139438d47e783d6)) (q (w 0x1fae07482668fd3 0xdb61b683710f91 0x161a3e4c2930a19 0x18c22c3c1eb0a6e) (w 0x13cc3f6c58d0c86 0x1d9c1e847ef8fb2 0x1fce155850c8fe3 0xaea3fac4190785))) (q (q (w 0x1fe622a87f78f82 0x522c6c6430b19 0x1642389c6c30e26 0x19123fdc5df0c02) (w 0x1ebc15e47cf8f9e 0x177e30085de8ffb 0x1ffe0cb819903c1 0x16ac319c6350c65)) (q (w 0xaec401c4f11003 0x201e2ee8630900b 0x1f2a404c4f30772 0x191c303480b887e) (w 0x203e27f8518901b 0x1f422c2c58503d5 0x1f743224811881a 0x1f7628d84cf0c8b)))) (q (q (q (w 0xfa2409c4150fe5 0x201c2774815829e 0x20663b383d2902f 0xf1240dc7d3056d) (w 0x8dc15e481d85b6 0xdf4026832a903f 0x19ec13e86e69043 0x20962d382b69047)) (q (w 0x209e2bc86350b55 0x11ca414c1cb057a 0x66c0e5482b85b6 0x192c2f587f0905b) (w 0x16642ce85390a7a 0x179a29cc42704de 0x1fc632585e78c6a 0x137428c882f87a2))) (q (q (w 0x14e6213853909ae 0x17ec418c6350b8d 0x166631a85989067 0x18b429648358c96) (w 0x20e60018581106f 0x15e2154c2a903f9 0xa8c15445798c6a 0xc41b85d08547)) (q (w 0x1ec42ca42a9866e 0x15042ca82728f63 0x20ee1228254906f 0x11c241ec42f08a9) (w 0x914137483f8952 0xa9415681fc9083 0x11543d98518855b 0x14d2422c42f1087)))))) (q (q (q (q (q (w 0x18042f545358a6e 0xb4a423c59d0a6f 0x173c2dac5290b6a 0x1f0415b4849866e) (w 0xada426c4511097 0x213e12b87af8f5e 0x15062a085951081 0xaea2cac38b08ad)) (q (w 0x16743c94851846e 0x9ca29ec5eb0a7a 0x18042e54847908e 0x157629f855c90a7) (w 0x3243474855826e 0x14bc29680028d1f 0x14be02e81348a5b 0x167a2bec53f0af9))) (q (q (w 0x215e137859f8a7e 0x18c42cc38b062d 0x217606787d890b7 0x7aa29fc53f0b25) (w 0x20cc22b45939072 0x20e61c583129067 0x9ba2c0c58103d5 0x18c18a485f89b6)) (q (w 0x17462e8833690c3 0xa8615382a103f9 0x17f4153c6230c41 0x218e22b84d10c43) (w 0x1df2432c0cf04b1 0x188c2e4477d821a 0x1a3a433c5590b93 0x219c09b468f819e)))) (q (q (q (w 0x21ae26b851890d3 0x22c0bc486d84de 0x18c02f865490df 0x18c434885890e3) (w 0x21ce086827490d3 0xed243ac5dd0aa9 0x149c001487787e6 0xfd41db45298a52)) (q (w 0x21ee311857a90f3 0x16d4293487d8ab2 0x1e1c1ea45278006 0x16d61d381150f02) (w 0xf5243fc3f508a1 0x21d40984881908e 0x4341394883876e 0x221e0888134910b))) (q (q (w 0x16ac2abc6350aad 0x222e15d81311113 0x32c446c059026d 0x22462148740911f) (w 0xf52449c2e308e5 0x222409a489589ba 0x169c15d4889857a 0x22662148454912f)) (q (w 0x226e1eb85e308a9 0xf02433c8670269 0x109c36f489d85b6 0x2154301489f8da6) (w 0xe2c425845690ab 0x28c04683a09097 0x115a1d0c183013a 0xfd4450c2bb0f82))))) (q (q (q (q (w 0x22961c5889a9147 0x13f2453c6470aed 0x178c22748a984fe 0x22b611d82b89157) (w 0x95a457c1ab04d1 0x1f4c13a47bb8f76 0xdd422e48b18576 0x22d606485b49167)) (q (w 0x15ec31185590269 0x1ff412b457b839e 0x22de21d85188ffb 0x13f245cc063039d) (w 0x12bc28a48bb891a 0x5240a587e6917b 0x52e31a864a8293 0x22fe3b287ad076d))) (q (q (w 0x230624087b907a9 0xc52461c4d908fd 0x18d430f48c58eea 0x232630484c9118f) (w 0x11f2465c61b099d 0x1eb41ea48c99192 0x1e561d382ed0f2a 0x17a413b84dd07b1)) (q (w 0x183423f42778b36 0x17ae2f584db0c02 0x22023d6c4d308f5 0x9da2f5c3d50bd6) (w 0x118a13bc1210876 0x1c9a466c4110732 0x52c30448cf891a 0x182e311860a8297)))) (q (q (q (w 0x234621f840708bd 0x9b2303c8a70c0d 0x231c2e348a781da 0x230e46183d48b8f) (w 0xf5c463c7730c5d 0xf4a469c2ed09de 0xe9c46ac4ef118e 0x13bc40383b691af)) (q (w 0x11d62528474900f 0x172a46cc4af0e59 0x231c27745cb8fca 0x236e07a83c48fcb) (w 0xa46ec43b11ad 0x21c0a445358a6a 0x17aa043c16502ce 0x1c9c1d3816585da))) (q (q (w 0x146a46fc7350e82 0x171c18b48e18f9e 0x171e1c784af099e 0x1322471c62f09dd) (w 0x16cc2d848e5895e 0x1fc63f883d28b63 0x230625782ed1181 0x1822473c14b0a35)) (q (w 0x10341e146098c6a 0x23a61ba832a8c6b 0x15aa45fc3a7117d 0x119c284456b8b66) (w 0x130625184c091d7 0xc22185c2cb0615 0xb2417243098596 0x71e0cc81c685cb))))))) (q (q (q (q (q (q (w 0x6b225fc4a3097d 0x126425341ad832e 0x6fe0c881be894f 0xb4a16ac2c105a9) (w 0xb0c17b42d38582 0xbee16182fa85ef 0x12f217cc2c305f1 0x127423244bd8936)) (q (w 0x6860c781a088cb 0x9d20d1c18f0345 0x10dc1b648ed8242 0x63e0c7877e86db) (w 0xa299c5330005 0x14c4001452b8a56 0x14c62bf81ea8007 0x8620f5c58303d5))) (q (q (w 0x168414642198b12 0x15fe2e78336851b 0xcda2c1c5d3066d 0x175c19b45898baa) (w 0xdce2ec8372866f 0x137a232c60508c9 0x190428144df8c56 0x159632385648a07)) (q (w 0xa321b9c64706e5 0x190c26f428d8c86 0x152e311854a89bf 0x156a10cc6230431) (w 0x18042b4455b8c02 0x158e2d985628ad3 0x15fa2a6c5b30a99 0x18fc295457f8c7a)))) (q (q (q (w 0x14c631f85308a57 0x15d22b7c62d0add 0x18b42de45758c5a 0x16ce30b85b68b43) (w 0x7aa001c6170005 0x185c2c141eb8c2e 0x15262fa85488b07 0x16fa2afc5f50abd)) (q (w 0x17d42f945b78bea 0x14ce2fa85328b7b 0x15822c4c5f50b11 0x1c3c00a45618b4a) (w 0xcfe19f80148b4b 0x52164c2c90029 0xb2c00a42bf857e 0xcee19d80148597))) (q (q (w 0x521a1c3430029 0x1be400a45bf8d9a 0x174e37e80148b9f 0x522eac7170029) (w 0x1c2400a45d78e02 0x17ce33b80148bb3 0x522fac7050029 0x196c00a46018dc6)) (q (w 0x5634980148c0b 0xd12009c0130689 0x241a246178d5e 0x3e00783448013) (w 0x16921a2c6bf0c2d 0x1ab415f45a58d7e 0x11960ca8464857f 0x173a2dfc6a70b7d))))) (q (q (q (q (w 0x1acc2e945cf8d62 0x175636385d48ba7 0x17622ebc6b50bad 0x19bc2f945d98d76) (w 0x17d635b85f48be7 0x1812300c6a90c01 0x1a2c00a46058ca6 0x185e40182bc802b)) (q (w 0x188e3c987d30565 0x92612482470b25 0x2400780130e25 0x484138462b8eae) (w 0x19442cf82708c5b 0x1104223800e8c7b 0x19063f682568c7f 0x9a2321c24509e2))) (q (q (w 0x200415b4647834e 0xa6c30b465389e6 0x38c07985be8cb7 0x1b9417686ec8cef) (w 0x1abe25786ec8d27 0x188a35fc23b1009 0x1eec3c946238536 0x1e343b246cd848a)) (q (w 0x1be614d82b68dc7 0xaa237ec37d0149 0xc62154c3ab0752 0x20cc18c47018716) (w 0x6cc0dc85928e0b 0x1c26083852c8b27 0xcda387c421101d 0x4da38bc3830712)))) (q (q (q (w 0x108c228477f818a 0x126424d84c88fa7 0x203e2ae86269003 0x184e2c48613094d) (w 0x108438787b308a1 0x93413847b387da 0xed2477c1071067 0x108422848f187da)) (q (w 0x1f4a47ac3ed11e7 0x41409847d387da 0x11243154105817a 0x23de26e82708893) (w 0xa7e14f81eb0b45 0x23ca001c0030aa1 0x6dc23f455187de 0x23ce217851a8b47))) (q (q (w 0x23e607480fd057d 0xf0a47dc2ff0645 0x23fe20c88fd81f6 0x14ca480c41705ad) (w 0x135c13749038172 0x2400785d4920b 0x129426349078eb6 0x242e257847a9213)) (q (w 0x221a486c38908ad 0x126c263490f80a2 0x44438449118932 0x244e08682708e13) (w 0x1e2a48ac56b02f9 0x17dc2cf878b8f2e 0x92c26f49178c06 0x246e10985169233)))))) (q (q (q (q (q (w 0x247616282c10769 0x246a48fc2130a35 0x11fa482c20f120a 0x83c13a492189b6) (w 0xe00180dc9247 0x11ea01ec03d08fd 0xec01e40dd86de 0x24962ae863a807b)) (q (w 0x602493c4f5026a 0x2e41ff49298126 0x160c29685f1017a 0x126c28a492b8ba2) (w 0x140428c492d893e 0x24c61088180925f 0xada499c92509ed 0x18c18b49358526))) (q (q (w 0x846108817a926f 0x7421e3c2cd078d 0xf1a43ec13710fa 0x40c1ed43c7816e) (w 0x24ee20e83da9273 0xb9c49d493d8206 0x24fe28085169277 0x250627a860b0c6d)) (q (w 0x175a4a1c0130595 0x1cf40098009001e 0xaec41381ce928b 0x251e2d882b6904f) (w 0x25262ab85ab056d 0xaea4a5c7970a35 0x1ddc3c548e191c2 0x181e30381ce8f17)))) (q (q (q (w 0x25362ac85c90631 0xf6a4a7c5c105ed 0x183a4a8c10305ce 0x10842c449538b3e) (w 0x1de413a49558856 0x10ac21085d092af 0x23c61d488f092b3 0x241e3ad8013120d)) (q (w 0x146a4a5c94b0bed 0x1f04228495b8ca2 0x25762d882ba8f83 0x11524afc19704c9) (w 0x258e09b89618ec6 0x250e17e83031285 0x25962d3877704e1 0x225a48bc91708a9))) (q (q (w 0x6dc45848978f16 0x25a607483c492cf 0xeda4b5c1b7104d 0xc8a4b6c4510f7a) (w 0x10bc470496f8086 0x8b611682ba92e3 0x1bea06ec2eb01b9 0xfc17b4973923a)) (q (w 0x25d60dd826e85ef 0x14cc38481bd04e5 0xc4a4bbc5850b02 0x17fc228497985ce) (w 0xb0418986f692f7 0x10b422a497d8586 0x260640b891c92ff 0x6fa4c1c7bf0c71))))) (q (q (q (q (w 0xe4c23049858246 0x26261d38806930f 0x262e03d80f10289 0xf224c6c41d07a1) (w 0xa9c263498f881a 0x264e327851a9323 0xf4a2e3c2ed0b8d 0x11522f1c4510bc6)) (q (w 0x26561c584ef1306 0x13424cbc0730289 0xbac23d49998722 0x12bc28d499b8962) (w 0x115a4cfc42f133b 0x1d92310c4cf0c42 0x14043f349a18242 0x146c28c836b096e))) (q (q (w 0xdae3b9879707a2 0x264e25785371325 0xf224d1c77307a5 0x13544d149a585b6) (w 0x211622a88450bee 0xdca4d1c4b50a29 0x1dcc25a82e906da 0x1ee423d436d8f2e)) (q (w 0x1ee63dc847e86e7 0x171a4d3c2cd0781 0x88428e405f80be 0x26a62e183168b8f) (w 0x23020adc15b02f9 0x25bc3cf48c1874e 0xefc205800f0726 0xeda4b7c3030806)))) (q (q (q (w 0xf521f0c3dd07c2 0x157c0a649ab822a 0x25c118817b0b0a 0x61c09a86590576) (w 0x26aa04bc6910d56 0x33c40442318fca 0xed24d6c2c1058a 0x1ddc3174817902e)) (q (w 0x9c44d8c4f3135f 0x95a4dac2451367 0xac1e149b7848a 0x157409849b98782) (w 0x26f606381309377 0x17b24dfc1150f21 0x1e341ec495d92ba 0xfd41de49c18876))) (q (q (w 0x109c3c649c38192 0xb041618838938b 0xb1416189aa9073 0x245648a85ec938f) (w 0xb0c090843b07b2 0x138438a8147058a 0x95a4e4c4e50dfe 0x10a42f147fb8ff6)) (q (w 0x238a4e6c1211397 0xb0c3cc49cf8c52 0xe7c4be49d1858a 0x40c4da49d386fa) (w 0x18bc3b989d093ab 0x275e37f89d189e6 0x24624ecc27904cd 0x246616382c50516)))))))) (q (q (q (q (q (q (q (w 0x13cc317880d1215 0x13a427587150e0e 0x22ca485c2c70586 0x23c3c248b38886) (w 0x1e1635f8658811f 0x11724edc0b71011 0x27024eec4430726 0x270609082c50586)) (q (w 0x277e16282c307a9 0xafa4f0c9810df5 0x26024f1c0130012 0xc8a4c0c6fb07d6) (w 0x35412b49e585be 0x82610481ac93cf 0x168e16382c30b45 0x143a4f4c8090df5))) (q (q (w 0x15bc0d049eb8832 0x18ec2cf891293db 0x26e24f7c24509e6 0x80414f49b9881a) (w 0x31c32049f19232 0x190612284f30536 0x1c524f9c59f0c59 0x10bc3fc49f589c2)) (q (w 0x148c20a850c8ff3 0x27e6291881293ef 0x11824fdc4e50dfd 0x123c27e49fd872e) (w 0x280613e826693ff 0x270628f89c10e29 0xf62501c2451225 0x123c365453d8a7a)))) (q (q (q (w 0x281e4b282b6940b 0x14f2504c1b71081 0x52c23d453d8242 0xb1c16184af0f06) (w 0x282e12284de8297 0x454257837313bd 0x139427186ff0e0e 0x280a506c2c70586)) (q (w 0x121c3834a038b3e 0x2142508c5a3141f 0x168c3078a138b62 0x121c383848f0d96) (w 0x5f42b4859c942b 0x11ca50bc10d1226 0x117a41fc83f05ca 0x1dd44d54a19830a))) (q (q (w 0x215c3074a1b862a 0x52c24184d7143b 0x6dc16382c3095e 0x287e16d846e8297) (w 0x20e229cc1b70a71 0xa6c12b45cb8b96 0x27443884839848a 0x248c4f849d19392)) (q (w 0x1c2c35582bb056e 0x26ca4f8c59f0b62 0x3bc3fa49b389ae 0x273e12289ce9443) (w 0xc9a511c2c7058a 0x5ac2864a25860a 0x28a614d8642944f 0x1c444e8890b0dfd))))) (q (q (q (q (w 0x26c43c9490b9392 0x13cc46389de9393 0x27461cc845c918f 0x277e1cc82d90645) (w 0x2692515c93502e9 0x246404b4a2d81ea 0x196408682b7045a 0xee40648691030e)) (q (w 0x16c42ae856b0bba 0x1c2c162863b0c62 0x619a82c10002 0x13d431d810d1375) (w 0x49407080b4812f 0x1e7c405800e9233 0x25064a085a29017 0x1b2a4f1c00f13c5))) (q (q (w 0x278a4a0c7071282 0x277c40549e38e1a 0x202e03781270606 0x250624484911281) (w 0x277e386880b13ad 0xcaa517c40d1459 0xfa2518c3931282 0x6ac2394a33880a)) (q (w 0x277c4858919057e 0x237438a4a359282 0x38405a84e70206 0xc2c23981ab057e) (w 0x25041938a350dfe 0x28bc37d8a311216 0x24644eb40b593be 0x2d416f88dd857e)))) (q (q (q (w 0x237205ac9df1216 0x242c4ef80b500f6 0x3245158690816b 0x42d885dd0772) (w 0xb14279863b0c62 0xec44c0890b0582 0xb144ed80b50cea 0x25bc1e048dd8582)) (q (w 0x246411886fe9233 0xb1438682c311f2 0x237437d82db131e 0xfa205ac0b50cea) (w 0xb14404470d887e 0xaac0ba48dd8582 0x3240008691082a 0x648588dd09ea))) (q (q (w 0x600086350df5 0x40c290878b0e29 0x117409e8463083a 0xe3c02686590312) (w 0x25f418a83eb06fa 0x18e42ee885312e6 0xb0c27786310c5e 0x19d405a86f70582)) (q (w 0x4c2000c6350002 0x25c33a40b5821a 0x2dc4f480b701ea 0x616082c50002) (w 0x1bec16082c513b5 0x1fee3fd83b88f17 0x278a46ec8ad0cb1 0x1bfc47cc43f0886)))))) (q (q (q (q (q (w 0x274c22e841d07a2 0x246616282c311ba 0xa4c48c808d11b9 0x1a440c2817302ea) (w 0x25cc1dc83eb01aa 0x16c42ee877310a6 0x18c431786390cea 0xb1427989ad0c76)) (q (w 0x1bec370890b0582 0x20223c5c0010f16 0x202616082c501aa 0x5cc149835b1231) (w 0x242c07783c902ea 0x1dcc31d85b1081e 0x13cc31c88530c5e 0x244c33a41738f16))) (q (q (w 0x18ec2cf824502e6 0x5ce00086e109e6 0x5ce0b981870f09 0x14721adc44107d1) (w 0x1be21bcc37706f2 0x1e2e279863b0b62 0x437081730d22 0x5ce03d89e48003)) (q (w 0x116a46ec3550781 0x284438849198a46 0x1c44502880d0002 0x26fc370496f8002) (w 0x1b2c13f827b0cea 0x1c1c2578483036e 0x139427187150dfe 0x120e16382c309c2)))) (q (q (q (w 0x1ddc406896f09fa 0x1c424b7c0010e22 0x11ea4b9c00109c6 0x25cc38382c70586) (w 0x19d408a82709303 0x52c36549d384fe 0x183c2cf89d313af 0x1bfc27e82451302)) (q (w 0x12bc000871109ca 0x275a4c0c9730e0e 0x26044e9c6e104f6 0x1c1c000871109fa) (w 0x438889f512e6 0x4270871092e7 0x123c38849818e2a 0x1b2a4ebc9730002))) (q (q (w 0x183c2cf89d71412 0xb0c4c084af08f6 0x438889d3058e 0x6dc13b49d39302) (w 0xe3c26742778586 0x62432c89d78476 0x276c4c6846093b7 0x1e9c37b8a0d0cea)) (q (w 0x139437f82770d96 0x1834305853713a6 0xb0c4c084af08f6 0x438882c7058a) (w 0x25cc507896f0c36 0x14f213bc0010e22 0x14f620e82c50586 0x4388852304ed))))) (q (q (q (q (w 0xafe07182be84ef 0x132a4b7c1890745 0x8e425785a30fbe 0x12944f183970cb2) (w 0xdf4485850907d2 0x132e00087110a46 0x8e42d180610c0d 0xe4c1cb86f70cb2)) (q (w 0x6dc265840513c6 0x138427187150e0e 0x18613b80010e22 0x9d40db84e30e0d) (w 0x4841ec85ed0b3e 0x18420e88f90dfe 0x438882c50586 0x9ec29e86e080c3))) (q (q (w 0x1834429897c8997 0xb1c161830d08f6 0x1c1c2708715095e 0x28cc4f1453d89c6) (w 0x242c29e86f70726 0x4388827706fa 0x181e29e86f68b47 0x168c22c84cb0f4e)) (q (w 0x18436584e50dfe 0x9dc1be80010e22 0x429e871080c3 0x1841cc86f706fa) (w 0xe2c303400184ee 0x18600087030dee 0x167c30584830f4d 0x1844e385ed0bd2)))) (q (q (q (w 0x184454867480c3 0x52c3834061942a 0x1b2c27084e30e2a 0x8dc267406180c2) (w 0x270403089fa8297 0x9de2cf895a80c3 0x146a030c06113f5 0x40c13844838f6a)) (q (w 0x14f60ea83268997 0x115a2d1c08d0149 0x2dc1f581371042 0x27c2303c81d0782) (w 0x1bec4d689c3021a 0x18c42ee863b0582 0x1c44000870309e6 0xb6c303460d80c2))) (q (q (w 0x18e42ae87bf0c1a 0x1bdc27989410c76 0x1c4400087030b96 0xafc40e460780c2) (w 0xb6c193806f00f6 0x1ec0d6882a857f 0xdd419588db010a 0x287c25582db057e)) (q (w 0x10244f185cb0dee 0x1c440008703082e 0x2504303867500c2 0x438185cb0dee) (w 0xc8a03dc0610e22 0xf6c03782bf86ee 0x10a4228460d824e 0x1ec40b86fa8fbf))))))) (q (q (q (q (q (q (w 0x1c4416082c507d6 0xfd44f0407b80c2 0x1c4400087030762 0x16c449a481780c2) (w 0x1c44410c4f30c76 0x8b40f548f980c2 0xa6432c85130a06 0xadc0c18525052a)) (q (w 0x1aac47c81750a1a 0x288c48583350e16 0x18ec2d888090d22 0x18c42ee83b9016e) (w 0x227437d82c109e6 0x172c37b86070cea 0x18438880010e06 0x1e120f5c2c500f6))) (q (q (w 0xaac07681750306 0x7ac37088170d22 0x19d444e86fb1216 0x1c0c2e586f70c0e) (w 0x1ec03087110002 0x11cc104846e8003 0x1ee071881c80c3 0xf020bac06f0285)) (q (w 0x148428441eb881a 0x9a219ac40d0413 0x107422e450381ea 0x69c07082688b97) (w 0x1966155826a8c0f 0x174a33ac78f04e5 0x1cc400780090026 0x38407885d28d57)))) (q (q (q (w 0x88611084be8f0b 0xcda404c1a704c9 0x6b240bc35307ba 0x2dc32341ad805a) (w 0x242e156850e91f3 0x250606180d70a69 0x2400780130be5 0x1014386495b8d0a)) (q (w 0xe4c1cc800e8e1b 0x25f63c7827092e7 0x26063b98777022a 0x1152124c24904ad) (w 0x43c46a498d871a 0x102c16b48d5874e 0x9cc01f83d485af 0x18ec317859f0ee6))) (q (q (w 0x14dc3b249ad8246 0x1e4c09089c18b3a 0xf4c3d18766938f 0x4c23f2c43b0fca) (w 0x1e5c4cf49339266 0x25264a4813093a7 0x236a4edc4af08f9 0x4da235c50308d6)) (q (w 0x1f92281c4f3124a 0x1f1c1e947e5821e 0x249602e81368f8f 0x6444efc9b104dd) (w 0x1e92360c6c10326 0x6444ed49e1881a 0x1b1435c8a1d032a 0x64c0c884e109c6))))) (q (q (q (q (w 0x211c1e941918d82 0x656149850e8327 0x145a35cc8e708f9 0xd6417246c1906a) (w 0xd66324851885cb 0x2432362c5bb05f1 0x15042bb484787e6 0x239e20c850c8a83)) (q (w 0x118a486c0850279 0x13fc26f49db86ee 0x27961a583fe93c7 0xaea4f4c2e7064d) (w 0x21024f8c87b0b5a 0x103444e49b19362 0xb1e163846493eb 0x2372232c0f50f09))) (q (q (w 0x126440b478586ae 0x181e13c8606902f 0xdb2309c4990c25 0x109c422436d886e) (w 0xdb61c0836c908b 0x237636e80830cd1 0x27ee36e80710e25 0x28161f683f3066d)) (q (w 0x3160c880c51205 0x149a473c2ab11cd 0x9f423545278322 0x240e074864688d7) (w 0xbb41d7810907a9 0x4c43c38764941b 0x283e144826e8f0f 0x84c42fc85f08f9)))) (q (q (q (w 0x2856176847a9423 0x175250fc10907a5 0x115a511c127024a 0xf52515c4ef1306) (w 0x9341394a2f85da 0x153c06c4a318236 0x265a06cc1910a52 0x38409f499781e2)) (q (w 0x10bc4484a33824a 0x28d621d88189123 0x276c22f4a378242 0x46c09180d893b7) (w 0x105428740d9822a 0x83c10b84ce9473 0x268e26a89a29477 0x131c26782030c25))) (q (q (w 0x1ed63da88bc947b 0x259612289650569 0x126024804b07b5 0x28fe021804507b5) (w 0x145627f84310a29 0x2906087843307a5 0xbe2521c9b30a2d 0x10dc3f345c18b82)) (q (w 0x1dba522c1910862 0xe5c004476f848e 0x12ac2844a47873a 0x292e08781349493) (w 0x293622a834b08a1 0x21a0a4c1910291 0x6442c940878322 0x14a60c885288b27)))))) (q (q (q (q (q (w 0xaa2295c1910a55 0x64429a42a98322 0x14b60c8852c8a6b 0x1612299c1910a65) (w 0x6442c345858322 0x16060c885808b0f 0x1f9a298c1910a61 0x64414f47e78322)) (q (w 0x24ae0c8892a853f 0x1c22001c1910005 0x6444bb47098322 0xdae0c8836a92ef) (w 0x2502124c1910491 0x3ac38941918322 0x21ac427494181be 0x160c2f84a4f885e))) (q (q (w 0x14d2529c9e514a3 0x2fc0be817f0072 0x5fa05fc0d102b2 0x6440a6817d0072) (w 0x17bc05f89e50186 0xd9419b857f0ac2 0x126c2288455149a 0x16bc3df85a70aca)) (q (w 0x2fe29985848073 0xe2068c11f07a5 0x140452782b70002 0x10bc28d870f0a32) (w 0x566067884e8073 0x19422b0c191066d 0xe601c89e5928e 0x150e03385290a85)))) (q (q (q (w 0x293e0d085330ae1 0x133a52ac38b0fb9 0xfb44b64a578716 0x109c28d496d883e) (w 0x296e271875294b3 0x4543c34a5d89c2 0x2400785f48f0f 0xcda52fc7470026)) (q (w 0xba41894a618a6a 0xe2c4244a6386fe 0x9cc26d847c94cb 0x18ec317859f101a) (w 0x4f2533c4f5036e 0x293a534c127147e 0x29ae12a82570042 0x29b6212841f0ba1))) (q (q (w 0x29824f3c29b13cd 0x12842854a6f859e 0x29ce05b87d894e3 0x29d62e885a105f1) (w 0x17aa46bc12111ad 0x2bc0a24a778242 0x167c5044a798286 0x29f60db887294f7)) (q (w 0x6dc0e74a7f8eee 0x2a0e217844e9503 0x29e40a181270b49 0x14d4258894e8b4b) (w 0x1cf24a7c47d08fe 0x1474274841d1342 0x136c50a44a38946 0x1dcc3cb8a368a3b))))) (q (q (q (q (w 0x121253cc4f30c5e 0x14d42e04a8585ce 0x27ae4f586a08b83 0x2a1e13984dd1355) (w 0x7c423881ad08dd 0x48444b41ad8942 0x45444b41f1884e 0x37c1654897884e)) (q (w 0x2a260c1813d01d6 0x1422545c36314c1 0x1e5c4364a8d8942 0x21b631d862f0b3e) (w 0x23dc4d54a8f89e6 0x1dcc31d859f022a 0xa6c4f548f78c5e 0x161a4f5c4a10526))) (q (q (w 0xca2548c2950532 0x24841374a938102 0x203431d859f036e 0x48c46149218c5e) (w 0x72412048c385ea 0x164e2c981ca8483 0x1f9a54ac04b0611 0x94415e4a978966)) (q (w 0x2824271874e9533 0x9fc13e86db0de2 0x2a76272873c9537 0x1d3c257851b084e) (w 0x1e0454e4a9f89c6 0x105439886a10192 0x1a1454f8747081a 0x1ddc3cb85571536)))) (q (q (q (w 0xa4c15b85a70b56 0x1d6c250850914e2 0x206c4df4a9b89c2 0x2a6e54d84fc9037) (w 0x27ac37880f504cd 0x19442d882b70526 0x138c3a784af0a36 0x1d6c272873d084e)) (q (w 0x2a6c29187470a3e 0x192c2f389a093d7 0x1d3c25787310a36 0x139439e842709c6) (w 0x148c3a3851f0eb6 0x6b24d0c9eb1536 0x6b64d0827f04fa 0x17dc269880d1429))) (q (q (w 0x12bc1c584550f6a 0x18f428d47b5884e 0x109c08a89c50f1e 0x1d3c4f5c4af1343) (w 0x1a1428f875b09c6 0x2a6c2918747035a 0x2a6e11987e6835b 0x21020d6c1ad1539)) (q (w 0x4544604a9d835e 0x109c22748c1836e 0x1fc3334a9f8716 0x6b424786da9543) (w 0x1f063e082bc9547 0x22f231ec78f0c79 0xa4c15a482f905e 0x13643048a14954b))))))))) (q (q (q (q (q (q (q (q (w 0x12bc45e882f0c96 0x2a94538482f85da 0xbb4240860f0b62 0x13e4272873d036e) (w 0x12343a78723095e 0x6b4270875b090e 0x1c220d6caa3046e 0x16e416a448180b2)) (q (w 0x268c1e842d58a6a 0xaac51c436186c2 0x18c18c44f98942 0x1c8e1cf845c8b73) (w 0x13e635084f90de1 0x268e0d688050ead 0x14d2538c6db046e 0x18ba551c1090226))) (q (q (w 0x1d5c34284f71302 0x10345464aa5835a 0x1a8651c86a0951b 0x21b44d9803b037d) (w 0x24bc25785310ae6 0x18bc3cb85190a36 0x29c40e4849709e6 0x8bc11981ad0eae)) (q (w 0x2a9439e84e90eb6 0x8cc15a44979346 0x26ce38b84549347 0x13e606780c909f1) (w 0x1a82538c22f0b09 0x13e405a46a18536 0x1d5c277863b0aba 0x2d63a38685035a)))) (q (q (q (w 0x1cc420688210a1d 0x6b43ab84a1016a 0xfcc22b40b58e8e 0x142c274852489f3) (w 0xadc149844d0942 0xdc01a8a868a17 0x10a424b4685822a 0x6b42854497816a)) (q (w 0x18ec2d884970e7a 0x2d40d6875709ee 0x125e01f8534816b 0x1342285c5310ae5) (w 0xda41894a878696 0x142c0df4aa586c6 0x6b440187568a17 0x1eb43c14803856e))) (q (q (w 0x1d5a553c4af0f5b 0x1692554c1ad14f2 0x62403f8279132e 0x1afc11b86670db6) (w 0xaec05a81ad0eae 0x1cf4278863b0b62 0x16960d687571552 0x199a350c2930d41)) (q (w 0x1d5c05a81890d7e 0x27243ab4667835a 0x1d1c2d286f1035a 0x8ec550813c9553) (w 0x2d432182b5016e 0x167c13881030b62 0x6b43ab84f10c76 0x1bc425086a1048a))))) (q (q (q (q (w 0x1d3a05ac6670b4a 0x2d436d8a0909d6 0x1d5c278863b0b3e 0x1cf42d286f1035a) (w 0x128a05ac7471552 0x6bc13a44a38562 0x18bc3b984a28b4b 0x1484546873109ea)) (q (w 0x6b43ab81fb03ee 0x7ee0db88ec83ef 0x2d43ad81f70e8d 0x7de269847c816b) (w 0x1f9a251c4af117a 0x4844be436586ca 0x167c333c7730852 0x1a8627b863b0c5e))) (q (q (w 0x1b6e0d68757016a 0x230a378c9ed0b01 0xfac2874731837a 0x1efc14984a108a2) (w 0x2d440184f70c72 0x132a0d6c1ad0eae 0xdf419144a1848a 0x1b6c274873c8997)) (q (w 0x2d40d6842f0eb6 0x6b606b852c816b 0x1b6e1b78363099d 0x201239ec10f1265) (w 0xbd41ea4747846e 0xff23a7caa30a6a 0x28122c1c5830be2 0xedc21289331546)))) (q (q (q (w 0x13d431885dd074e 0x73601f81cc8eaf 0x28141da83491455 0x18c53e85c08eb7) (w 0x15742cf8a4b121e 0x231c46a83d506d2 0x1cf406680bd021e 0x13d431d862f0ee6)) (q (w 0xc3c2934803874e 0xc3c42448bd803a 0xf540998369003a 0x1d5c00e81369187) (w 0xe9c1dc863b0aba 0x1d5e27a86310bba 0xd3c3b283e11185 0xf861d383b70772))) (q (q (w 0x1b6436588c3821e 0x18c42ee863b0aba 0x200c27a862f0ee6 0x1b5c27386de918f) (w 0x149c42482f50862 0x23561b486d90d96 0x19c4bec23b09a1 0x22f42a2834906a2)) (q (w 0x292c01b830f0a56 0xa9c31d855d0d96 0x231c05e80cd0c6e 0x18bc3b9810f07aa) (w 0x19e40183a709ea 0xaac3e887e50dbd 0x1b5403383b507d6 0x32434686310bba)))))) (q (q (q (q (q (w 0x200c1d384f5118e 0x14d43ad833680cf 0x19c20f8135006e 0x18ec2ae86d90d96) (w 0x2f406686310bba 0xe9c1ea8369118e 0x18bc3b9810f0eca 0x230a033c80309ea)) (q (w 0x18bc3b9863b0aba 0x1b2406786d90d96 0x13d431885dd0e8e 0x1484409406780ce) (w 0x19cc33f86890cda 0xb441748a60861f 0x200e11b88008eb7 0x2982145c28b0c51))) (q (q (w 0xfc606983f107f2 0x18a600c802103a1 0x22f60ce829904b5 0x63e122819d031d) (w 0xb4a463c535058d 0x17c42bf85b305d2 0xb4e1a783fd0bde 0xff614c82950b25)) (q (w 0xedc1dc834f0a4d 0xb3c177875a8aff 0xf5401b81cc8b27 0x14b430841cd823e) (w 0x160c1a98a868b67 0xf522f7c6db07ba 0x1340e745f1823e 0xbbc02a83148c23)))) (q (q (q (w 0x27b617785f08eb7 0x20ca1f8c0c107e1 0x8dc26848338236 0x7f605a81fc950f) (w 0xa82156c0b50559 0x2d415142a1816a 0x2605a80088547 0x4a007c0b5001d)) (q (w 0x2d431f4013816a 0x250e05a89428c7f 0x25ca405c0b51015 0x2d44854973816a) (w 0x2d605a8a469217 0x14d419b834908ad 0xa2a523c0230002 0x8140d1428b8496))) (q (q (w 0x243004a8d8396 0xe641c989069543 0x4c00785d89553 0x19c3384aab8012) (w 0x33c40340678e8e 0x26b2403c6f50d12 0x29924d6c191048a 0x1efc1608a2b108e)) (q (w 0x2a82532c4ef0c72 0x16fa550c013001e 0x26b2556c0090026 0x1a1429649ad874e) (w 0x19cc05e8709026a 0x18ec2ae859f135a 0x29b419b862f0ee6 0x8c20f84250692))))) (q (q (q (q (w 0xbe045802e935b 0x4d429a803707a9 0x22e1d380bd1546 0x2abe0d3849108e5) (w 0x28ac0458349066d 0x18bc3b9863b0aba 0x17741da8023123a 0x26241d384ef0c62)) (q (w 0x2ac601f8274923b 0x23b4419849707a9 0x10cc24bc3370242 0x122c2394ab38872) (w 0x2ade0ff82b4956b 0x161255cc25514d6 0x1baa55dc2950532 0x170255ec67f019e))) (q (q (w 0x107c48e4ab19562 0x8c532491d884a 0x18c42ee83b5076e 0x107c21283a709ea) (w 0x131c23c88ec94cb 0x164c1a483511562 0x1dcc31d859f092e 0x8c31b82a70c5e)) (q (w 0x18c42ee83b5076e 0x2ac61e783a709ea 0x1a0417a8a2f0a4d 0xf3c558832f09ce) (w 0x8c31787730d12 0x18c42ee83b5076e 0x43cc83a709ea 0xc3c060862f0ee6)))) (q (q (q (w 0x17741db824f14ca 0x1e661d384f50c62 0x8cc09185b3094d 0xdbc36d83d5098e) (w 0x1e64196836906c6 0x8c532830f0182 0x1dcc15383b7076a 0x18c431786370bba)) (q (w 0x412783a709ea 0x1b6e0d386588b67 0x2abc34a47998d36 0x164c3cc85211026) (w 0xed416683b7016e 0xe9c27a86310bba 0x247400089ab0866 0x2f4064862f0ee6))) (q (q (w 0x13d431885dd076e 0x1b6c3524799874e 0xedc05b80c90f32 0x16cc27a86310bba) (w 0x291a033c067074e 0xf544198275007e 0x1094000824f01b2 0x1dcc31d859f083e)) (q (w 0x8c31c87bf0c5e 0x13bc31885dd076a 0xf5206cc989074e 0xd24091884905de) (w 0x3640608a2b148e 0x1dcc20f84250002 0x8c31c87bf0c5e 0x13bc31885dd076a))))))) (q (q (q (q (q (q (w 0x276206cc989074e 0x17c429345b38556 0xe7c23045f191aa 0x134411d86550312) (w 0x1b3c2f8834906a2 0xd462908001083a 0x1e6c17684e70dad 0x1d1c27a862f0ee6)) (q (w 0x204c34680c106a2 0xe9c36f86d50a42 0xa9c31787730e8e 0xd4601184f50c6e) (w 0x2dc1a882790c8d 0x18c42ee83b7076a 0x19c1d380d909ea 0x44d6845680cf))) (q (q (w 0xedc1da86390f7e 0xe9c27a86310bba 0x19b406a867281b3 0x24d43e843518d1e) (w 0xd4420a863b0b62 0xedc40380d9157a 0x19c27a86310bba 0x27a41ea40d9874e)) (q (w 0x1afc32b43518206 0x1bac06c84618312 0x24322f8c0670852 0xd46042849106a2) (w 0xd4437282cf1565 0x43a386c90be2 0x18bc3b9863b0b3e 0xed401182cd016e)))) (q (q (q (w 0x13d431885dd076e 0x1e4c06c83a700ce 0x19e27a863b0b3e 0x24aa06cc2ad0a19) (w 0xd4606681350d0a 0xf82118c3a70461 0x9d401f852d019a 0x15742ee87731066)) (q (w 0x18ec318862f0b3e 0x17c6090823109ea 0x1a3e25289910c6d 0x84c23c86190979) (w 0x131c2f788ed0116 0x167c1a583530462 0x18bc3b9863b0aba 0xee40668637054e))) (q (q (w 0xe9c27a86310bba 0xf7421c8583069e 0x22e214830f00ce 0x19fc109c8210fa1) (w 0x22c1fc85d10be2 0x19c1ee83eb0872 0x16ca045c0010852 0x1b5434d830f81da)) (q (w 0x12440f044bd8e8e 0x164c38e8085034e 0xf540d780d30772 0x1dcc4768ab31066) (w 0x18c4317859f0bba 0x12f41fc84f50c76 0xe9c36a82790242 0x10a403383dd0e8e))))) (q (q (q (q (w 0x2ad225ec08b0002 0xfac10945b3834e 0x148422f45f180ce 0x12f62f884bc8c33) (w 0xf741f983510ead 0x167c1188369022a 0x18bc3b9863b0aba 0x10a4375435189ea)) (q (w 0xb441dc45f1897a 0x27b41ee849707e2 0x117a1f8c3f9074e 0x22c2f8852108c2) (w 0x12f403383eb083a 0x272437a408b9392 0xadc125829e88c3 0x134411989230c5a))) (q (q (w 0x33c2c183530696 0x1dcc15388c30192 0x16c42cf855d0bba 0x18ec318862f0c6e) (w 0x8c408a836909ea 0x19c1ee868906a2 0x19aa118c08b0e2a 0x8c40c483518d7e)) (q (w 0x125e04584290e96 0x117423c837d1479 0xfc41ea803f05f2 0x17442d0812111da) (w 0x1c541ee841d074e 0x1d2c18786a507f2 0x18ec2cf806707d6 0x18bc3b986310bba)))) (q (q (q (w 0x8c427a8637054e 0x1d1c36f8429092e 0x22c23084390116 0x115402684ca80cf) (w 0x1244193408b826e 0x19e03388d68463 0x19b407280f70be5 0x3de042823081cb)) (q (w 0x293a118c00f1559 0x1a9217cc0250532 0x12cc267430f87ea 0x1186117880487e3) (w 0x76a24bc10f0cf1 0x29ba25ec1c100da 0x33429a44cb85a2 0xb0442445a1817a))) (q (q (w 0xa8c10e81da8be3 0x71424581e0843b 0xb1e16389e28db7 0x1322033ca7900cd) (w 0x1b42e74757896e 0x201e1a583128f33 0xb442658535058d 0x28542d9874c858f)) (q (w 0x19c36c849d0936 0xee2424c2cd0e8e 0x8c29348c391f2 0x1cf407b86828a4f) (w 0xcc41ea82e70a4e 0xb3412687730e16 0x137c46188490e42 0x18c42ee849d093e)))))) (q (q (q (q (q (w 0x20341d387470db2 0x19c37784ef0c5e 0xfc47643318242 0x167c198812307aa) (w 0x18bc1d387730c76 0xaac34f403f89de 0x1cf405b80c904d6 0xfc0d382790d06)) (q (w 0x19c3a386d90dde 0x127c1d389ce807f 0xfe01f8067093a 0x19e35180c90d0d) (w 0xcc635280c90d11 0x87226fc34f0b05 0x132c1dc421d84c6 0x149e28f850c84c7))) (q (q (w 0x14dc305864f0945 0x138c376470b8bd2 0xe5c1ce862a9093 0xee443a87809187) (w 0x1ee44d54875874e 0x1a1c03388828f73 0x109c4e287649107 0xaac033894891ab)) (q (w 0x52246bc6870526 0x5f428d823306e2 0x15ac32782b90302 0x1d942f685370b62) (w 0x14dc1f041498876 0x165c2ce85dd0ab6 0xdb417489a88573 0xf86155826486e3)))) (q (q (q (w 0xa4c151820d0291 0x1a8c1fc86c304da 0x52601f81a707c2 0x1d4421d89930ec9) (w 0x3c4389806d0db6 0xfc30381a70292 0x2dc21d88be8293 0x171a0a4c1490c8e)) (q (w 0x70431f81db043a 0x1f4428482a30952 0xca210ec521034e 0x1c941c982ff0922) (w 0x101420887950c56 0x1b6c3a8821d07d6 0x2dc078871300da 0x40a4875d0c8e))) (q (q (w 0xfc30381a70d86 0x87646b82648293 0x52601f81a70292 0x272a1f0c2ab114d) (w 0xe9c1f086a307ea 0xfc10e45c7834e 0x69c0a487490b8e 0x20220a4c121007e)) (q (w 0x7840f2821b0546 0x69c0428491043b 0x3b4150826c8b8f 0x1b6e2d886268543) (w 0x11c23dec7bd153d 0x229e13688098a0a 0x8760d387ff0439 0x69c10e8079107d))))) (q (q (q (q (w 0x1ffe0a483b1091e 0x1ffc24980850439 0x1e43cc47ff8292 0x11c401582e48f33) (w 0xb96134802b88e6 0x23e6247883f834e 0x4d248ec1490762 0xbcc44d46858d0a)) (q (w 0x11f244dc4250706 0x1e9a495c4b30376 0xfd442649898a46 0xa4c072867f084e) (w 0x69c34482650c8e 0x2dc149894881cb 0x69c08a864704ca 0x26461fa89cc909b))) (q (q (w 0x1c44c4884d01c9 0x2474249821d09c2 0xaea0a4c7ff0292 0x148c4ff47ff8db6) (w 0x13843ce86f4923b 0x52601f81490de6 0x16d24c9c5a10e2d 0x1e1a4d4c8750b26)) (q (w 0xadc149826b016e 0x4543b285ed0b62 0x26b63ce875c8ecb 0x19c15589cb8fa2) (w 0x26a24e6c3eb007e 0x1a1c08a82b911de 0x1a1c4e6878707ba 0x272a4d4c03f0e92)))) (q (q (q (w 0x272e03382ab082a 0xac13549cd807e 0x1e5415587510916 0x4541d383b11106) (w 0x273418681a70d0e 0xae01f87491352 0x10dc2c1834f10e9 0x55c15587d10eba)) (q (w 0xf741f5803f0e92 0x161c11782ba886f 0x156c14b829d0b5e 0x4c44a48369066e) (w 0x10dc35188b507f2 0x272c343811507ba 0x1d4221bc03f0e92 0x1e0c4d584ad150a))) (q (q (w 0x135c3b987970a2e 0x9d413885db035e 0x4541d382b9076e 0xaac20a87d10eba) (w 0x272c3b284371106 0x69c3438115074e 0xac39284910e92 0x10a43b2402b807e)) (q (w 0xfc343802b034e 0x5243db800104f6 0x2312015c1c9007e 0x286a0a4c9ed05de) (w 0x5242d0833705d2 0x253409a4149874e 0x10de2e4831685d3 0x1bcc2e4c4e10de9)))))))) (q (q (q (q (q (q (q (w 0xae015879d007e 0x1d9622084470c55 0x9c23cac27b11f1 0x17a42cf860b0a3a) (w 0x3a28eca2f0bda 0x104455047b785fe 0x8bc3ab48c5880a 0x4ce02981328eaf)) (q (w 0x71a3bac7750625 0x7940f081c78436 0x33c21487868437 0x25264f985ec91f3) (w 0x1f9a4a6c429138d 0x22ac3af49a9896a 0x134c1b948ab8716 0xdce41782ed0ebe))) (q (q (w 0x18aa4d5c39108ad 0x1ddc3c949cb8882 0x273608781310aa6 0x9fc4ff49cf819e) (w 0x1e6e4a4879a93b3 0x408a82b9137d 0xbcc53042b9819e 0x25343a4494985ea)) (q (w 0x1e743ae852113c7 0x18b24f4c03f0056 0x27ce21489c19382 0x27ca4ffc23b0575) (w 0xe1c19b49f38242 0xf5401282d29437 0x279c12c83b9076e 0x16742c685dd0a6e)))) (q (q (q (w 0x9141d382710b2e 0x8fc11e81fc85a7 0xe443e189fe847f 0xee426f83b68f87) (w 0x95c17c886489bf 0x104431542f9819e 0x23343924a47880a 0x8ec4cc48cd8e92)) (q (w 0x1e6e176879a9333 0x35435184151431 0x1d2434389e90056 0xb4a4f4c41d007e) (w 0xac4f482d38866 0x271c090803f0e22 0x253401549e98056 0x1e1a4f4c9e9149f))) (q (q (w 0x12a42844a658876 0xac4e789e894df 0x2ab63ce874a93d3 0x2abe4f4851f0a46) (w 0x161425b822f12e1 0x47c14c82950a66 0x17dc44c4ab18072 0x293e5278aae9567)) (q (w 0x17741b6800104c5 0xe2c22a85f90bee 0x160a131c3a712da 0x12bc1b9496d870e) (w 0x28bc4dd85ec86e7 0x14f423949bb874e 0x33c08789ba8a7b 0x143414986cc9377))))) (q (q (q (q (w 0x2abe4ec86888d9b 0x2aba3cdc2450f35 0x1e7452789e909c2 0x23ca527c02b0572) (w 0x1fc621381210fe2 0x64a0c7c19f031d 0xa2c0c74aaf8242 0x231c2f085db0b3e)) (q (w 0x14fc12b8259033e 0x128a0c7c2450bc2 0x1074557428b8ca2 0xe9c3de83b68947) (w 0x4840db85ea8f7b 0x231e09088de8bd7 0x270246fc2c10995 0x64a4e0c1210876))) (q (q (w 0x2702557c123036a 0x12dc3f349c1848a 0x2af64e08672956b 0x21e0b38089010d) (w 0x4c004800f0b9d 0x59e27086888113 0x17823e7c7cf10d5 0x29ee1d383b714f6)) (q (w 0x1f4229cc2ed0a71 0x25343794abf882a 0x732561c7491583 0x6460c8857d0ee6) (w 0xaec14c836b0b4d 0x2aea1b5c4270072 0x12dc4d44ac58a66 0x21ec41684729353)))) (q (q (q (w 0x95c3fd858f059a 0x9141f5850d0526 0x123452e8a7b036e 0x1c9a2c7c237074e) (w 0x163e2c787fb89c2 0x148c28f894d0e95 0x14222c7c58f105b 0x128a53dc4a90836)) (q (w 0x6143a9845f036e 0x1a942718245082a 0x2534270874b0d12 0x163c06a80cf074e) (w 0x138436f44a3905a 0x1a02251c4a30b1f 0x2704251482d89c6 0x2b1e41a899c8947))) (q (q (w 0x1722564c34d0c25 0x14409a4acb8946 0x194426d8856959b 0x6dc35cc51b0d72) (w 0x10ec36484e30dda 0x128c56584e30d5e 0x184c29f88bc8947 0x12c41f983ed0bda)) (q (w 0x41d388ab0ebe 0x1d7c1d9877490af 0xe2c1d388ab05da 0x95c08d8ac48eeb) (w 0xb44122853b0246 0x179429f85dd0772 0x1c541d383d10bda 0x1d4a091c2ed0eb2)))))) (q (q (q (q (q (w 0x1a22168c4e31376 0x48c20e82d11432 0x1b1c20a80d9041a 0x138c3a9894d0e96) (w 0x48c31186a48247 0x15f43084123846e 0xf4408185ed027a 0x9140db841d0326)) (q (w 0x1a940c2841508be 0x2dc06780d50d12 0x1d2c11b82ed0246 0x138c4a683a70ea6) (w 0x64e14782ae8247 0x48e2c784e10245 0xdca147c23712e1 0x48a168c7430876))) (q (q (w 0x9144f341239382 0x14ee3fb8a9e87a3 0xa9c52b885709a1 0x8dc1d3875f0bd2) (w 0x138c3a988910716 0x147c291874b0796 0x1d6c53185608bcb 0x15861d983f307da)) (q (w 0x132c2c9805510b1 0xed42278425083e 0x177441887bf0ac2 0xe9c30e861f0c4a) (w 0x1dd202ac0c30716 0x179427187530852 0x109628f85230e96 0xe2c21382370fb9)))) (q (q (q (w 0x132c24d836a8997 0x43de83f307da 0xb421b5c3a7046e 0x148c1d3836b09c6) (w 0x6740c842d1884a 0x184c19b85cd0b86 0xfcc1f68561096a 0x15429d814b09a2)) (q (w 0xe2c0008237074e 0x24b4322880080ab 0x15611b842700aa 0xe041b684b51195) (w 0xdcc27187428323 0xc4a02ac055074e 0x10ec02a436b870e 0x48c291842505a2))) (q (q (w 0xb461178aba80ab 0x211408c811f04c5 0x147c36f84270db2 0x48c29186d50716) (w 0x2ac4422411980aa 0xe2c08c80d70186 0x1b6436586df0daa 0x48c291851f00aa)) (q (w 0x1bb434985ea80ab 0x1b241d384e3061a 0x154a02ac4a300aa 0x105406c41199302) (w 0x48e02a8ac0823f 0xd72131c4b1152d 0xb6420d839b011a 0x272c22f436d8952))))) (q (q (q (q (w 0x148420a86cc884b 0x188c35144cb8e92 0x8dc37981230996 0x132e02a875d0dba) (w 0x272a128c25107f9 0x105422f89db119a 0x48c3a48521030a 0x33c06a86870d46)) (q (w 0x154379875d0996 0xff6075886e8247 0x48a28fc7cf109d 0x48e02a86f31382) (w 0xfcc1f68ab514a9 0xa640c884270f7a 0xf9c0aa453b852a 0x15861538a8687cf))) (q (q (w 0x137c16384ff06b1 0x1b8c08d818f0772 0x64423b8245155e 0x8dc1d3853b0536) (w 0x1b7409184cb0876 0x1543aa87110de6 0x46c1b987508237 0x132c09183a70876)) (q (w 0x147c15a411b80aa 0x132c08d8237031f 0x10ec02a86f30dba 0x9143fe411b8996) (w 0x1a8c55f89e28323 0x1d74379811b01aa 0x1bcc4e0829300aa 0x139c3ae42c780aa)))) (q (q (q (w 0x1d42265c05506b3 0x1bcc09184cb0f36 0x6742c2412380aa 0x21ac29984b704aa) (w 0x1634068892f0a36 0x169c2d487730f2e 0x30c11b843b056a 0x1d5438886dd01ae)) (q (w 0x46c09182c7074e 0x1c8a068c0550de6 0xb14154411b8312 0xaa61d68a408247) (w 0x171a162c2c30b81 0xb0c53a42c784f2 0x14ee248853c8997 0x98a161c2c31291))) (q (q (w 0x6ec50842638936 0xdc61c083708a7b 0x17ba1b0c36306c1 0x18a412845939002) (w 0xaac07d826684a3 0xf0423384fc8b83 0x170e291840d0a12 0x15fa2e3c27b1311)) (q (w 0x21ec51881cf00ae 0x156417a85dd0eee 0x1e042da85550aa6 0x73e0db83a7046e) (w 0x155615580ed04cd 0x1d2c2aa89910d49 0x1a2413e88bb0a46 0x73e1d38727039e))))))) (q (q (q (q (q (q (w 0xc342aac3cb118d 0x1d4c36f81b7039e 0x4c20e7c0010762 0x13840e7457f92ae) (w 0x29da0e7c05509c6 0x132a2dac1b705da 0x9f427e44cb869e 0x17a625786b88bcb)) (q (w 0x29820e7c79d039d 0x73446f405b80b6 0x167c2be87731066 0x7361d386270c36) (w 0x1dcc41989ed11bd 0xc440e885770eee 0x12940cd81cd150e 0xe9c166846f08e6))) (q (q (w 0xe5c11841cd846e 0x15de3908a4e8623 0xae63ac82b90de9 0x15da015c6ef0055) (w 0x138415c45778926 0xae60e7827f02ce 0x9144c489f30e95 0xae427086f50e4e)) (q (w 0x17ae4e082b9839e 0x1eac27186af0fe1 0xae453285eb0ce6 0xae60e781c9074e) (w 0x3922f5c27b1099 0x138410e808500e2 0x396226827b0aee 0x19e410e86070f31)))) (q (q (q (w 0x39613d857701ca 0x1c7435b82c70cfd 0x17ac07284fd0a46 0x73c2bb82b904f6) (w 0x293c3be86ee81cb 0x15de52781ce8573 0x15dc2f5c4e10eb1 0x109c324892c8aef)) (q (w 0x127437787451416 0x15dc1d38a4f093e 0x22a455e449d839e 0x15dc532849d0a46) (w 0x20fa24ec1cf091e 0xc34247849d04f6 0x3961d881cf01ca 0x20d40e7c43b1339))) (q (q (w 0x2a740f1449d8f26 0x17be0728ac28aef 0x113409082d3138d 0x1c443aa86f30bde) (w 0x3944d642d381ca 0x11fe4a9847e8bdf 0x8dc1d3895d07a5 0x48407286dd0852)) (q (w 0xacc0ad88be8c23 0xf4c2f685b10ad6 0x48436e8237074e 0x1d2429088130d46) (w 0x39416985ef0c22 0x21d4265888282b7 0x1ddc4768a7d036a 0x1a1c3c088b50aa6))))) (q (q (q (q (w 0x132e3518755074e 0x6dc0d885310d89 0xf5414b829d036a 0x167c3b982b311da) (w 0x6c62f085db0b62 0xacc04c854b0b59 0xdf4334801f003a 0x116c08d85f10526)) (q (w 0xee41f583f90fa2 0x132c20e8725076e 0x56c21c81b10866 0x1d2429088130d46) (w 0x48416985ef0c22 0x3943aa86dd046e 0xb1c343401f874e 0x1c94361811502b7))) (q (q (w 0x56a0d8c0e505a6 0xb4c39286c30f0e 0x56e214801f01ca 0x1f42219c8370aa5) (w 0xe9c44183eb11ae 0xb4c00f88130362 0x56c2f787490a42 0x1b0c163415b81ca)) (q (w 0x394392801f02b6 0x16d43a8401f85a6 0x3941d386dd09ce 0x1d544f4801f0bde) (w 0x276c212401f81ca 0x291c223898681cb 0x148439288cd01ca 0x4ec13540e58e92)))) (q (q (q (w 0x21ec0e5819b04ca 0x1d440db88ed0b36 0x624334823509ce 0x6c628f82b682b7) (w 0x220211ac11511a9 0xb4e08a87b909b6 0x180c431857d1519 0x211c1c483f30ae2)) (q (w 0xb4c17a82c30a66 0x132e3ce8688884b 0x1dcc1f685f71365 0x147e1d383d30bc6) (w 0x17b42d0855d121d 0x4541d383d30a3e 0x29740db84248a3f 0x1d6411b851f083e))) (q (q (w 0x2f408a88d50dbe 0x412783a7019a 0xc342518aad0996 0x180c2ca40bd803e) (w 0x4d4174855d0766 0x1b7c39380630716 0x20b2174c11511aa 0x19e433886890a72)) (q (w 0x164c1da42e985d2 0x171442985dd0c4a 0x7340a483870b72 0xdc42188743090e) (w 0x45437182371182 0x1b543a580c900c6 0xba433f871d0e8a 0x7c1d380bd0002)))))) (q (q (q (q (q (w 0x66c1498828817b 0x233c45d88a704ce 0x1b7c3a98237036e 0x138c13e830d016e) (w 0x2f400f80550f3a 0x7361558a008293 0x8dc0e688a30d49 0x2dc36f87270716)) (q (w 0x52402a8aad0f3a 0x2f64d6801f017a 0x52633780c90d15 0x1e3a0e6c4e10179) (w 0x27cc214812112ba 0xdc6039813c85d3 0x73436e823705d1 0x7342708748839b))) (q (q (w 0x6dc0b240bd817a 0x27e43ce833082cb 0x73602a80bd003e 0x1b7c3a981b70aa9) (w 0x22ec271879d0762 0x2f429181cd04fa 0x1a7202ac4e100aa 0x12dc47041cd81aa)) (q (w 0x6dc21c82c485d3 0x23b41e983d5036a 0xacc2d387770ee6 0x1fcc37941b58526) (w 0x1a1c03380cf082a 0xace02a80bd003e 0x113407281b502b5 0x139c3a840e58242)))) (q (q (q (w 0x34c06080e502ca 0xe9c40986a30242 0x34415980bd003e 0x26b402a86dd046e) (w 0x14844d640c180aa 0x15602a80bd0182 0x169a05ec1f70f05 0x25d2060c2bb1302)) (q (w 0x293a068c4bb04ee 0x270402a84e10eb2 0x191a015c0550056 0xac00f80b704f6) (w 0x8bc2c3401f80aa 0xa8c133402b8466 0x1d544f4805481a7 0xc14165401f803e))) (q (q (w 0x7e01f801e80ab 0x29aa072c3eb0fbd 0x1e020adc1e9052a 0xba42c241658aba) (w 0x4c20dac2950532 0xb440da42778ed2 0xace07387f4836b 0x1154174c7630261)) (q (w 0xe9e214810f0663 0xa41e444258716 0x10e63b187de8863 0x140a243c06310a9) (w 0xb4415d44a380c6 0x122441542d1856e 0x10e621c81308997 0x140e20484170c55))))) (q (q (q (q (w 0x224a21bc4370ab1 0x105434b451f8352 0x29c415d4539881a 0x16122aac297053a) (w 0xb422b8c297053a 0x91c12b45938a66 0x12b454288f68b6b 0x4543cb8a4309e6)) (q (w 0x12b608a87770b4a 0xcaa2d2c1151369 0x2adc12d45b9873e 0x122c0ef45c58532) (w 0x138c37945db8336 0x1a1a2f0c73d139a 0x8cc0c845e39392 0x178c33945ef8532))) (q (q (w 0x178627185e10bc7 0xb222f8c23b0c2d 0xb841a2800f0026 0xbbc3b542e185c6) (w 0x153430142ef80a6 0x44c566454d8132 0xbbe08982ee8c23 0x19442ce85371469)) (q (w 0x187608a87910b3e 0x13bc317848b0959 0x188e20689a48c3f 0x1bcc30f87470d91) (w 0x29e4379461d8c3a 0x189654c81d08c3f 0x15642ad887b0b5e 0x28da314c237026a)))) (q (q (q (w 0x20d440c46478ca2 0x1a4e2138791138a 0x2fa30ec4e30c39 0xa1c119822f00a6) (w 0xa4c15782bd026a 0x143410585b10aba 0xcd420685210c76 0x1a7c348869b09e6)) (q (w 0x1d72105c6a30d4a 0xa4c40d42878b4a 0xa1e1438abf0d23 0x82c14385a50e91) (w 0x2ec06580c70c3a 0x1cd2105c1150bc2 0x187400f820b09ce 0x1a6c31186948417))) (q (q (w 0x188e4d28726850f 0x185a34fc4191349 0x150c11d822d1576 0x13cc31d85b10a66) (w 0x1b1640a80128d73 0xa1c34f85a50e49 0x178405b80c70416 0x10740c3845e850f)) (q (w 0xdc02783d70cbe 0x13c3a386b8809f 0x1cbc37d810f1496 0x18bc3b9863b0aba) (w 0x148429c873309e6 0xa1c39a86970e56 0x31c30e801f0416 0x13e2f080bb0196)))))))))) (q (q (q (q (w 0x18a2105c3830589 0x1ec444c428780c6 0x13c1c582451226 0x115401b820a87af) (w 0x11dc214876d026a 0x18bc3b9863b0aba 0x43c27986390f7e 0x13c1eb80bb0196)) (q (w 0xdc3b6420b8bc2 0x8dc29b81350a86 0x2604060859d0aa6 0x91421489130f86) (w 0xf5c1058711022a 0x13c2f080bb0196 0x16c42be8624809f 0x216c1e784548183))) (q (q (w 0xa1c06085cd0c06 0x306031838b046e 0x4d2027c4e3009d 0x10a4031838b12c2) (w 0x1a44286420b821e 0x13bc4c18594850f 0x14de206821287af 0x187437a801f0dce)) (q (w 0x1b922d2c04f0de6 0x178405b8995134a 0x10a4379801f0dce 0x173602785a50dd6) (w 0x17341f585ff0fbd 0x13c2d286eb0de6 0x173649a850c8b4b 0x13c2d2861d0b91)))) (w 0xb4b 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,712789),(21,224857241894961),(23,59243416400319521383055493),(28,69825498415157),(30,1612345298024325127),(31,8120885333),(36,122060220457095),(39,8523206493555462152217),(42,8523301094991194112132),(45,17614096554156082378927494518110494726),(47,38387195193896963441631249),(48,1044942877770449028),(51,9150287705672744869909),(61,117111478493331),(67,47189744013587044282383003896950980625),(68,981897982156275784),(69,7140101487663216031230540560670740),(71,544759511306622050728527675525),(75,8120377364),(90,1013429776952729733),(94,14094924830807067254822),(95,262463237744553761983627837444),(96,29319661187915495556456469),(98,14942159953224739758086),(104,572013783833526319),(105,828761848916754580),(108,1153042462564171933),(110,13208332681420103868489),(114,193528878342231),(123,905332389907341465),(130,153937332346899),(140,154487692648473),(141,8302034753246343667857),(143,1153045211343241373),(145,32039670540121858879045636),(153,10330505457795518857223),(164,734172511369601045),(165,202317522141225),(172,382838957232504857),(173,762591013652772409687696097286),(178,238050106089492),(179,136899399237656),(180,102265387180181),(185,936859236700463237),(186,7416419867933875028103),(199,4685896366076104933396),(200,32988905996308),(201,860291444757594268),(202,15839494205),(208,1315075283132653572),(209,1315079681447600132),(214,119989023840511190087385094),(216,572008833749524500),(218,14905541226990418763829),(223,10847144907794660253702),(227,126455716831366),(230,8486204891529061244949),(231,210015244574807),(245,15101239492),(248,69825498636336),(251,1612356293946564646),(253,170431215231017),(254,102266259734690),(260,140203572076764),(261,436896997510029337),(264,1288056434617171990),(265,140202833838201),(266,170427658133519),(268,15680227885003563122702),(269,70126183868677649702387846),(270,1044936280767799432),(272,139654017433777),(278,21475221521),(280,981897982156013608),(282,572010484829167641),(287,837766848812695697),(288,97318457409577),(292,51177427936563469212387987540404125700),(296,49183586034495471994059271813457944594),(297,1387141674136010772),(305,33551491928950896100589612),(315,3468379737509561810964),(323,1153042456724807705),(325,15939599238177552580646),(326,15385134029617613914138),(327,69826371133481),(335,32038784983802034472189980),(336,55617266207344130883035289),(337,103915996954786),(339,3481969),(340,188022595969049),(342,103915527094429),(345,14295474323),(348,810740847498403865),(351,8228180212511533465736),(353,262474421489161483201370275844),(354,30830486416546749686530052),(355,905323042246508697),(356,887298196832829572),(357,896305396087570564),(360,222122824515637),(361,3800421137436423536665),(362,25390246427791075900964868),(363,123709353992393),(368,119861063303365),(370,8560244123285746786468),(372,194065480204308),(375,423386198627786759),(379,12027664488512367419431),(380,51177002013391246151768800441105793030),(381,12027736550504854511622),(388,1035941177416278150),(389,1035945575865442438),(391,9371648620262064889941),(392,68010121075103512023670824),(408,3579091732646768853012),(410,140203572076757),(411,15053020595190753755202),(413,923326993851793540),(415,932334193106534532),(417,986377388634980484),(418,119860593524899),(424,139647641436281),(428,136354945024120),(429,1148541614803345562),(432,14094852773211485642831),(434,2251609936497483573855380341899308),(437,1477223013874712644),(438,112713432014993),(440,5903647236803349586053),(441,4685936917166730920009),(444,1153061706366836926),(464,4543769842966944693432111093366920),(467,436896997979660308),(483,120960573808661),(488,169330495365149),(491,66526963793993),(496,828761848245624985),(499,122608030015634),(504,1657381293090275375),(510,66497856775238581711151237),(530,436896997509898260),(536,990909029164556421),(537,154484739457046),(539,1265555480655740936),(540,3579082729295804809236),(548,77078171589914098054824056),(560,991279),(562,815235655193903188),(565,1121524414615560345),(570,13154680941),(575,1400676115538296870),(576,14647043593583743655945),(577,572017632325910608),(579,1589810803387867156),(587,900803494196871191),(590,69825901289525),(592,20804984885),(593,544975689837912084),(595,200118431744044),(598,124830151204862004552196121),(606,55617081744409742328144007),(607,139654017433774),(608,1144045712428351662),(613,127007888842916),(623,56494339993988603185526910993064755220),(636,1585320400853270605),(641,1117014217918627960),(645,262474118076930293647676858374),(650,1720444884026613847),(654,4058747614811979849750),(655,127557644394629),(659,140204444451004),(660,1751936540138848260),(661,1769950938648330244),(662,1787965337157812228),(663,1261030437330010129),(664,1769972931565568044),(665,1823994134176776196),(666,1842008532686258180),(667,140202833780857),(668,123709889871900),(669,905332389907472553),(670,1612459097813557295),(671,3547445),(672,19931766822),(673,178283314408939000453610389508),(676,3318031),(677,3481873),(678,13023761630398553096200),(680,1585336894333083677),(682,1819630178432163869),(683,3449113),(685,3514649),(686,3547417),(687,3318043),(688,233653469315113),(689,3547421),(690,3383583),(692,3514655),(693,3547423),(695,3252517),(696,1819512527667970077),(698,3252519),(699,93700311138143062073606197),(700,3449129),(701,1771072099553237975048),(702,3547433),(703,20892398829588),(704,1783483730447679532),(705,262472305979671133941301526556),(706,1819512527466643500),(707,1842030525603495980),(708,14942340130748496445506),(710,3416373),(711,136900472979496),(713,96717976576180674074034180),(714,193520556802121),(716,3449143),(719,3547447),(720,15089819494548301324294),(721,62871706577752443885592712),(722,1040430480170344473),(728,3547457),(729,127006747828393),(730,1387141674538803220),(731,3318087),(732,8560302670631463428232),(734,3318109),(735,756685010740740136),(736,117110337872029),(737,136904298897592),(738,1441321209106374676),(739,1121520015763742889),(741,1013430876397371487),(742,21476933852),(743,900800198816596040),(744,14610298737421724516418),(745,954843394345042004),(746,1143994578694602878),(747,963850593599782998),(748,1035908187637710950),(749,8523188488508103786533),(750,3416405),(751,3514709),(753,1116991673835642904),(754,1153058409375244441),(755,3449175),(756,69825901346854),(757,16711139435),(759,3557138452),(760,8120664081),(761,684627416702812184),(762,1008886589873487968),(768,810728206269186100),(770,657604719426961424),(771,99517144965267),(772,3449191),(773,3481959),(774,64987400661665223802036359),(776,1261055727171215367),(777,4021795574921199894572),(779,8120664112),(780,1148541614937571488),(783,1116991672157921332),(784,495449291499372592),(785,9371936898470395232328),(789,1117012568181407864),(790,20804460594),(793,3449209),(794,15101239444),(798,1725066680080195606),(799,1148541615004549255),(800,66524010487833),(801,66524480446484),(802,3137905),(803,237517463871575),(809,991292),(812,99516809453716),(813,66524010643485),(819,227069955678295),(826,12618969113984703447062),(827,7859069664260307075112),(834,103374595819432220456828935),(839,207273847537744),(840,103909687730201),(841,572010484828905494),(848,8120967255),(853,981901280825409620),(855,1035926878865449012),(863,991249),(864,170982581944430),(866,8191345273908451582099),(877,3023169),(888,32038674249289998237212676),(892,21475270685),(894,6493974569610130817105),(896,1477234008990973960),(898,3579082725450735714312),(900,1787965337627713540),(901,1544804498089426982),(902,123709756727450),(903,210015244525659),(905,1116972980930379896),(907,15053020599039849799746),(913,8302034753246343725201),(920,1612476689999912967),(926,66526292156436),(931,991273),(935,8296352310013454361379438493581316),(939,202318663221295),(943,12618036868861838114889),(944,9150648027178038960181),(945,2892057),(946,9408956494009484279928),(947,210015244501075),(950,1540284404713701401),(951,11363577188362718978073),(952,1387155418501259289),(953,3383639),(955,3383607),(956,2547993),(957,29138736037908),(958,5704687641),(959,1261023840260128773),(960,153937466564628),(961,210015244730471),(962,14295900365),(964,20804755478),(965,8120606749),(966,188574767759382),(968,20804182038),(970,1121512868871053481),(971,3383679),(974,8523538517),(975,1013428127551529110),(976,117111478722693),(977,3137657),(978,120960574726297),(979,1153058407294894249),(980,1153058407294771353),(982,14094924830807067254854),(983,2531388),(985,69825498669141),(986,572013784035156041),(987,981896882443313287),(989,1400652473018236948),(991,3514721),(992,436900847075950640),(993,6510329873),(994,1724931989905834064),(995,115465033918161135642271766),(996,17181671485),(997,999917328266346631),(998,1153058407294869673),(1000,140202833838268),(1001,193520556793941),(1002,3355836454),(1003,6825997952935096811548),(1004,169328347742228),(1005,16711139414),(1007,193520556802135),(1008,2547760),(1009,9371635122109512581172),(1010,69827109249049),(1011,262470492037476332793191841836),(1012,136902620135496),(1013,959370087072440467),(1014,3088693),(1015,66524010545172),(1018,14295474324),(1020,69825498578992),(1021,136902620463176),(1023,3022896),(1025,24696938537),(1026,991280),(1027,12101482989454908506180),(1028,141302814974116),(1029,1013428127148482695),(1030,3383655),(1031,3023129),(1032,140202833780924),(1033,140752589332637),(1035,15053034108739421585474),(1036,14094852773211955453974),(1038,14295834772),(1039,21475328041),(1040,1548409),(1041,9187433413538822389784),(1042,3375164),(1043,26391030841352),(1045,127557644656804),(1047,4686022490507923087433),(1048,3449161),(1050,3137847),(1052,169328347684884),(1053,169328817643556),(1054,193522570109008),(1056,20804182054),(1057,572024229395677264),(1059,193520556744781),(1060,136901278089268),(1061,53332488560700),(1063,32988906012692),(1064,2621481),(1065,3514697),(1070,1387155418031357977),(1071,1612459098283761702),(1072,12101392913613734617113),(1074,11363577184513824161817),(1075,180871340670984),(1076,3578997151558109700116),(1077,210015244501043),(1078,207266465431590),(1080,756683907134595081),(1081,20804059161),(1083,12544222866021097775172),(1084,12544222866021097381908),(1085,3481897),(1086,1771072098453726330888),(1087,1585320401457291293),(1088,3210102802481169088534),(1090,170427658059801),(1091,153933305675783),(1092,270242367599198216),(1093,26389956968468),(1094,1261048029516038149),(1095,1261048031395127301),(1096,139652338819167),(1097,127557644353669),(1098,1540278906014556182),(1099,572010484828864537),(1100,193520556761168),(1101,463924093772226582),(1102,14765695177),(1103,9371909852130196578344),(1104,53332488618032),(1106,3579091736498281168918),(1108,1153058409375146137),(1110,21475328017),(1111,101167217672325),(1112,3221536790),(1113,8302025743298712887456),(1115,210015244730455),(1116,10920801280799883444249),(1121,9150598490336890331256),(1122,1013431426019131444),(1124,4058770141607283261478),(1125,226506777952304),(1128,9445746396066401747101),(1129,4464575988282216226838),(1132,1035944471051493460),(1133,117111143178393),(1134,9150490359409638965264),(1135,262470492295739760873408970758),(1136,69826371108912),(1137,3375225),(1138,1657394489109307440),(1139,140751784026269),(1140,8560221605838372503688),(1141,140753126523077),(1143,20803952659),(1144,1531277205727518788),(1145,210015244632161),(1146,1585336894333083733),(1147,207263780880409),(1148,436896998315434009),(1149,7674777890300112208007),(1150,120960574726301),(1151,14295670941),(1152,14295867593),(1153,959367887847760019),(1154,1720545490481061935),(1155,1144034165945630846),(1156,202326045212752),(1157,1062970470016762013),(1158,7416352313939464470676),(1159,153934379556871),(1160,24696938576),(1161,20804157465),(1162,188572552609814),(1163,572010485298888726),(1164,1121520017173348560),(1165,1720444884831576111),(1166,136904298660009),(1167,1720444882952527919),(1168,207264854622249),(1169,170427591024662),(1170,1261030437329993745),(1171,66522131382280),(1172,708183308432400696630166290438),(1173,196819494387759),(1175,210015244501051),(1176,1288081173763186710),(1177,66522131382292),(1179,12101424440460527869977),(1180,122060220710935),(1181,118207567093831),(1182,118210788319255),(1183,210015244632123),(1184,9150292209824074612856),(1185,65894390187793823386845316),(1186,981902380337037398),(1187,3547196),(1189,194072326029406),(1191,59485042142226403696183686003423232004),(1192,122060219670551),(1193,2941239),(1194,122408425186410819356295234),(1196,119688342092277903713206338),(1197,981897982155882520),(1199,103366442524835),(1200,154487894032464),(1201,3579091732646768836616),(1202,32988905996310),(1203,56628070391830),(1204,117111143178387),(1205,56628070391816),(1206,2150173130585465942759040969359388),(1207,68009789020199388517245081),(1208,69826371133488),(1209,1013429776953188487),(1210,170431214927919),(1211,421967749342159459622477478531062644752388),(1212,1477290084553793604),(1213,66526963810396),(1214,202317387923473),(1215,193520556703823),(1216,227055460081689),(1218,88859811269304740122779671),(1221,7416419879479216906373),(1222,1585320401457192977),(1223,123709353918612),(1225,2150175605558665681361281499701254),(1226,66526963810377),(1227,6789217058628868120709),(1228,202317388062737),(1229,1612345298024783945),(1230,210015244574814),(1231,210015244574817),(1232,572017632325853209),(1233,21475328045),(1234,120960574890132),(1235,14765695045),(1236,314470321581096005162735452204),(1237,193520556802065),(1239,3088695),(1240,8120606758),(1242,8120606742),(1243,169328817643540),(1244,15101239429),(1246,1261037034668236822),(1247,170430141210649),(1249,12544222866020157857817),(1252,8120885301),(1255,47834460495897),(1256,8302034753246612496544),(1257,227057674805345),(1258,10134429749),(1259,202317522083857),(1260,140754199847065),(1261,1153045214430617760),(1262,8302025743298712903840),(1263,8120582182),(1264,123709353795737),(1266,3137596),(1267,1387155418031472669),(1269,572013784035155993),(1271,8120606745),(1272,2433072),(1274,15101239497),(1275,136904298692765),(1277,74960817064825511073480744),(1278,9445746397715132317841),(1279,2621457),(1281,29058572313),(1282,123314344747336099095494722),(1283,4026941462),(1284,170431214952489),(1286,12618036865012607426579),(1287,170428396429350),(1289,3547177),(1290,13208364209366475923529),(1291,51680402161689),(1293,123314344715804304164331586),(1294,24092491814),(1295,12617996332616565071891),(1296,14295474329),(1297,9371914347487110922366),(1298,8560329692229227577479),(1299,1153042461691715739),(1300,66524010487828),(1301,66526963794000),(1302,990909029500231833),(1303,12618036865013211799574),(1304,170430141087763),(1305,7932928713543084351635),(1308,129757473112221),(1309,202315508604967),(1310,111225234093610052337893442),(1311,122060220211335),(1313,1720444884764966934),(1314,2576128491667288936085707345477676),(1316,17181671597),(1317,153937466564616),(1318,193520556818509),(1320,12876304794493026664514),(1321,2150165702038314504837535380291612),(1323,1657385142522028080),(1324,1720444884026662999),(1325,139654687866982),(1326,16711139430),(1327,1008926177124515936),(1331,544996034963906582),(1332,8191322730618124664967),(1334,119687567288493311217205314),(1335,17181671629),(1337,169334790332452),(1340,8523817047),(1341,17181548701),(1343,227056063684633),(1344,1333122117772058632),(1345,1585336894333091920),(1347,202317387923497),(1348,492749102924242514252317917318),(1349,2150170653798360943369593620054020),(1351,69827109306406),(1352,1842030525804879918),(1353,8560226109437932413073),(1354,1035941177416278183),(1357,262470492037476332793191866414),(1358,20805115957),(1360,981897982156111924),(1361,15089828501747556081668),(1362,1477232909882040388),(1363,1720571878760570950),(1364,9371959419221405409406),(1365,1035947774888738918),(1369,226505905594448),(1372,6491133664182224201560955526725638),(1373,1819512527668027438),(1375,140202833576093),(1379,170982581788766),(1380,4021795576570601553964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a2e4c291055d 0x153c06d43d3875a 0x178a06dc0010a52 0xad22a7c4e30b4a) (w 0x20e400a4195832a 0x94c11385da8b4b 0x94e2d8853f056a 0x1b412985ed0c8d)) (q (w 0x8dc0c841c5838a 0x1a8c14d81c50dba 0x3bc4e4875d0e26 0x18d405b80e301e6) (w 0x187c37a41918a9e 0x1fb42d241918322 0x281a0e2c71309e6 0x169612282538536))) (q (q (w 0x1bac2edc9c90e91 0xb240f541918322 0x138c0c845e1868a 0x9f423584fc8323) (w 0x178e20483c088d7 0x17b614980b7136d 0x78a2ffc0b70fe9 0x1ddc333461d8106)) (q (w 0x9340558a168c3f 0x93621b81368157 0x11fa18bc867062d 0x1374440827309b2) (w 0x105c52f427385a6 0x92c05f42d38812 0x9ce08a8272886f 0x28842e4447f836e)))) (q (q (q (w 0x10343e8835b0f4a 0x6dc176827286b7 0xde43d281928b93 0x111c4ed845b030a) (w 0xde61c9845a8327 0x116a312c0af01fd 0x1eec4df46298732 0x24e2a380928c8f)) (q (w 0x14322a3c8eb0bc5 0x4643c04667881a 0x18b426e8a2e8233 0x15c415b462d8242) (w 0x1a7e1fb84568ae3 0x8a415d46b9870a 0x2062366c5710453 0x18f6090878d0c7a))) (q (q (w 0xdce41784d506e5 0x185a371c95f0d51 0x8dc32d475b846e 0x15bc00d81a28ed3) (w 0x6dc54085810396 0x1d1c36a41a38966 0x18f621d863c8adf 0x1a7a3b5c4af14cd)) (q (w 0x29441ff469f8712 0x1dd602b877e87ff 0xb123bfc7b70645 0x4d405c80510e9e) (w 0x1dcc55183d50262 0x18ec2ae87750c5e 0x2e607783c880a3 0xb1617689a70629))))) (q (q (q (q (w 0xc5616d84190171 0x115422883ef0e2d 0xfbe2aa82b687ab 0x124419545558b12) (w 0x15523a7c2db010a 0x4544de47878d3e 0x131c1a983fe8f1f 0xa9c31c87bf08ae)) (q (w 0xb6c19247938c6e 0x124410e43258922 0x13641e6847a8f33 0x1e6e248882a879b) (w 0xc9a3d5c54f0d01 0x21403d82db00aa 0x15626581970a3e 0xdd41858901001d))) (q (q (w 0x2143a785e3064e 0x65c3cd430b85b6 0x1d3e05b87808997 0x23da3d8c92109ed) (w 0xbb443047b785da 0x10ec26a875e8f73 0x1eee3cb8773116e 0xdca3dec7c90ca5)) (q (w 0x167c0fd47cf8876 0x1d0c36a84f70c76 0x10741b941fb8d42 0x94605d82508fbb) (w 0x1fb60fd840d0f79 0xaf23f8c7bb0dbd 0x1fd630987f3840e 0xdf40c485cb0ebd)))) (q (q (q (w 0x28540a5866b09b2 0xb3423745cb93ae 0x11be5438313094a 0xeb41d7803d00b5) (w 0x1d7c46982c509b2 0x19ac0c4845d083a 0x11bc1be8387071e 0xbb420685cb0962)) (q (w 0x6e401282d4807b 0x24dc45c81d1070e 0xbb450680630f72 0x16c01e868880b7) (w 0x18ec2be801f046e 0x214c317880d0ee6 0x18dc15388030c72 0x1fc43dd800109ee))) (q (q (w 0xf629084f70c5e 0x52c1a683610fe9 0x1e5c153851511ca 0x18bc31b85b10ee6) (w 0x12bc11b84f70c76 0xf436786f70e4e 0x13b424a87ed0a42 0x1d1c36b403d83f6)) (q (w 0x28a4346403d807a 0x269405c86c9016e 0x1b5420682db145a 0x269202dc03d0d42) (w 0x13dc31d855d0e9e 0x1b54206805b0ce2 0x1a6a02dc03d0d42 0x28b405c86eb0ed2)))))) (q (q (q (q (q (w 0x1baa05cc2db0d42 0x1a6c11b88db0cb6 0x19fc16d80b90832 0x2e6350805b007a) (w 0x1c0c39e82510579 0x15f42d886a10e8a 0x6e611b84f70c76 0x143c25281a30991)) (q (w 0xaf41498297053a 0x18ec2be85b10e8a 0x8dc27b8637054e 0x1a6c07d89a483f7) (w 0x1a840dc86eb03f6 0xeb402886148373 0x13241a68613094e 0xa7431b82a70296))) (q (q (w 0x18ec2d88237057a 0xaf414b829d0346 0x1a6c1af82370cb6 0x15f40dc841905a6) (w 0x2e427b863b0b62 0xc3435087030e8a 0xf2028c05b007a 0x1a22028c05113ea)) (q (w 0x27d43a1405b8fc6 0xf6350803d00a2 0x287a028c23311c9 0x3142b840b9875e) (w 0x61c391414b8262 0xd6c170898e8347 0x10343e885210326 0x17820dcc3350956)))) (q (q (q (w 0xd6c07180f3001e 0x1f4429081b90326 0xcd425584a9081a 0x9e4410826c8327) (w 0x19fc37581a701ea 0x6e6350803d1392 0x64c53c805b0c69 0x7ee0dc89c9003e)) (q (w 0x1eec20682130d11 0x227433c84f70c5e 0x6e60dc840d03f6 0x190434d85ff0e79) (w 0x1f943a541fb8d42 0x52c47f869a8427 0x45439882730376 0x16c435087450e06))) (q (q (w 0x20343b9863b0aba 0x94617684f70c5e 0x69c128879b0e39 0x7ee35081fb0dd6) (w 0x13da0adc24702b5 0x1f4431142518f6e 0xadc3c08293016e 0x9442ae85b1081a)) (q (w 0x1f940fd84f70c76 0x1bb201ec1b9007a 0x103434089c90f4a 0x6e6350803d0e86) (w 0x1a8401e85370e85 0x946342814a83f7 0x1f9401e81fb0ea5 0x2614138403d8372))))) (q (q (q (q (w 0x223429941b984de 0x2dc0b240c5818a 0x1d6412886a482cb 0x36a0fdc001022a) (w 0x272437540a98152 0x11b413540db8d42 0x1a842b742518a1e 0x87403685f4858b)) (q (w 0x84a10ec2790c0e 0x36c10e867f09ce 0x1a84162848b0a3e 0x64c0c840db807a) (w 0x64601e86a10a9e 0x13b4142882104cd 0x64e06d819113c2 0x13dc31d81650ce1))) (q (q (w 0x13dc31d85b110a2 0x36c0c8819313c2 0x64e3f2872682cb 0x1a220c8c19101b5) (w 0x1dcc0fd421394f2 0x18bc2d8859f0aba 0x238a0fdc4ef0c76 0xaac10981fb095a)) (q (w 0x944151820d0916 0x36c27389e1081a 0xf40b281910b66 0xf3c1b58a4483f7) (w 0x6e40df886b04ea 0xa7414b85310ae6 0x214c15387570ca6 0x18e431b859f0f2e)))) (q (q (q (w 0x19b427b863b0c5e 0x72400f868300b6 0x11dc39e8031049e 0x405b85b3059a) (w 0x7ec07480fb0592 0x12942d9851f09ce 0x278424581a708e2 0xf406d81650322)) (q (w 0x12b427386c68373 0x6e433784f70c5e 0x5940c889e10916 0x64a0b2c03d01b6) (w 0x27840b2867909ce 0xf601e80db0322 0xf601e89f501b5 0x9c2060c0c110d1))) (q (q (w 0x36e26e83cd12a6 0x9f413385070785 0xe2c488416581ea 0x64e17081ea8323) (w 0x11c20dcc0cf0261 0x7ee43d81cb0336 0x2cc148816b02a5 0xe8a109c50d0167)) (q (w 0x101444e833d0682 0xaec36d84cc843b 0x198439c84af0476 0xdf427184e50fb6) (w 0x7f2128c509094a 0x2a541848225001a 0x7f61a083db09d6 0x101428682930be1))))))) (q (q (q (q (q (q (w 0xabc12e8140844b 0x2924148847302d2 0xc6c18e831f0a1a 0x116c386821307b6) (w 0x84e202845f030a 0x116c1cf818b08bd 0x13bc347851084bb 0xdf422f825d02d6)) (q (w 0xe7c332866b095e 0x13ac274821308b6 0xe7c11286610e1a 0x89600f840508b6) (w 0x54c1ed800b0611 0x2e28682910166 0x116c19e834112dd 0x2ce112840508be))) (q (q (w 0x101422f8a270e19 0x976064809682a7 0xb1600f867d0d32 0x1c34005c4eb0015) (w 0x2cc1d18187058a 0x116c19e8341044a 0x2a059c40508be 0x1c34202845f0682)) (q (w 0x251c313400b82a6 0x1ce43a084af098e 0xa4c25284e309c2 0x2c39f850d0a12) (w 0x7c202845b06fa 0xe7c12841538166 0x14340b5818a844b 0xe7c112873f0e1a)))) (q (q (q (w 0x101422d845f02a6 0x1cfa0a9c0b3003e 0x7c22d82250426 0xe8c20281530166) (w 0xcf41a081530312 0x2ce202845b08be 0x5a20a9c4050f79 0x101431a83e90522)) (q (w 0x193c3b383d882d3 0x5f42b385690bce 0x51c21d812105da 0x138c1f487350e5a) (w 0x1ca438c873309c2 0x2c0a9850d02d2 0x2e059840508be 0xaf436885610b59))) (q (q (w 0x62c157823b058e 0x5ac14986b30cbe 0xdf422f83e90522 0x2924059839f043a) (w 0x1294286845b0016 0x272005c4050a12 0x7c37440b3812a 0x11a40ed41538dce)) (q (w 0x7c2e9416983c6 0x7c359416b807a 0x7c355418b8d6a 0x4c2f041e3928a) (w 0xe7405a86ab001e 0x84e22189fc816b 0xf6a10ec43f0015 0x12d428d422593aa))))) (q (q (q (q (w 0x6409842518856 0xbd41394291826a 0x7409142af837a 0x4dc1de83b70066) (w 0x26bc49141238262 0x2fa15ec80509e6 0xa4409a824b006a 0x157415e827104ea)) (q (w 0x13cc31d859f11de 0x2fe3d18904806b 0xaf62c38615094d 0x2292162c29b0071) (w 0x91432342d385da 0x7c01e872a85ab 0x1ba401e81528637 0x170c272818a863b))) (q (q (w 0xc7e25785d88317 0x167c30586510179 0x6dc50483418b36 0x86c03f8242869b) (w 0x65c00681ed03ba 0x66624781f30332 0x11920eec4e30d75 0x3413e8269003e)) (q (w 0x86e27286b5032e 0x1b0c23b827f0331 0x6641a685be8333 0x3410d8601095e) (w 0x6663618011000e 0x66410dc4e10ba9 0x3400380110d86 0x66636181dd0cde)))) (q (q (q (w 0x175a0eec2270575 0x34003816b09d6 0x201a121c6bb0022 0x40c521435b869e) (w 0x5ac0cc436187b6 0xdae00680070022 0x174c51086f90029 0x16c40068011000e)) (q (w 0x9aa1d6c4f10c76 0x1aa423283af9042 0xeb60068197075a 0xa4c13c875b0b7d) (w 0x19bc0cb826b04d2 0x3400386a90332 0x13a42eb43cd8022 0xf3e00680070022))) (q (q (w 0x1ec4278893b10d9 0xf3c2ea43e9836e 0x2084371813907d2 0x3400385d70486) (w 0x208437141398022 0x1aa409c86a704f2 0x19bc0cc836b079a 0xf360db89b08273)) (q (w 0x3400382430b7e 0x104c4e843cf8022 0x16c44ff860487d3 0x13cc0e2863b0306) (w 0x44006800709da 0x27fc0468604838b 0x106c0e2815502ee 0x190c149829b0d16)))))) (q (q (q (q (q (w 0x18ec2d8833d03f2 0x44006800709e2 0x14cc0de884082ab 0x71635e86ad1576) (w 0x60c03f808d0165 0x7cc113823b0c0a 0x279c34583cf0672 0x13c431d853f048a)) (q (w 0x19bc0cc8139075a 0xad4008800d000e 0x30c06b81c50b62 0x167c122897502aa) (w 0x4e41d684f10c76 0x2ce33781990486 0x55609f890d0505 0x5c40a284910505))) (q (q (w 0x2541bd89dd1526 0xe7c04080a50146 0x662051c1f3001a 0x28c30241718ca6) (w 0x40c113823b03fa 0x167c1538271099e 0x12bc278863b0c6e 0x14841be86c70982)) (q (w 0x874158809508ba 0x7cc0f68345087e 0x90c23b84ed03f2 0x1054008800d000e) (w 0x22cc11240a3830a 0x10540c280a30886 0x1f9a051c245049e 0x1e5c356870f108e)))) (q (q (q (w 0xa6431c87bf0c5e 0x18ec2cf8975052a 0x1a2c05186b709e6 0x91412183ad0536) (w 0x175c05981710d7a 0x44337819906d6 0x71609c800d000e 0x23ca0d6c0c30359)) (q (w 0x13a436381c50972 0x1adc279862f0f2e 0x5c414d868b0146 0x175c05982430272) (w 0x34003801106d6 0x14b2051c1990cde 0xdd418440b385e2 0x5c63ff8a568273))) (q (q (w 0x4da0ccc19708e9 0x9ac05b81310902 0x16242e88abb0d52 0x28c35e86ad032e) (w 0xb340cc41c58526 0xe2c1b78aa5098e 0x13ac18f86c68333 0xfdc1f9879309d2)) (q (w 0x5ac2eb8199038a 0x214c15382bb045e 0x18dc1ee85b10aba 0x26541eb863b0c72) (w 0x1c008865309ee 0xe2c35e86ad001a 0x71627285d68333 0x3400380110852))))) (q (q (q (q (w 0x1b1a0f6c1990d86 0x138c2ec899d09c2 0x7b422a85f70f2e 0xe2c00680070022) (w 0x22720ccc1990d86 0x1ac420e897b07d6 0x132c35341ed8332 0x7b41ed81030ed6)) (q (w 0x1ac417e84eb0bb2 0x175c27486c70332 0x34008800702d6 0xd14204889c83db) (w 0x664358890103da 0x3400880070e26 0x52432c86a883db 0x4b40cb80b7019e))) (q (q (w 0x11f417b847a8293 0x28c0a4809683e7 0x1c38981ed0d66 0x7120f6c00d0022) (w 0x20ac0e2c6b3003e 0x7f611b887c83f3 0x34003801103f1 0x7e6358848d032e)) (q (w 0xf220ccc1ed0332 0x97c33341ed881e 0x117a112c5230c6a 0x5bc36386b50fba) (w 0x199c07f84e109ca 0x1764051812d0c6a 0x34003801109c6 0x62c112840d0a46)))) (q (q (q (w 0x7140fc81990d6e 0x62e0068011000e 0x164083853307dd 0x16c42ae81370066) (w 0x173c27989330c76 0x1c4c35e86ad113a 0x3400880070316 0x4040cc86b7081a)) (q (w 0x4b40cb826b016e 0x4400680150146 0x62c3898821000e 0x560038011001a) (w 0x13541f1836309bd 0x12bc3c1899d098e 0x13ac28785d9094a 0x10540ab86bd0d5a))) (q (q (w 0x1e5c31885dd0292 0x13cc31b82a70c5e 0x66435b8abf0d8e 0x440c587130d66) (w 0x54155800d000e 0xcc20788fc8067 0x5405181990d6e 0x174c07d83ae8067)) (q (w 0xcc35a8197007e 0x1c008818b0e26 0x180200ac015001a 0x1c4c051801513de) (w 0x3400880070316 0x363d1899c800f 0x139427587130bb2 0x9c402984368023)))))))) (q (q (q (q (q (q (q (w 0x166409a829111de 0x24f452140158aae 0xd2019c4af133a 0x28e15d8233021a) (w 0x13a42ea841d0021 0x167c49c82708023 0x13c43c1863b09ae 0x4400382cb0f46)) (q (w 0x18aa008c4e90baa 0x13ac2ec801109ca 0x1c1a1833f0676 0x167c305828a8023) (w 0x10bc4ca40fb8b36 0x52620783c08203 0x4416481eb03c5 0x1c1a1833b067e))) (q (q (w 0xb2424680608317 0x18600381c9049e 0x174c0cbc2c90781 0xcfc0088945007e) (w 0x39400383430676 0x1c4c27886390f7e 0x297c008894500c2 0xd0c19d833f0316)) (q (w 0xcfc1a18089000e 0x150a030c0070676 0x1c0cb40e58212 0xc9c04183a48213) (w 0xb2c16484910642 0xcec19f83430112 0x62e03085bf000e 0x62c20780f701fd)))) (q (q (q (w 0x22416582c9078a 0x42403085bf049e 0x1c1a1833b067e 0xcec1a1801103c6) (w 0x86a030c007067e 0x15743018451084e 0xfac2f98a5f0f02 0xf0446d81eb016e)) (q (w 0x5ac0f1862b078a 0xd0c00889450592 0x1804003833b067e 0x1ed410d406180c2) (w 0x4400f894481ef 0x1c1a1833b067e 0x4260f58a5e81ff 0x17620c5c11505a5))) (q (q (w 0x444a284e301ee 0x1c1a1833b067e 0xb241a1810900c2 0x174c003833b067e) (w 0x5ac389406181fe 0xcec008894500c2 0x460038343067e 0xf12030c5210015)) (q (w 0x35c0d040f781e6 0xa54123825504ae 0x1b403c85d681ff 0x1cd40b2846a8213) (w 0x69c37a41658dea 0xc29986cc82d7 0x154c055890f0522 0x10a44c081190b4e))))) (q (q (q (q (w 0x1f6c08687150eb2 0x5ac36f81650d12 0x98440e40ab8eba 0x27c40e841978b86) (w 0x65c3938063046e 0x5ac36f80ab0e96 0x66c37a81650d12 0x10c2055c7350eba)) (q (w 0x8dc0e54165805a 0x8dc2a081ca82d7 0x66c52d86df036e 0x94c35241978eba) (w 0x9143ed8a210242 0x68621482d28333 0x4d20ccc1990eb9 0x71602981bd0866))) (q (q (w 0x32c2a985431495 0x187c3e180310176 0x59415985d50232 0x10a42a787530342) (w 0x7241278715021e 0x148c3a586890832 0xa1c3a041198fb6 0x1064344811909ca)) (q (w 0x4660cc81970eba 0x59614d87af04b5 0x1a9434480c70336 0x1cd405581990232) (w 0x46606381648157 0x4a20b2c2bf07b5 0x1e7c19180af0086 0x100c4a189071552)))) (q (q (q (w 0x2aa021c6c705ae 0x24f4098412989e6 0x1f6402d408b8116 0x1cd440e80b70336) (w 0x1754181808a80b7 0x1d2c53986f501d2 0x1efc02d812d0086 0x18ec31c855d0a7e)) (q (w 0x227416d819b0252 0x1cd440e8029016e 0x1c9c25180aa8053 0x2dc0d386df0052) (w 0x10c3f786f48087 0x2dc055819b0d12 0x163431881288087 0x2dc02187e30fb2))) (q (q (w 0x1cd431a80438336 0x18e4429870080b7 0xaec29e87e68117 0x1a9414b829d0846) (w 0x13ac0c182b70ea6 0xd8c1c683850cd6 0x20343df845708a2 0x18bc31c85b10b3e)) (q (w 0x1d6409e81290c76 0x288c1e183eb0e2a 0x10c39383c5005a 0x16c3a587350052) (w 0xb340458128805b 0xa40218727078a 0x13402d874b0e6a 0x2ec37a402d805a)))))) (q (q (q (q (q (w 0x1b7c2e881a70a5a 0x18c02983850846 0x4d4148845708a2 0x18ec31c855d0f7e) (w 0x1c543ac81291266 0xa41e183eb0e4e 0x1cd402181030156 0x1b7a02dc02d0d12)) (q (w 0x1bd449381a700c6 0x66c20786a50232 0xdfc515408b8786 0x22c3a583eb00b6) (w 0xa439383c30206 0x1a2439a80430156 0x24ec227402d805a 0x214c3df838b0626))) (q (q (w 0xb3439381290c72 0xf0c016802907d6 0xa639a8043078a 0x1cd401486350e95) (w 0x14c44340298086 0x81c1018616805b 0x14c08889268087 0x1d0401e873480b7)) (q (w 0x25b2014c0ab0052 0xb7407b408b8702 0xa6c51086a48157 0x46607781ec81ef) (w 0x4a612280c7109d 0xf0a0cbc245109d 0xddc1d24199881e 0x74621784828397)))) (q (q (q (w 0x78e4a182fd0011 0x2a820f6c0af1039 0x17a20fcc39d072e 0x139437a86e90876) (w 0x1bb436481b709c2 0x23a103c4e313b2 0x81a047c33d0826 0xd5c19542078a46)) (q (w 0x89636d84c88437 0x90e1d884e502a5 0x81c37586af051d 0xa0436484e10dea) (w 0x81c0f886ea84a7 0x7c611b84e10dea 0x94c0f884eb0dd1 0x19d20f8c6c90502))) (q (q (w 0x3ee0db870b01f6 0x1b24129c1b70bd1 0x1bd421384e30dda 0x7c42e186eb09c2) (w 0x1ba20f8c2430dce 0x7c60f8826189ca 0xa1e4d0830b0ce5 0x1b9412189f50dcd)) (q (w 0x1bac35782868517 0x139437484e30516 0x90c37381f10926 0x7c627086f50dca) (w 0x138437a87b51091 0xb3c1da424383e2 0x1e0c49f84d50fce 0x17e42fb85dd0f2e))))) (q (q (q (q (w 0x188422b8233045e 0x12bc241842b0f66 0x90c13042878716 0x167c304885e8487) (w 0x195c11d805e84c3 0x1074005845b03f2 0x1ba40a9840d06e6 0x148c0f884e10dea)) (q (w 0x90c37582070ce6 0x258202fc84909ca 0x16520a9c52f0722 0x98432541f1890e) (w 0x115a0fcc5170ca2 0x14c296420785d2 0x1e5c3d6424380b2 0xa2e2578261901a))) (q (q (w 0xc72147c4eb0d5d 0xac602f86f309d2 0xa3c15fc4e90de9 0xb2e02f86f3063a) (w 0x1bb216bc2e708f5 0xd8417383010516 0x18bc3cb851b083a 0xb2c15886f509de)) (q (w 0xac602f86f3063a 0x21da165c7890a2d 0xdc17d42dd859e 0x2672174c3130632) (w 0xbc63cb828b1276 0xbde21f84431541 0x40c429897907b5 0xbee27b89330c72)))) (q (q (q (w 0xc0632982010575 0x18ec2d88309806a 0xd9c3f3431f89ee 0xcee0c3845c8673) (w 0x232219ec37f12fd 0xd1625781f909a6 0x61400280eb011d 0x100419783fa800b)) (q (w 0x11cc44982c8811f 0xb240d580108593 0x19ec00f867c8357 0x1b4400f86d28593) (w 0x1ccc00f873e865f 0xd8626b89de86af 0x1f9c11984a90329 0x146425b84b509fe))) (q (q (w 0x24bc46283470a36 0x1bbc20e844305ee 0x110403041958dc2 0xb1e00382c680c3) (w 0x18a217bc18307f9 0x148c33343678816 0x156248805486d7 0x2d21b7c4090a8d)) (q (w 0x126415e40b5872e 0x15602a830a857b 0x712185c34b14a5 0xb0417c41c58222) (w 0x27c10f80948583 0x240084095814a 0x4d408885a08013 0x13e209ac243026e))))))) (q (q (q (q (q (q (w 0x10f4049421f870a 0x5f40bd80530486 0x1afc49381050422 0x18ec2b5855d100a) (w 0xa24138405389de 0xe5c1ce80888127 0x5ee22286188113 0xf0a0bec9e50a2d)) (q (w 0xe74555421181ce 0x234410984630513 0x3bc14042f9830e 0x1ce400f872d0b86) (w 0xbe620a852305f2 0xd2e00f803d0e59 0x105423188d10169 0x64c39640b5830e))) (q (q (w 0xe7c17d871e8327 0x64c21f845d06fa 0x288416680b70d02 0x1ce439681eb0786) (w 0x64e20a81870696 0x14e383810d00a5 0x3b404e823f0505 0x11c534814302da)) (q (w 0x3b61ed8139008a 0xd0c37682ab05ed 0x3b40818127136a 0x1d4438f80530d02) (w 0x51c0a88523073e 0x1c340a788d108ba 0x5ec3a986bb087e 0x61c00f8739082a)))) (q (q (q (w 0x3b61cb828880a7 0xed416684a906b9 0x1d9c27f84b50b06 0x1d3438385190a36) (w 0x18bc2ee8797068e 0x148c3a884ef0c62 0x10742218aab011a 0x14c076845d08c6)) (q (w 0x55c226817b0ea6 0x7c39c8187082a 0x4e615e84c680a7 0x53e1cb844308b9) (w 0x2d429187510326 0x2d60298187082a 0x8fc03481c103bd 0x142415282f908da))) (q (q (w 0xd0c1b5811f06de 0xf0c07680f90bc6 0x148c23188e70422 0x2d439c803d0ea2) (w 0x1aec0c380530e5a 0x2dc0d84053882a 0x14343a986350526 0x117c555841d00c2)) (q (w 0x239c376841513b6 0x1cb41a587510a46 0xdaa030c739003e 0x18431a80b582de) (w 0x1cb41a587510f0a 0x118a030c739003e 0x10542918061016a 0x7c396834b0ea2))))) (q (q (q (q (w 0x7c39686350e72 0x1d42030c4e50e72 0x199411d8061100a 0xf4368405380a6) (w 0xdcc06d851c80c3 0x36e1498a06816b 0x8dc1a284a503f5 0x3b6504859b036e)) (q (w 0x22720a8c3e903c5 0x109c07d41938806 0x29b41ea40fb822a 0xe001852d0a6a) (w 0xedc1d483ab11bd 0x49c0ba41b1877a 0x1c3c128878682eb 0x18e42d887970f7e))) (q (q (w 0x7ee27b863b0c5e 0x7ea108c10d063d 0x410841fb8002 0xa261d4808a847f) (w 0x6ce25981b308f9 0x9c2152c1b703f1 0xbe63bb8773112a 0x2a2217dca130c05)) (q (w 0x2061ed83030102 0x41419b81350ba1 0xc7e1bf8454826b 0x1f4c10f833d0269) (w 0xd0e0758370826b 0x43c05c82910585 0xb72148c4290eda 0x1efc41e42dd89aa)))) (q (q (q (w 0x17c37984ef0c72 0xac437286eb0716 0x17c47186f28563 0xd1430f86ea868b) (w 0x1ba415882be868b 0x254413a42b1868a 0x18ec2cf81b71242 0x4ce088813284eb)) (q (w 0xd1602f831d0de5 0xd1219dc40f0675 0x6541ed42bf857e 0x18ec2d882b10206) (w 0xc7427a862f0f2e 0x65602f86f3057e 0x18bc3cb828f1485 0x1bcc15f831d09ea))) (q (q (w 0xc720cac19500be 0xa3e02f86f309d6 0xb9c27b82610c5d 0xafc35786ed032a) (w 0x17e02f86f3051e 0x293422a820106c9 0x23cc48f870f125e 0x16c43cb87bf056e)) (q (w 0x201431d862f0c72 0x9861b4847a832b 0xa3e22084471289 0xac60db836103f1) (w 0x92e280824b0519 0x4f409f807f0505 0xa362258448827f 0x39e07c80e70021)))))) (q (q (q (q (q (w 0x86207cc63d0e51 0x85425d81bb120a 0x28cc0ba8010842b 0x44454541759316) (w 0xeac1d4801d0692 0x21fc0988457026e 0xfd406488791386 0x18c42ee863b0aba)) (q (w 0x86627986390f7e 0x1cd215fc36308ad 0xd163a0831d807e 0xd7634c803f0d2d) (w 0xd8639c803f0e59 0x1ce219fc027067d 0xc6c39b434b8696 0xd8e14a876e8637))) (q (q (w 0x118a10ec5230439 0x7c34c4365873a 0x7c3a043698d2e 0xdc63df813486df) (w 0xf4a1b9c0e904d5 0xa4c444437b883e 0x10fc170437f822a 0xe0605b83a685c3)) (q (w 0xe161c5861f1565 0xe3614a82991351 0xb420e8c38b03a1 0x106434c43a58b4e) (w 0x12fc11180a0874f 0x3c00442218442 0x61c1b240098026 0x23441098008801f)))) (q (q (q (w 0xaea007c187001e 0x12d42414213844a 0x135436082708447 0x24fc3f3422589ba) (w 0x944119822f0986 0x23d442384570576 0x19242fc85a90002 0xeb64a5845086cb)) (q (w 0x142a094c29b0251 0xa5442743af852a 0x102420b8008876f 0x43421789168787) (w 0xf265018650878b 0x26aa1ccc3990011 0x17a1e7c9250ec6 0x171c02f43d384f6))) (q (q (w 0x1c6400f871a87ab 0x146a1f1c5c309ca 0x19e402f83e98792 0x12bc1f1827f04f6) (w 0x1384271871f0e4e 0x12bc1f443ef883a 0x10743a0867d0e72 0xfee56389be87d3)) (q (w 0x27d4396867b0e6a 0x17c27283e9003e 0x148c1f787cd0f52 0xfa620e84e109c6) (w 0xf8a15cc27b0571 0xae43f443ef84fe 0x1c641f7867907c6 0x1ddc2d389fe8573))))) (q (q (q (q (w 0x22438d865d137e 0x1034005845b09ca 0xfa413d805f0a46 0x22615c85c30572) (w 0x22604483ef0cf1 0x22a41b3837912b5 0xfa4291840d0016 0xb2213dc0890926)) (q (w 0x9ec29188a909ca 0x2a13dc0890926 0x1de4489400b8a46 0x36a15cc245025e) (w 0x4a41b489f7021a 0xf5413d84e5048a 0xde400440db8112 0x148c206800b06ce))) (q (q (w 0x22604483e901b6 0x2a9a06dc1b702d5 0x22120b5c6510c1e 0x9ee0dd892b12a6) (w 0x23ca1b3c46b00bd 0xbf430643798792 0x1b4401f86d28793 0x656217819487ab)) (q (w 0x1b52030c03f00c1 0x1064206868d03f6 0x13a436f86d9113a 0x167c3cb82ca83f7) (w 0x18d2165c63b0c5e 0x246c26743e38cee 0xf439743e9896e 0x9f613e805e87df)))) (q (q (q (w 0x17a132c26500bd 0x99c02f426984d2 0x3d607a805e84cf 0x17a135c26b00bd) (w 0x38402f426d84da 0x3a6074805e81c3 0x17a078c0f100bd 0x3f402f425f84be)) (q (w 0x9e613c805e81fb 0x17a0d2c1a500bd 0x93c14041a7834e 0xa0e12782828503) (w 0x17a155c2ab00bd 0x236c02f43fd8f4a 0xa8e151805e8803 0x17a204c8af00bd))) (q (q (w 0x278402f44139026 0x106e3d0805e882f 0x17a218c99700bd 0xb1c02f44339206) (w 0xa86150805e858f 0x17a172c2e500bd 0x1e5402f43e187c2 0x10ee2e0805e886f)) (q (w 0x13a220c5e500bd 0x34c02f404f849e 0x111e3cc805e81a7 0x153a224c24f0f55) (w 0x93c312444b849e 0x5561278154889f 0x17a228c96900bd 0x6ac02f44658fd6))))))))) (q (q (q (q (q (q (q (q (w 0x5d60ba805e8357 0x17a09fc24f027d 0x1374432405f86e6 0x7600e801b0772) (w 0x93e39984e30e59 0x24ca017c0eb005d 0x23a41e143738192 0x1e6c1e0853b03aa)) (q (w 0x1f520eac48d05b6 0xef2234c1bb045e 0xd942c685dd0582 0x444083850d07d6) (w 0x33c0ac877b0526 0x1cec27e81d50e52 0x1cdc0e4848d048a 0x1b4a0acc71b0112))) (q (q (w 0x1c6c246815901da 0x2dc149819681db 0x2ae20acc63506d6 0x16c429f81070f92) (w 0x26c431d82cb037a 0x56439f84f5079a 0x103425782450dfe 0x13d408682ca82b3)) (q (w 0x137a0eac4af0e7e 0x164440685df1336 0x143414987710b16 0x33c26984d509fe) (w 0xee4144831886cb 0xb044bb801b077a 0x20c4477885d02b6 0x6f42cf853f0bba)))) (q (q (q (w 0x1944324864b036e 0x8341b2878303f2 0x17bc34c841501b2 0x56439480cf0252) (w 0x91437f86b50e76 0x7542918737095e 0x2a4440b41598e6e 0x10ac24182b708ae)) (q (w 0x295c263822f0906 0x1cec2d385f70c36 0x1ce20adc38b0dfe 0xe620eac24f003e) (w 0x4344b342898726 0x43c4b342c1846e 0xc140d54365846e 0xc1622884890642))) (q (q (w 0xc8419580450355 0x2074392404588a2 0xc8648087248357 0x4bc3a88a7f0aa5) (w 0x13408689fb09d6 0xcac15c80e88657 0xc8c086804d004e 0xc8431581e306ee)) (q (w 0x1c9436180b7077e 0x6ac15cc3e50e7e 0x4c0f6879e8357 0x4e44e840b0806) (w 0x20741918a3f067d 0xa240f1844305b6 0x102c20180070012 0x78a009c013113a))))) (q (q (q (q (w 0x10c20f1c4050822 0x135c0be41ed8312 0xa6c1d34321940e 0x135c50e81f68657) (w 0x1d0425781f9067f 0x138c39c81b709c2 0x2104257834083f3 0x7e60fc86d28683)) (q (w 0x1cfa152c4af0549 0x148c27e439983f2 0xe6413f891c874f 0x13843a043998e7e) (w 0x1a640d383e087cb 0x1bfc39d82868807 0x1cdc143c4e30e72 0x1cfc27087410732))) (q (q (w 0x10c4163871a8863 0xb1c1fa8402858f 0x1cfc13f83990e6e 0x12bc4e9815a858f) (w 0x138c39c83990e6e 0x56e39f83e50e7e 0x2a740b44403858e 0xa4c113859f0a1e)) (q (w 0x23cc01c89710ca2 0x1c6c04287db095e 0x138c39c83eb0806 0xe6439b873f04fe) (w 0x167c2bb4169858e 0x23cc4b88651044e 0x124c04287db095e 0x9fc27187390e36)))) (q (q (q (w 0xa1c1cc87370e7e 0xe6439b8169058e 0x5a639f83e50e7e 0x8f409581a70979) (w 0x3d421981090282 0x34c0848145031a 0x56c21d80f50866 0x5a439483990d6a)) (q (w 0x152069c73f04fe 0x1ca4069871b0926 0x1ce2069c73f02d2 0x1b4c39f84e304a6) (w 0xe6439b842f01a6 0x22c2069c73f0fb6 0x12bc1a641098206 0x5060d382648257))) (q (q (w 0x504369874701a5 0x65427941458526 0x51432980d282b7 0x136c0d98248828b) (w 0x96c12b819d033e 0x63611583f082d3 0x5a20cec4af0561 0xf41a586d30656)) (q (w 0x18ec29f837d1222 0x18dc153862f101a 0xbfc1e1416989e2 0xc40b481b38646) (w 0x102c4b9877e8063 0x1bc44e82db0326 0x5a6055807b0022 0x8ae1e1839511f5)))))) (q (q (q (q (q (w 0x1bc05b80010061 0x9262448a248063 0xc412dc3c90785 0x15624880548063) (w 0x92440e84010062 0x1ec008825b00de 0xc616d889d0156 0x1ec008825b00a9)) (q (w 0x15616d889d0156 0xa1e44e83750785 0xa9c0c6829b010d 0x114c30185fd0ac6) (w 0xe5433487550852 0x1a8c36e83c306be 0xc9c24687490ea2 0x1004000837d050e))) (q (q (w 0x9241f5881d016e 0x96c01880d300de 0x2ac03d801102d2 0x15416d8315113a) (w 0x1ec008806f0366 0xc644e80ab05b6 0x260202ac40d0635 0x1e5c3e3406f884e)) (q (w 0x10641e0407b8ee6 0x22b446e408785b6 0x156c2d7829b103e 0x1a8c02680c7026e) (w 0x2ae0188687010e 0x8ec4fd837f00bd 0x1b7446e807d034e 0x17e02680310d0e)))) (q (q (q (w 0x249404c815f1355 0x16bc2ab854b0f7e 0xe4411b85ab0b5a 0x5742a689aa80fb) (w 0x2620aec39102c2 0xf3c2ac81630a96 0x1f4456815d026e 0xa03ec2370722)) (q (w 0xa1423240038d3e 0x184400140998392 0x155c3df8775026e 0xa4c40f85ab0b5e) (w 0x1ac38980a70132 0x17c03e866900ee 0x1343aa87110762 0xc434380870d46))) (q (q (w 0xbf428140038156 0x1cfc18682b907b6 0x22740188687015e 0x28fa02fc003103a) (w 0x9c02f80110356 0xc39f881d113a 0xe0188687061a 0xc013c9f50e91)) (q (w 0x106c07480108007 0xd9436e405f903a 0x11418284910ea2 0x64c00982890e7e) (w 0xc434382db000e 0x115c1c482c28027 0x107c3bb87bf1462 0x207c3e085a70b5e))))) (q (q (q (q (w 0x99a035c1b7046e 0x15ec02b806b0526 0x45411b847f036e 0x225c1ac875080d7) (w 0x22741f5875500d6 0x1a1c0098749046e 0x8ac334406b8062 0x3f407483cf0e26)) (q (w 0xc16d806b016e 0x22741f580130e92 0xf6a009c0310d0e 0x1d4415c81b70212) (w 0x207402f83030492 0xc3411b80130e7e 0xc018868705b6 0x111c36e4013913a))) (q (q (w 0x1e6a009c0030026 0xc4142406b834e 0xa42009c06b0026 0x32c13b406b8552) (w 0xc941be833080ef 0x32c001807705ce 0xc43438013004e 0x1de0188687021e)) (q (w 0x1b7402b819f03f9 0x1a1c00980cb00ee 0x15e01384290062 0x106417e844f02c9) (w 0x1cfc40e889d0a06 0xc416d801700ae 0x4ba02bc0130006 0x8e408184cf101e)))) (q (q (q (w 0x19a41ed84af00ba 0xe541bb87510dba 0xc8c244849106fa 0x13a417e875d064e) (w 0x207444e80b70a06 0xc018868705b6 0x1a8c06384388007 0xc39f83eb0832)) (q (w 0xc43438013004e 0x1ac1ef891480ef 0x226444d8a4d0616 0x55c08784290fbe) (w 0x9c3aa87110762 0xc39f804f0ea2 0x1a1c00985f70aa6 0x44c072406b8062))) (q (q (w 0x4c409b881f115a 0x1ac35180c70536 0x15c0098711061a 0xc39f80310d0e) (w 0x1ea035c5530b4e 0x269203dc427095e 0x2e416183890702 0x1dc1bd84290eda)) (q (w 0x1d4401380570eaa 0x1dcc001873f009e 0xc4343801300d6 0x1a1c001873f021e) (w 0xbd449440038062 0x19441ec856b05e6 0x12bc0e7878d044a 0x16142a4858f0242))))))) (q (q (q (q (q (q (w 0xa5c14e823b045e 0x1b6421482b70576 0xf436e84e30dae 0x105c1418142804f) (w 0x13b41f18a3f024e 0x13ac4ce86d6809f 0x13c20e84450dbe 0x13e278862f0f2e)) (q (w 0x13c0c486bf0ca9 0x13c04b8670809f 0x1b4a027c635016e 0x1b52027c04f00c2) (w 0x14d202bc04f0202 0x1a8436a4061806e 0x13a4369404f809e 0x15c36f406b809e))) (q (q (w 0x1b4a02bc6cf00d6 0x13e02b804f03f6 0x120a02bc7c51339 0x139436e406b8716) (w 0xc5a03ec04f00ef 0x1b3c1cb82ed10e2 0xdf43c282890462 0x1b5c291800b08b6)) (q (w 0x43c02786dd09c6 0x1692005c07d0da6 0x61434680878242 0x1b4c005867107fa) (w 0x148c22f400b80fa 0x103402786dd0016 0x25e27086dc8017 0x16c40134099809e)))) (q (q (q (w 0x29e4f58670804f 0x1b5c4ce80270ca1 0x227c36f86d309c6 0x26400586d500fa) (w 0x1a32013c04f0dba 0x1b5c05380271442 0x1b7c03e86d309c6 0x1b7400586d509c2)) (q (w 0xa24022400b809e 0x1b7c4f583fb0daa 0xc427085e30ce2 0x1b5c353848d05b6) (w 0x107403e86d309c6 0x9e02786dd0016 0x9dc36a80b70c69 0x2c20e810f05a6))) (q (q (w 0x1b7427186d705da 0x1b4c01386cf009e 0x17b413e400b80fa 0x14fc2e1863506d6) (w 0x1b7c3da816b0daa 0x1b4c01386cf05da 0x1b7427186d700fa 0x13c36e84e1009e)) (q (w 0x9c0058670804f 0x95410284c88017 0x16d2013c2990466 0x1fcc264404f852a) (w 0x1394369407d8466 0x26600586d1003e 0x56a053c00d0dba 0x1b7a055c6cb0db2))))) (q (q (q (q (w 0x1b4c05380af89d2 0x25c00586d1007e 0xcba04bc0a70dbe 0x1b42053c00b09d2) (w 0x1b7a072c00b003e 0x7fc41d40fd814e 0x2c27583d48203 0x25c36b84e30dba)) (q (w 0x641d580b2812f 0xef41da83190626 0xaf440b82cf070e 0x1b6402185810b0e) (w 0x214c31885dd0d96 0x2c36884ef0c72 0xe1c02887e68087 0x1b2c36c8043098e))) (q (q (w 0x13bc31b82a7095e 0x1b5c36e8097086a 0x10e04b843d09d6 0x148c10e831108b5) (w 0x80c21a87e7068e 0x275c26784c70caa 0x1b5420e86cb0db2 0x16c429185cc80a3)) (q (w 0xdf448c40b38c4e 0x10c21e80b300a2 0x25c20e842f0daa 0x10e27586d7095e) (w 0x192c31984ef00ed 0x14636b84af127e 0x12bc1f48a3b03ed 0xa9c3178797101a)))) (q (q (q (w 0x184c3ab41098c6e 0x44e0f386cb0166 0x18dc30982a70ead 0xe1c08986dd09de) (w 0x10bc36a81e70d96 0x144021843d086a 0x133a089c09709d6 0x13bc36e80b3045e)) (q (w 0x10bc36a81130212 0x25c25780510086 0x7ca021c4eb0dae 0x145c29884d30b76) (w 0x2b243ab4051927e 0x16c403e80510212 0x18bc3cb880d0c76 0x10f42578637054e))) (q (q (w 0x1b2c36c84f1086a 0x13ac36b83cb012e 0xcbc05780770086 0xa6c0cb40438016) (w 0xcc27586d680ef 0x18bc3cb803f0da6 0x2c36886df09e6 0xc1c14586d68067)) (q (w 0x13cc317803305ce 0x101411884e90dbe 0x1b7401f86d30822 0x10c00586d10132) (w 0x210401d87908067 0x138c4cf86d68077 0x1e5c31984ef0dba 0xe2c54185f70bf6)))))) (q (q (q (q (q (w 0x1b3c01986d507d6 0xce02180a70dbe 0x48a04bc1ad0361 0xeb204cc3bd0692) (w 0x12bc02183eb085e 0x2ac36e84e30dae 0xdcc36e40a781fa 0x8c43cf810309ca)) (q (w 0x105420884050d1a 0x1b4c021800b0da2 0xcc05386d501ca 0x5cc2df400b8ce2) (w 0x8c41c9879f024a 0x1a9c208840503c6 0x1b54005880b0086 0xcc07286d3014e))) (q (q (w 0xce1c5808a8017 0x1514552898d00c9 0x30c0d6852b0ba2 0x1c041f98313006e) (w 0x1a1a01bc38b11e2 0x10fc315404389ca 0x22e08380c480cb 0x29e00082451571)) (q (w 0x2ae08a84af0169 0x2be09387cb0e49 0x2c03a80690e25 0x2761138237013a) (w 0x12bc40687970179 0xc4c00c80608167 0xdbc39a40618632 0x2f63ce873e816b)))) (q (q (q (w 0x10da062c1a70015 0x3960fc83d30f4e 0x5c421583f71535 0x1ac27f85011096) (w 0xa4c151820d02fa 0x1ad425786ff0e76 0x10ec34c84e10e82 0x1e9c38d84e30e72)) (q (w 0xf4c07285c30e6e 0x7e41e9814103f2 0x7e41e9814081cb 0x69c247847081fb) (w 0x7e407280fd0a0a 0x34c1bc867c81cb 0x13843a084af09da 0x3f607284e30e72))) (q (q (w 0x19f427180ed0e71 0x1982076c4ed01a6 0xaec4ff82270c3a 0x189c01380508213) (w 0x1e5c2c68251101a 0x4242d385a90b62 0x12bc39d8341035e 0x1cdc12284690e36)) (q (w 0x39438d84930112 0x1ce40fc84e10e82 0x39407684fb09c6 0x562013c4e10e82) (w 0x1d04072802701fa 0x1ce4069867d09c2 0x25f2013c4e309da 0x7940054089871e))))) (q (q (q (q (w 0x386070826881cb 0x3b609281270e25 0x1d0a036c06d0015 0x138439a40fd8f9e) (w 0x44e07781988213 0x2a091c48f0015 0x84054412583c2 0x2a627187388043)) (q (w 0x4be34c803d06b9 0x25fa0a0c5c306d1 0xa6454887e70e2e 0x57600f83ee82b3) (w 0x7520afc445051d 0x60c1a141618696 0xbe039802e82c7 0x3fa039c4e50281))) (q (q (w 0x33400e40ff83d2 0x13f413f800a803b 0x506249800a819b 0x2a0b2c48b0015) (w 0x8f400541698922 0x5ce0ec800a82d7 0x2a0bec1d30015 0x20c005407f80fe)) (q (w 0x216042800a8107 0x2a03cc0790015 0x1a4005407580ea 0x1c6038800a80d3) (w 0x2a0c1c1a50015 0x70c005418d8382 0x65e0d4800a8327 0x2a0ccc1d70015)))) (q (q (q (w 0xf4c005419f84f2 0x69e0ed800a834b 0xa02005c1df0015 0x13a43ae41a98392) (w 0xdb414680808357 0x267c33481030eba 0x167c3cb89ff04e2 0x1b0c313861b0b62)) (q (w 0x6b412c41b1848a 0x6f400585810336 0x89c1198295035e 0xaec15b89751082) (w 0x9142d8859f0a7e 0x65c16f802e8337 0xdb4146808101da 0x66c328899f0eba))) (q (q (w 0x1d54361808502d2 0x1f84504402f8e22 0x26643344081846e 0xbe0d88081005e) (w 0xce2032c44300c9 0x1f4c44584551262 0x180c2a985650302 0x2820cbc1310aba)) (q (w 0x19ea020c0a50082 0xb5c1ed40a1807a 0x145c081841d09a6 0x18ec2cf8791001a) (w 0x13c43178797101a 0xa644d1400d895e 0x6ce03f81428363 0x706031823712d5)))))))) (q (q (q (q (q (q (w 0x10020e1c2270015 0x13ac3a141c985c6 0x9d420e886c839f 0x756078840883a7) (w 0x9b2066c1230199 0xff2078c0f10306 0x31413441838a0e 0x76617885a683af)) (q (w 0x1d2a0ebc19f03ad 0x77e31e81db89c2 0x71e07281c70249 0x78607a801f0e55) (w 0x8e01280230fb1 0x1e40cc80e10021 0x77c2ed402580da 0x6640f081d68333))) (q (q (w 0x6660ef87490e8e 0x1f4c0efc58905a1 0x1a020f0c33d043e 0x1c1c38f872d026a) (w 0x1c6c09a872883c7 0x68438c41358dfe 0x4d20f2c01f021e 0x1c8209ac1e50e76)) (q (w 0x66439b41e58322 0xae015833683d3 0x18ec2d8800103c1 0x78627a86390f7e) (w 0x211c3e9829502b1 0x78438f865312ea 0x18ec2cf82450002 0xa9c0f286390f7e)))) (q (q (q (w 0xda0f0c4f50c6e 0x11e41ad40378766 0x205c21184c707fe 0x2654515829b1522) (w 0x44208653067a 0xa9c31c87bf10a6 0x167c12289750c6e 0x1cb41c584f50c76)) (q (w 0xa9c0f281e10e32 0x1820f0c4f50c6e 0xc62030c0c30766 0xee400d83a90066) (w 0x35c01187ef077a 0x177431d853f0002 0x13d431c88530c62 0x15b407f85808067))) (q (q (w 0x6c408b85290a5a 0x442081bd0f22 0xcc2cf89750b62 0x13d431d853f13ce) (w 0x1d0c38e80ff848a 0x7860f087450e56 0x194c14980c504c9 0x25e20f9c1e1033e)) (q (w 0x40c08b83db11be 0xa7c5078093037a 0x194c19e81e30466 0x15742cf85b10576) (w 0x107423088530c76 0x115c1fa899507ba 0x13dc31c87bf0716 0x18dc15381e503c2))))) (q (q (q (q (w 0x1ce2049c1f309ee 0x1574049867d026a 0x13dc31c87bf0c76 0x28a049c03f03e6) (w 0x24c33c80a38002 0xa9c0f2863b0b62 0x24e0f984f70c6e 0x79404980a30cf5)) (q (w 0x18ec31b85b1054e 0x28a049c1f309ee 0x18ec2d8867f0e8a 0x24e0f9809309ea) (w 0x29e42081bd014d 0xfc274873b01fd 0x1a740e68a2881ff 0x3fe04980ff00a6))) (q (q (w 0x1c6a053c0c3014d 0x3fc01f80c389d2 0x15c402d808a81ff 0x22e0cf814480b7) (w 0x324098846100b5 0x1574097808b0cfa 0x148431d84130b62 0x13a439d86ff09ea)) (q (w 0x30c07f8093007e 0x1dcc316405b807e 0x13c431d859f0c5e 0x13a4394872d0e32) (w 0x643f7405b80b6 0x6601187010036 0x77c011c38312fd 0x431d85b1108e)))) (q (q (q (w 0x24e31c87bf0fa6 0x1c242a1822d0b01 0x400e81050216 0x30e06785c506c6) (w 0xfc39b873b0125 0x190a064c4e909e6 0x14fc2cf85b1014e 0xd72053c4f10c76)) (q (w 0x29c149829b157e 0x29e27480c906c2 0x13a405389c90e51 0x32601f808a814f) (w 0x19f401f873b047d 0x13a401f80a70192 0xca420381508193 0xe7c04181a3030e))) (q (q (w 0x6bc0e140ff800e 0x4940c681c6820b 0x42e042819f0542 0x314085823f0cf5) (w 0x1acc053805b02d2 0x992085c0c90e5e 0x39411386170526 0x16c0428169018a)) (q (w 0xd202dc0a7033e 0x454398814b03ce 0x16c42ae8773101a 0x19ec27b863b0c5e) (w 0x1cbc085869700b6 0x13a4394872d0df6 0x12c0e340358192 0xc041d7404b824a)))))) (q (q (q (q (q (w 0xaec329820f0076 0x18ec2cf85b11082 0x139c01a405b89e6 0x3260f4867e814f) (w 0xfd443f82bf0aa9 0x8fa085c8470002 0x89c37e412f8e5e 0x4e2098c4c9098e)) (q (w 0x1d1411f413584c6 0x29e3a380a68273 0x104a0a2c4a90411 0xcf42c441518a42) (w 0x420d1c7d3043e 0x42034c06900ea 0x2b40a6407581e6 0x246048818102fe))) (q (q (w 0x1752056c30f0e69 0x145a06fc0df01d6 0x654075c49f0936 0x53612383b681e7) (w 0x10b44b18481032d 0xfb4117802b0b02 0xdc20bfc38b07e6 0x6062d585af0aae)) (q (w 0x60415d81b102fd 0x1aa0bfc0cf029a 0x88a035c42b096a 0x7409b41818856) (w 0x1c242c685dd0aae 0xb4444585a90b56 0x5342c485d10056 0x90c126401d819e)))) (q (q (q (w 0xac083858105d6 0x98c0b8877b045e 0xa6429387590ea6 0xe2c427814d0526) (w 0x65606784e3048a 0x40ca875502fd 0x5fe1f583ed07e6 0xa5429381350ea5)) (q (w 0x6c415b822f0526 0x17f42d882a70576 0x213a09ac4e30c06 0x1844ba814d02b2) (w 0x13843bb88310ea6 0xb4450285a70b56 0xfac09a81a30046 0x9141c583f307da))) (q (q (w 0xda030c5eb09c6 0x16bc2ee88310f7e 0xde06b85a90b56 0x157c1d0856b0121) (w 0xd7c216807f0c06 0xac33481590b0a 0x1134113823b045e 0x24614c875502ae)) (q (w 0x1efc26880230c25 0xaec2d685af054e 0x53442782990122 0x35e122838b061a) (w 0xaec15b82950121 0xfcc1f680d7006e 0xc3403086870eaa 0x5c2030c17f0002))))) (q (q (q (q (w 0x24601587e7096e 0x4d60c8864501d5 0x2460a685ef0121 0x536067800100d6) (w 0x162416880370121 0xe2c1f983ed0302 0xfb41f9814d0002 0x66a01bc061026a)) (q (w 0x1d54011860302d2 0x2a440d6884e8047 0x1ddc4208975037a 0x16242e882d10b4e) (w 0x9141f983ed140a 0x21427587510046 0x13943aa87250d0e 0x8e01b80010efa))) (q (q (w 0x1d4425781d10e49 0x16dc41882e8806f 0xe441e81b50bf6 0xffc1a7838b085e) (w 0x1d540ab83cb00d6 0xdc23b87250e22 0x210a01bc1ab0046 0xe2c01b842109fe)) (q (w 0x1ccc00181ab0e4a 0x6aa011c4e50046 0x139401186a3058a 0xde0868a068047) (w 0xe2c3fc4061848a 0x13ac3a8406b846e 0x4d601180810123 0x1d4a040c0810045)))) (q (q (w 0x8c38f84e100d6 0x25c2035c13509c6 0x1c1c3a68039071a 0xfb41f984e10ea6) (w 0x8dc035889d049e 0x4d4271802307d6 0x761c1801c8047 0x1d0a011c0810045)) (q (w 0x110c170403980a6 0x1ddc25082f080a7 0x2061a9858280d7 0xe92029c0530781) (w 0x16f4275875100d6 0x1d54274808f0eba 0x1df4272802302ae 0x47c4e50d0e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,136353737678968),(2,1013422626637553797),(3,163),(4,14631420108),(5,8560081975006121230376),(6,968343746994036789),(7,9445746396616157536401),(8,9798992004),(9,1117009819066105908),(10,1042377552306031876766913732630),(12,99143280947737883534860293),(14,2150175605558665681366781809565721),(15,712789),(16,25388807397082652425232390),(17,968339897092644917),(18,8597011484801921089576),(19,16711860310),(20,139649050722388),(21,32039854985043497655418929),(22,153936527040519),(23,337595835065110765121913570289422273519669),(24,14295834777),(25,36573917135932263017709573),(26,1148544363044741160),(27,4026941465),(28,126454374121568),(29,20804182023),(30,14295179351),(31,8120885333),(32,7674638256168252833927),(33,118207701516312),(34,70125556787483128968265780),(36,122060220457095),(37,70126183936239890450153512),(39,169328750534676),(40,520010942184143745670088409442779130085420),(41,1013432526470570197),(42,995413179688231008),(43,4685936918816468205648),(45,544993835873640488),(47,117111478337588),(48,4026966041),(50,9150598493086072537208),(51,9150287705672744869909),(52,80274080735272),(53,1860104852127670325),(54,84121834545192),(55,1860056471602651161),(56,110510113611816),(57,1121520014622687260),(58,959350843269857414),(59,3557007380),(60,84121834528808),(61,15237582618668124790806),(62,202331615248429),(63,84122371432488),(64,269902968640626434001976442908),(65,110510650499112),(66,110511187370024),(67,5838905373),(68,202317387866129),(69,963854438668599336),(71,7932807100407541899317),(72,136353871233126),(73,1697915340145205301),(74,62871743399174749788635270),(75,65969835572562788519445135619644628998),(76,6896712543703496560643748416135188),(78,614066621905435571060833452081),(80,684613669652955160),(81,175929981485081),(83,17114497145),(84,136903559790678),(85,572013783363952665),(86,9371900838335818244189),(87,74961592138833777457561672),(89,227057674805286),(90,139652339761278),(92,1540282755445891091),(94,1117010363855863893),(95,1396185711593791535),(96,29319661187924842210730009),(97,3791562296360821910171569459100299705394061321),(98,11073388584),(100,123159664394264),(102,140754199715880),(104,572013783833526319),(105,117658012811350),(107,2765506127368143167632009591337048426145972244),(108,1153042462564171933),(109,162734633459748),(110,13208332681420103868489),(111,9371653138708589232254),(112,828752501658509364),(114,8560118009300698333224),(115,117108525670534),(116,117107988783156),(117,25636626539),(118,9150553418602596302968),(120,6936804518167793008680),(121,14095010399200725442626),(122,117108257234996),(123,9371905340286177878069),(124,117661972291668),(125,4685936918815998025753),(126,8486511150048356261961),(127,574472188497092523602652307496),(128,1387141674136117293),(130,8560027915310200061991),(132,136903425769556),(133,106397278519729434342891549),(137,123709353599129),(140,1013427027301343385),(141,8302034753246343667857),(143,1153045211343241373),(145,16712015912),(146,8560118003803140194344),(148,3557007385),(149,69825901010985),(151,116556353404953),(152,111227079015748392039858284),(153,1261048029516038151),(156,123153423269913),(159,74959304463343812181368885),(160,136904835670056),(162,140202833838285),(164,123709353918621),(165,6491064351629503745803994167164934),(167,8302025743298712567953),(168,140202833322036),(169,3579091711206292111377),(170,74960817127884703157878837),(173,572023680243867714),(174,8121049175),(175,1148541615004549206),(176,126458200227942),(177,707149264204210309),(178,15638257704),(179,136899399237656),(180,15638011944),(181,97318524297256),(184,60479649685552),(185,128105521225768),(186,7933005276386017091636),(189,1148541614803312800),(190,101716705206312),(192,69825498579023),(193,1157542214907404340),(197,3800466180030908145689),(198,96218475716648),(199,4685896366076104933396),(201,127005338427432),(204,123155570753623),(206,69827109380137),(207,101715093651496),(208,463924093772177430),(210,136901613223976),(211,6789194543930004275240),(212,101715026550825),(213,136353871282296),(214,14647097636781151133702),(216,21475270701),(217,6789122479188201316392),(220,1261054628464893974),(223,10847144907794660253702),(224,56629748113433),(226,463910897149222919),(227,70126183868674899044253736),(228,117108257103924),(229,1008928926104912016),(231,123159731552352),(233,13909813375322787487782),(234,101165338501172),(235,84122572062760),(236,1445773687953285223),(237,136904231075936),(238,2621617),(244,123159664861280),(245,15101239492),(246,8301863579623105798196),(248,3579082721600297181204),(259,3579082725447514112020),(261,436896997510029337),(264,66527567560729),(265,7382859824),(266,128462463042712374295805999),(268,36573917189982056488345625),(269,8560284658432313163912),(272,76775608026058168688844940),(274,69826371018774),(276,21475221545),(282,572010484829167641),(288,97318457409577),(293,1878070867628875802),(295,116556286443604),(296,210015244525647),(297,69825901346857),(302,66526157971481),(303,103916265185332),(304,13208364209366475989071),(306,103366442385460),(309,103365100077108),(310,846777896022474804),(313,463918595072901145),(317,463924641044750361),(318,136901614051380),(324,123709689569481),(335,32038784983802034472189980),(337,103915527094324),(338,69827176489001),(339,3481969),(341,12684861492),(342,103915527094429),(343,56630687506439),(345,14295474323),(350,490934144717930540),(352,6912548889),(356,117661972496408),(357,207266465562646),(360,222122824515637),(362,391846156487041044),(366,12544339966208680501321),(370,8560244123285746647092),(375,423386198627786759),(376,1860104853671370855),(379,8117414155484079988869),(380,227054990180374),(381,2891817),(388,11806461201007570526230),(395,2951807853050911178760),(398,1144030862041358423),(399,1585320401457242185),(400,69826370830358),(410,140203572076757),(413,8302034749398522765457),(415,67627347927078),(418,1144031967324389497),(424,139647641436281),(427,136353804877944),(434,56630687637529),(435,1153058408099946548),(436,117661972529180),(437,136904298897596),(450,6510272585),(467,136904768757944),(482,69825498578969),(483,120960573808661),(486,66527366127657),(488,169330495365149),(491,66526963793993),(496,828752501926993972),(499,122608030015634),(510,120960574496820),(523,123709353566260),(530,436896997509898260),(544,1153058409375014964),(548,684603224292237336),(549,127003794268213),(564,6912622639),(577,572017632325910608),(587,900803494196871191),(590,69825901289525),(623,56494339993988603185526910993064755220),(645,262474118076930293647676858374),(659,140204444451004),(662,1787965337157812228),(665,1823994134176776196),(668,123709889871900),(671,3547445),(680,1585336894333083677),(685,3514649),(686,3547417),(696,1819630178432040989),(698,3252519),(700,3449129),(701,1771072099553237975048),(703,20892398829588),(704,1783483730447679532),(705,262472305979671133941301526556),(708,14942340130748496445506),(710,3416373),(713,96717976576180674074034180),(714,193520556802121),(719,3547447),(720,15089819494548301324294),(721,62871706577752443885592712),(728,3547457),(732,8560302670631463428232),(737,136904298897592),(740,463918595274252313),(750,3416405),(753,14698586308),(759,3557138452),(784,495449291499372592),(794,15101239444),(798,1040471),(799,1148541615004549255),(809,991292),(840,103909687730201),(841,572010484828905494),(848,8120967255),(860,1585320400316342301),(863,991249),(866,8191345273908451582099),(888,32038674249289998237212676),(892,21475270685),(898,3579082725450735714312),(902,123709756727450),(903,210015244525659),(905,1116972980930379896),(931,991273),(944,9150648027178038960181),(946,9408956494009484279928),(953,3383639),(955,3383607),(958,5704687641),(961,210015244730471),(962,14295900365),(965,8120606749),(967,1261055727976554521),(968,20804182038),(971,3383679),(974,8523538517),(986,572013784035156041),(991,3514721),(1001,193520556793941),(1003,6825997952935096811548),(1021,136902620463176),(1028,141302814974116),(1029,1013428127148482695),(1030,3383655),(1032,140202833780924),(1038,14295834772),(1040,1548409),(1041,9187433413538822389784),(1042,3375164),(1043,26391030841352),(1045,127557644656804),(1050,3137847),(1053,169328817643556),(1056,20804182054),(1059,193520556744781),(1064,2621481),(1065,3514697),(1081,20804059161),(1093,26389956968468),(1095,1261048031395127301),(1096,139652338819167),(1102,14765695177),(1104,53332488618032),(1121,9150598490336890331256),(1125,226506777952304),(1132,1035944471051493460),(1134,9150490359409638965264),(1136,69826371108912),(1146,1585336894333083733),(1148,436896998315434009),(1156,202326045212752),(1157,1062970470016762013),(1161,20804157465),(1175,210015244501051),(1183,210015244632123),(1184,9150292209824074612856),(1187,3547196),(1191,59485042142226403696183686003423232004),(1194,122408425186410819356295234),(1196,119688342092277903713206338),(1202,32988905996310),(1203,56628070391830),(1208,69826371133488),(1210,170431214927919),(1213,66526963810396),(1225,2150175605558665681361281499701254),(1230,210015244574814),(1242,8120606742),(1244,15101239429),(1252,8120885301),(1255,47834460495897),(1259,202317522083857),(1261,1153045214430617760),(1269,572013784035155993),(1271,8120606745),(1279,2621457),(1287,170428396429350),(1293,123314344715804304164331586),(1296,14295474329),(1297,9371914347487110922366),(1301,66526963794000),(1308,129757473112221),(1310,111225234093610052337893442),(1311,122060220211335),(1324,1720444884026662999),(1326,16711139430),(1335,17181671629),(1340,8523817047),(1341,17181548701),(1351,69827109306406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596662 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x237433481870b45 0x238414482270476 0x4d620e843f00ca 0x6140c780b7027d) (w 0x14076875d083a 0x8c3a4844500ca 0x5362728237011e 0x7bc0fa82410081)) (q (w 0x5e405883e71282 0x6140a6829302ee 0x10fc46183eb011e 0x8c3a48065011a) (w 0xaf4098404189ca 0x12bc068806b0c36 0x91424282950ea2 0x5f4023818f0bde))) (q (q (w 0x25405b822702e6 0x50c09e80a5013e 0x234110804100fe 0x110c20e81851186) (w 0x11143ae8347087e 0x1d24032800501da 0x106272808f0046 0x1e5c28c84ff0b05)) (q (w 0xaec47085a7096a 0xd1c02086690476 0x107422280650eba 0x1d240ab87110eaa) (w 0x242020c4e50046 0x1d7204ac4e50256 0x61404a809f82f6 0x8c2728749011e)))) (q (q (q (w 0x274465409587d6 0x11c257806b02da 0x443a883db027e 0x20ea023c4eb01da) (w 0x8cc2c6824b0de2 0x1e444b2820d0b2e 0xbdc0818293055a 0x51c023801702c6)) (q (w 0x230c1ce870d0d8a 0x11741be8755029e 0x20200bc007030a 0x267426683dd087a) (w 0x1e5c1538091095e 0x8ec15d85a70b5a 0x1c443aa80170cd2 0x10422e837d02ae))) (q (q (w 0x1d240c2809507d6 0x27c272808f0046 0x1d241f5808f030a 0x1a1a020c02309ca) (w 0x6ca023c6a30252 0x18d439940818312 0x2092047c0b701aa 0xa6c275875100d6)) (q (w 0x23c03b40958d46 0x13943a480410d46 0xe2c1e240238046 0x41c02c85928083) (w 0xe2c10381370266 0x1654301855d0b62 0x1d5438887490e4a 0xb42c940598046))))) (q (q (q (q (w 0x157402c80cb0176 0x1c942ca86030b62 0x8c3aa87110e92 0x115c3e9801c805b) (w 0x30c09b401d908e 0x157429f85dd0372 0x7430185f90b62 0xc340018733019e)) (q (w 0x1c443aa8023005a 0x1c92016c7490d0e 0x31c001805983e2 0x1d2434380230d46) (w 0xf1c3824077805a 0x1c941c5806300b2 0x1d2434380230832 0x1660018077005a))) (q (q (w 0x16439982fb0039 0x1a1c38887550046 0xa8a00ec02d0e92 0x1c485402d800e) (w 0x18e003811e80b3 0x11203bc00701b1 0x24243b04007800e 0x19a419d82b706fa)) (q (w 0x1ac2d3861b13fe 0x1d742758751095e 0x105439984e900a6 0x1df4343401d803a) (w 0x29ba00ec047003a 0x1160b482d90436 0x15a023c0950355 0xccc06b4057885e)))) (q (q (q (w 0x160404b81ad065a 0xadc4ba81bd052a 0x1c4412288410362 0x180c2cf85b10eaa) (w 0xe2c22b85f90bba 0x745108732811f 0x74011808f008e 0x1d243928751008e)) (q (w 0x23c11b88a0811f 0x1c943a480230716 0x25c4262802e811f 0x8c510873300ae) (w 0x1d742578047003a 0x23c3a884e90e92 0x47408b852c8047 0x5ac2528058805f))) (q (q (w 0x116404680a50262 0x1fc00b800f00ca 0x186c20a89d70cd2 0x8c0c284af00d6) (w 0x1c943a88047003a 0x4ac3ae400f8356 0x13a400780178ea2 0x250409a80ae801f)) (q (w 0x3c0c2830d02aa 0x12bc00e80470046 0x27fc33440578ea2 0x1ddc03285a70236) (w 0x40c0768271000a 0x9143ae841500ae 0x740238023001e 0x13ac274801709d2)))))) (q (q (q (q (q (w 0x13a4393400589ca 0x5e0ec82ba801f 0x1cfa00ec0830b71 0x1d7400280238c7a) (w 0x1cfc2258750808f 0x43c0d04057800a 0xc39280050e7e 0x16447c873280b3)) (q (w 0x1a1c002873f00ae 0x1cfc348881080af 0x1d240238687000a 0x273c399405780ae) (w 0x1a1c002873f00ae 0x1663ce873280af 0x1c92032c0e300e9 0x1439f806b870a))) (q (q (w 0x7c39940038006 0x1439f800300eb 0x1cfc04386a28007 0xd543b2407f800a) (w 0x11c290845f08c6 0x1fc0c2840f0232 0x1d402b80030e92 0x1a52001c0050e7e)) (q (w 0x11e34e86a50f6a 0x15e3da849700f5 0x1d2a03dc0c70849 0x112203fc71d01fa) (w 0x1401387b500f6 0x1401380470006 0x1e3a03dc00309c6 0x1c7c33c80570aa6)))) (q (q (q (w 0x9c023807b09c6 0x15e00184e3000a 0x1d4c39388910315 0x9c27180570d12) (w 0x9c03f8003000a 0x15e00184e3000a 0xc2718087008d 0x34c0cc800501a6)) (q (w 0x9a023c00500ae 0x15e0018005070a 0x11e02384e10005 0x21c0018005004d) (w 0x1fe27086a480f7 0x20e271869d13d6 0x1a6400f80310d2d 0xc041866d000a))) (q (q (w 0x1ec0028699008e 0x31c14d82d4808f 0x11c06487370d36 0x34c33e4047800a) (w 0x1a64055807e8107 0x1a5203fc4e30d3a 0x1f5c336807f113a 0x1a6400f853900e6)) (q (w 0x1e1431f407f86d2 0x4ac231845f0d4a 0x138c34e813b00ca 0x6a431a80730a46) (w 0xda4039853900fe 0xc0028699003e 0x14ca023c07b008e 0x1dcc16880b9111e))))) (q (q (q (q (w 0x180c2fb85b10aba 0xe2c21382ef08aa 0x1ce348852680cb 0x138408a86930ea5) (w 0x2884340407b89c6 0x1ee271874300f6 0x1ec4f580ab0e39 0x1dc0b5800a80ff)) (q (w 0xa4c03040778246 0x106402b87270a4e 0xc013804700fe 0x1cc3a54057800a) (w 0x11c20c807f00ae 0x15e0028003004e 0x50400f80291055 0x22030c4e113d6))) (q (q (w 0x12743a54009872a 0x1401384e100c2 0x9c03d80570006 0x15e0018047000a) (w 0x914138883514b1 0x12743444061895e 0x9c03d84e11442 0x15c039c003008e)) (q (w 0x13843a94057800a 0x138c3a6870700ca 0x19444e871e80cb 0x302032c41909c6) (w 0x22743fd407b85da 0x19403d841901f6 0xc0028027008e 0x17243a1406580ae)))) (q (q (q (w 0x227438e407b89c6 0x1064002802700f6 0x15c02380650006 0x2d202bc00500e6) (w 0x584030806589c2 0xc002802709c6 0xc00280270242 0x9c00f80570e56)) (q (w 0x1da02bc0050006 0x5241d1846d00d2 0x14244ed846314f6 0xdac031816f031a) (w 0xacc2918415113a 0x6a2030c63501ce 0x15c03085c3025a 0x2d2031c003008e))) (q (q (w 0x113401c84e1093a 0x18c02b804709c6 0x18e0028003004e 0x18d403080ef0351) (w 0x148c06640618b86 0x1a4095806480d3 0xe403180610592 0x138c0028057089a)) (q (w 0x27bc001c0470006 0x11e01d850a800b 0xa02bc03d0d31 0x16c00140619392) (w 0x1a6002868300c7 0x19f4274800d0d11 0x18403480050006 0x1ce275868080d3))))))) (q (q (q (q (q (q (w 0x1124002867d000a 0xfc0504005800a 0xc1e6806880ef 0x13a439c4005800a) (w 0x13a43a540698ea6 0x13a43ac407b8e6e 0xc7c2c4407f8e76 0x21e35c855112aa)) (q (w 0x23614c81010569 0x1cb201cc0390d39 0x2102047c71f103a 0xe6c0044047808e) (w 0x40ad80028013 0x25e000815a812b 0xa04ec15d0e75 0x134c130409f8f16))) (q (q (w 0x3ac28b80510a36 0x3e007871a80a3 0x28635284e90d31 0xe2052c0a70e69) (w 0x1cec03140af813e 0x184031c0af09d6 0xc23b86a1015f 0x2c403f805a8163)) (q (w 0x95a02dc00308ee 0x1409682550042 0x146c27588908043 0x8414a8047042e) (w 0x234137803b01d6 0x167c29f87970df2 0x26d431d862f0b62 0xec423b80af09e6)))) (q (q (q (w 0x16c2898003048a 0x2740ad80b48043 0x11dc05780a70002 0x8627580030042) (w 0x160400c802f1369 0x14fc39d8001052a 0x9144ba863910a6 0xc278863b0b3e)) (q (w 0x13c431d85b1056e 0xc0108069001e 0xa64329401980c2 0x198200cc0030032) (w 0x57c044845f0312 0x148419a8145094a 0x1cdc3a0800300aa 0x18dc1538019000a))) (q (q (w 0xc030800f09e2 0x18f400cc0050062 0x15639d8096808f 0x15c04a81130e6d) (w 0x6439d8005013e 0xd1200cc003008e 0xc0108019006a 0x1543a040478c7a)) (q (w 0x8400c8035008e 0x6b426f40558006 0x135427f80dd0b02 0x267449f805109a6) (w 0x402a84af0f06 0x203431885dd0e76 0x1e5c10a85b1011a 0x18dc39c82450c5e))))) (q (q (q (q (w 0xd43a0859f0076 0x18ec29f83d10042 0x11c394800309e6 0x3dc4a340198032) (w 0x13a4278863b000a 0x1c9a010c0030032 0x407940358062 0xc278862f0f2e)) (q (w 0xa023c0210077 0xf2c0238063001a 0x24a010c0210032 0x6427484f10eb2) (w 0x13a401d87350006 0x18a01dc0210032 0xc00c83cb001a 0x202c06f400d8076))) (q (q (w 0xc27484ed02aa 0x13a023c005030a 0xbc09f8581016e 0x1afc0d880330cd6) (w 0x9c40818047001e 0x1d642d8800109da 0x167c031824512ea 0x1cd41e880a1030a)) (q (w 0x13c431d853f0042 0xec03d800509d2 0xc00c83cb001a 0x13c431d85b110a2) (w 0x74c27b40038006 0x3634e8005836e 0x23c0db842f151d 0x6600180f50762)))) (q (q (q (w 0x8a407580870ae1 0x18e42d887970f7e 0x6427b863b0c5e 0x365108001001a) (w 0x6600180f503ad 0xfac00683d70069 0x3600184e907fa 0x343a5819d0e85)) (q (w 0x13a42758019082e 0x8dc00b400d8006 0x1d7427587510032 0x13940e480ed09d2) (w 0x22a006c00d0006 0xc006803d0e8e 0x34c018806a802f 0xa40c1826c8033))) (q (q (w 0x6413e836709c2 0x34c07a83b10c7a 0x18d40f440198006 0x5c00180f50032) (w 0x1c4193400d801a 0xb6c02f81690606 0x40c17840178006 0x12bc31782cb0033)) (q (w 0x13a434480730043 0x34277803d0cfa 0xbe1df826a8053 0x143a010c02109ed) (w 0x28a017c003005e 0x18bc2d8879701d6 0x28a018c4f70c76 0xf4018803380fe)))))) (q (q (q (q (q (w 0xa427b863b0b62 0xa400680428053 0x139439280410063 0xa40d58029002e) (w 0x89c109401789ca 0x31425284670016 0x642d340358006 0xbc14982b70642)) (q (w 0x13ac3a884af006a 0x14c51f80490eba 0x7ac27480e90e26 0x1d2431a89b9081a) (w 0xa406284e5002e 0x7043a840178006 0xa4009872509d6 0x13940018031002e))) (q (q (w 0x660148023002f 0x5c39f801300d5 0x52a011c0030052 0xabc17c85a70aa6) (w 0x139c08a875105da 0x54401686a3041a 0x1d7401187491022 0x1c9438887550032)) (q (w 0x1cfc00686870026 0x4e0018029002e 0xc5c0d7804d0249 0x20ac33c401984e6) (w 0x138406486890f6a 0x3140d281230b86 0x8e00184e30d02 0x138c340842704a5)))) (q (q (q (w 0x170c12f836a8053 0x8a017c0030c6a 0x32400680270052 0x59c00b8013005e) (w 0x20aa006c013001a 0x8e0018123018a 0x138c38f89eb0e39 0x115403785f68053)) (q (w 0x1d0a018c4270716 0x8c01480310156 0x5c013800d09c6 0x1992014c013005e) (w 0x178c004811502a6 0x1c7c16d848d000e 0xc271842701f6 0x8e402e857a8063))) (q (q (w 0x2408a81b70cc6 0xb6c24680070bc6 0x138c018871d0e86 0x3f2003c003005e) (w 0x138c01480070416 0xbc00b8027001a 0x8c3fd40078026 0x62004ca5d06ca)) (q (w 0x3140d281230716 0xc17681150b92 0x9c00680070012 0xbc0ed8013002e) (w 0x1c52e8013000e 0x22c33e40078026 0x1e40e340098006 0x56c344400d8022))))) (q (q (q (q (w 0x4e3438683014e 0xc0008007033e 0xf6c04d81ca802f 0x12c07281270652) (w 0x2140ba8045001a 0x31407084eb02d2 0xb413240198006 0xc0368125031a)) (q (w 0x4940c9802c8047 0x44006807901e2 0x8e00180e10046 0x10841fb82970055) (w 0x60451581710ca6 0x1a5c46c838b0906 0xa6000872f0e32 0x28f2016c10b0d29))) (q (q (w 0x944257878305ba 0x42c34e402f8716 0x16c4387802d005e 0x1e5c31885dd0c76) (w 0xa9c31c87bf0c5e 0x1e5c07584ef0c6e 0x1c01484ef0c5e 0x2b41eb402d8002)) (q (w 0x3e003802d001e 0x17dc0d381af0165 0xfd43108457044e 0x1a8c39284af0716) (w 0x3c3a887330eba 0x640118165004a 0x5c062800707c2 0xc22685250012)))) (q (q (q (w 0x5e0b28022801f 0x4c00484e9001d 0x1d1c007c001000e 0xa940db833e8027) (w 0x13ac3a88019895e 0x136c00d894e805b 0x20342bc826f01b6 0x16ac08e81170eee)) (q (w 0xaec4b388270b4e 0x6aa00dc1b7046e 0x4c39f800f005a 0x5940b48028801f) (w 0x1c00f802307c2 0xc74001819f018a 0x3c3a38007014e 0x1c03a800f00ee))) (q (q (w 0x1c097400f801e 0xa63ac80a28027 0x25642ba84af037d 0xa7c497893f141e) (w 0xbe001820107e6 0x115c21589930131 0x2fc088802f12f6 0x23d418482b70432)) (q (w 0x167c2d880eb0576 0x18c42ee863b0aba 0x18e43df862f0f2e 0x16c4053802909e6) (w 0x1c00984f30c76 0x4e00780010e8e 0x8ec0d788dd0015 0x434445857f044e)))))))) (q (q (q (q (q (q (w 0x2c05b826a8017 0xc0b480c50556 0x2a014c013001e 0x3140b4802900ce) (w 0x1c399800f025a 0x242005c0030026 0x7c39f830d0036 0x2c00387330002)) (q (w 0xf140d5400b8026 0x3c00587250716 0x1c399801f0e7e 0x2024132400b8026) (w 0x2d42138253018a 0x110427284e1004e 0x3e0018007091a 0x93c3da84e50e51))) (q (q (w 0x1c6408484ed000e 0x13b4003824f001e 0xc00388230cf6 0x1394041400f8016) (w 0x2c00784ed003e 0x49c0ea8010801f 0x27ac08440118006 0x3c27280070e52)) (q (w 0x8d401340138016 0x138400380b48037 0x3c27280130036 0x7c013400f8016) (w 0x139400781608027 0x2e00584e3000e 0xa7a007c0030555 0xc172401b8006)))) (q (q (q (w 0xa600181ec804f 0x312017c0030349 0xc0cf40318006 0xee00180e0806b) (w 0x3c2012c0030049 0x202c00640038006 0xc401a803b02d2 0x6bc0ee81a6801b)) (q (w 0x1ec0028748807b 0xd400b400589ca 0x1e7439b40178062 0x21cc0dd80148083) (w 0x2f43994015821a 0x16c401e80b2808b 0x1d0c012863b0c5e 0x1d2400b802309de))) (q (q (w 0x2c018803509ca 0x2c00281ce8047 0x2c33f80230796 0x1d22002c00b0272) (w 0x104005800509ca 0x1600580070e56 0x8ec33280110101 0xaec01880350076)) (q (w 0x18ec2d880210d02 0x8e275800509e2 0x11ec173801107b5 0x267428b841d09a6) (w 0x340214011895e 0x20343cb8010801b 0xa407680808023 0x4430d89d70cd2))))) (q (q (q (q (w 0xd4272803b0e4a 0x343a884af0062 0x1a1c00b84e50d0e 0x36002802309ca) (w 0x8401c825d0e59 0x46006800b000e 0xfe416680670775 0xac00e80ff0036)) (q (w 0x27fc15d86690466 0x165c3bb85dd0b4e 0x10f4489803708d2 0x267426b84ff083a) (w 0x1d54096893f0f06 0x5e257810d044a 0xaec43988dd0209 0x19442d8859f13fe))) (q (q (w 0x443998751002e 0xc4000800702d2 0x5e006800509ca 0x12942d08a1b098d) (w 0x55c0078a3909be 0x3c0a586a2801f 0x1774153855b0b4e 0x165c2cd859d0eee)) (q (w 0x244c21e827b038a 0x26742578755021a 0x13fc26a84d309ae 0x1ccc00580010f06) (w 0x5c3928751000e 0x34008800509ca 0xa9c03e8014801f 0x192c32685b10b3e)))) (q (q (q (w 0x1d54000800f0ca2 0x1c943a884af001a 0x13ac27280170022 0xb2007c747001b) (w 0x36007800d09ca 0x22007c00701f1 0x3c01f873b0422 0xe9a000c00d0002)) (q (w 0x1c643998169005e 0x4c1ab4009800e 0x1c0068044801f 0x3c00440118002) (w 0x3400280070002 0x93a002c7470003 0x1cfa004c0070032 0x3c00440138152))) (q (q (w 0x1c00680050002 0x48c01780268003 0xc3400380310022 0x1cfc3a380018002) (w 0x29e402c4005801a 0x4a002c007000a 0x1431e84ed0032 0x1cca000c00d0002)) (q (w 0x16c40194005814a 0x1cfc05387408013 0xd40408350801b 0x2084001400f8d12) (w 0xd43a0800f1446 0x400380a70d12 0x1ec279863b0012 0x1cfa001c0010016)))))) (q (q (w 0x7c00080030356 0xe0008007000a 0x192002c01f0009 0x4003800309ca) (w 0x40d587470007 0x140038001001a 0x1394002c0070002 0x2e16087528013)) (q (w 0x4003801f0e69 0x2400284ed0106 0x2a003c00509c2 0x1c00284e30002) (w 0x284e10006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h108 h114 h120 h122 h123 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u21 Z1078 21),(R Z2355 u62 62),Z3763⟩,⟨Z185,(R (R Z1441 u91 91) u96 96),(R (R Z2619 u52 52) u59 59),Z3933⟩,⟨Z507,Z1799,(R u57 Z3118 57),Z4084⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u56 Z2017 56),Z3521,(R (R (R u15 Z749 15) u16 16) u31 31)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1159 85),Z2385,Z3829⟩,⟨Z403,Z1532,(R u101 (R u85 Z2736 85) 101),Z3956⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z1865 u108 108),(R u126 Z3293 126),Z4108⟩,⟨(R Z906 u50 50),(R Z2058 u120 120),Z3591,(R Z906 u50 50)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1230 u96 96) u120 120),Z2411,Z3870⟩,⟨Z466,(R u37 (R u1 Z1666 1) 37),Z2858,Z4011⟩,⟨(R Z615 u108 108),(R u101 Z1895 101),Z3341,Z4132⟩,⟨Z968,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3651,Z968⟩⟩,⟨⟨Z160,Z1328,(R Z2486 u108 108),Z3908⟩,⟨Z488,(R u114 Z1755 114),(R u123 (R u121 Z3026 121) 123),Z4036⟩,⟨Z690,(R u37 Z1959 37),Z3449,Z690⟩,⟨Z1039,(R u37 Z2287 37),Z3715,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1109 85),(R u126 Z2361 126),Z3787⟩,⟨Z262,(R u21 Z1452 21),(R u114 Z2676 114),Z3939⟩,⟨Z516,Z1814,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4090⟩,⟨Z821,(R u56 Z2025 56),Z3540,Z821⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1187 32),(R u15 Z2389 15),Z3833⟩,⟨(R u1 Z408 1),(R u126 Z1544 126),(R u126 (R u114 Z2796 114) 126),Z3984⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1869 u108 108),Z3318,Z4114⟩,⟨(R u114 Z925 114),(R u57 Z2070 57),Z3615,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),Z2420,Z3882⟩,⟨Z472,(R u101 (R u65 Z1692 65) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4017⟩,⟨(R u15 Z621 15),(R u37 Z1906 37),Z3388,Z4138⟩,⟨Z989,(R (R Z2169 u108 108) u122 122),Z3656,Z989⟩⟩,⟨⟨Z173,(R (R Z1338 u89 89) u122 122),(R u114 Z2580 114),Z3915⟩,⟨Z495,Z1770,(R u123 (R u121 Z3037 121) 123),Z4040⟩,⟨Z698,(R u37 Z1969 37),Z3465,Z698⟩,⟨(R u21 Z1046 21),(R (R Z2325 u105 105) u125 125),Z3721,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1132 21),(R u126 Z2369 126),Z3813⟩,⟨Z300,(R u85 Z1481 85),(R u114 Z2689 114),Z3947⟩,⟨(R u27 Z520 27),Z1831,(R u126 (R Z3210 u122 122) 126),Z4097⟩,⟨(R u21 (R u1 Z842 1) 21),(R u56 Z2031 56),Z3569,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z88,(R u32 Z1196 32),Z2394,Z3859⟩,⟨(R u65 Z437 65),(R (R (R Z1600 u79 79) u91 91) u96 96),(R u56 Z2812 56),Z3994⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1876 37),Z3323,Z4119⟩,⟨(R u27 Z941 27),Z2117,Z3619,(R u27 Z941 27)⟩⟩,⟨⟨Z149,Z1305,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3886⟩,⟨Z476,Z1727,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4023⟩,⟨Z654,(R u37 Z1911 37),Z3417,Z4151⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3665,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z177,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3922⟩,⟨Z499,Z1775,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4045⟩,⟨Z715,(R u37 Z1974 37),Z3495,Z715⟩,⟨(R u85 Z1064 85),Z2336,Z3746,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1154 u31 31),(R u126 Z2374 126),Z3825⟩,⟨(R Z379 u16 16),(R u32 Z1511 32),(R u37 (R u21 Z2710 21) 37),Z3951⟩,⟨(R u15 Z525 15),(R (R Z1844 u44 44) u52 52),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4103⟩,⟨(R u85 (R u65 Z868 65) 85),Z2048,Z3575,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u56 Z1201 56),(R u15 Z2400 15),Z3863⟩,⟨Z460,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2823,Z4003⟩,⟨Z594,(R u101 Z1889 101),Z3333,Z4126⟩,⟨Z946,(R (R Z2141 u44 44) u58 58),Z3641,Z946⟩⟩,⟨⟨Z156,(R (R Z1312 u28 28) u58 58),Z2469,Z3904⟩,⟨Z480,(R u114 Z1750 114),(R u57 Z2926 57),Z4028⟩,⟨Z678,(R u101 Z1937 101),Z3436,Z4160⟩,⟨Z1033,(R Z2196 u59 59),Z3680,Z1033⟩⟩,⟨⟨Z181,Z1434,Z2613,Z3928⟩,⟨Z503,Z1788,(R u123 Z3083 123),Z4080⟩,⟨Z723,(R u101 Z1987 101),Z3510,Z723⟩,⟨(R u85 Z1069 85),Z2347,Z3759,(R u85 Z1069 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),Z2356,Z3764⟩,⟨Z186,(R (R Z1442 u91 91) u96 96),(R Z2620 u59 59),Z3934⟩,⟨Z512,Z1800,(R Z3129 u62 62),Z4085⟩,⟨Z814,(R u56 Z2019 56),Z3522,Z814⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),(R u15 Z2386 15),Z3830⟩,⟨Z404,(R u126 Z1533 126),(R u101 (R u85 Z2742 85) 101),Z3958⟩,⟨(R u27 Z532 27),(R Z1866 u108 108),(R u126 Z3302 126),Z4109⟩,⟨(R Z908 u50 50),(R Z2060 u120 120),Z3602,(R Z908 u50 50)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1232 u96 96) u120 120),Z2413,Z3875⟩,⟨Z469,(R u37 (R u1 Z1672 1) 37),(R u56 Z2869 56),Z4012⟩,⟨(R Z616 u108 108),(R u101 Z1898 101),Z3351,Z4134⟩,⟨Z969,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3652,Z969⟩⟩,⟨⟨Z161,Z1331,(R Z2487 u108 108),Z3909⟩,⟨Z489,(R u114 Z1758 114),(R u123 (R u121 Z3027 121) 123),Z4037⟩,⟨Z691,(R u37 Z1960 37),Z3458,Z691⟩,⟨Z1040,(R u37 Z2290 37),Z3716,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1111 85),Z2366,Z3789⟩,⟨Z284,(R u21 Z1456 21),(R u114 Z2677 114),Z3942⟩,⟨(R u15 Z517 15),Z1817,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4091⟩,⟨(R (R Z824 u79 79) u96 96),(R u56 Z2028 56),Z3563,(R (R Z824 u79 79) u96 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1189 56),Z2390,Z3835⟩,⟨(R u1 Z411 1),(R u126 Z1545 126),(R u126 (R u114 Z2797 114) 126),Z3989⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1870 u108 108),Z3319,Z4115⟩,⟨(R u114 Z929 114),(R u57 Z2074 57),Z3616,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1248 27) 57),Z2425,Z3883⟩,⟨Z473,(R u101 (R u65 Z1698 65) 101),(R u56 (R Z2882 u52 52) 56),Z4020⟩,⟨(R u15 Z622 15),(R u37 Z1907 37),Z3395,Z4140⟩,⟨(R (R Z1011 u28 28) u52 52),Z2170,Z3658,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z174,(R (R Z1339 u89 89) u122 122),(R u114 Z2583 114),Z3917⟩,⟨Z496,Z1771,(R u123 (R u121 Z3039 121) 123),Z4041⟩,⟨Z700,(R u37 Z1970 37),Z3467,Z700⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2329,Z3722,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1133 21),Z2370,Z3816⟩,⟨(R Z323 u5 5),Z1500,Z2693,Z3948⟩,⟨Z521,(R (R Z1839 u44 44) u52 52),Z3211,Z4098⟩,⟨(R u21 (R u1 Z847 1) 21),Z2042,Z3570,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u56 (R u32 Z1197 32) 56),(R u15 Z2395 15),Z3860⟩,⟨(R u65 Z443 65),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u56 Z2813 56),Z3996⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1879 37),Z3325,Z4121⟩,⟨Z943,Z2135,Z3620,Z943⟩⟩,⟨⟨Z150,(R Z1309 u28 28),(R (R Z2459 u16 16) u64 64),Z3899⟩,⟨Z477,(R Z1735 u50 50),(R u57 Z2923 57),Z4024⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1913 37),Z3432,Z4153⟩,⟨Z1020,(R (R Z2193 u44 44) u59 59),Z3666,Z1020⟩⟩,⟨⟨Z178,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3923⟩,⟨Z500,Z1782,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4047⟩,⟨Z719,Z1983,Z3500,Z719⟩,⟨(R u85 Z1065 85),Z2340,Z3747,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1156 85),(R u126 Z2375 126),Z3826⟩,⟨Z399,(R u32 Z1512 32),(R u37 (R u21 Z2716 21) 37),Z3952⟩,⟨(R u27 Z528 27),Z1845,(R (R (R Z3236 u31 31) u59 59) u64 64),Z4104⟩,⟨Z883,Z2050,Z3577,Z883⟩⟩,⟨⟨(R u1 Z102 1),(R u56 (R u32 Z1202 32) 56),(R u15 Z2401 15),Z3864⟩,⟨Z462,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2824,Z4004⟩,⟨Z603,(R u101 Z1890 101),Z3335,Z4127⟩,⟨(R u27 Z954 27),(R Z2142 u58 58),Z3644,(R u27 Z954 27)⟩⟩,⟨⟨Z157,(R (R Z1314 u28 28) u58 58),(R Z2482 u108 108),Z3905⟩,⟨Z481,(R u114 Z1752 114),(R u57 Z2927 57),Z4029⟩,⟨Z681,(R u101 Z1938 101),Z3437,Z4161⟩,⟨Z1036,(R (R Z2218 u105 105) u108 108),Z3707,Z1036⟩⟩,⟨⟨Z182,Z1435,(R (R Z2615 u52 52) u59 59),Z3929⟩,⟨Z504,Z1791,(R u123 Z3085 123),Z4081⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u101 Z1997 101),Z3512,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R u85 Z1073 85),(R Z2352 u62 62),Z3760,(R u85 Z1073 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1083 21),(R u126 Z2358 126),Z3774⟩,⟨Z187,(R (R Z1445 u91 91) u96 96),(R Z2643 u113 113),Z3935⟩,⟨(R u15 Z513 15),Z1801,(R u126 Z3199 126),Z4086⟩,⟨Z816,Z2022,Z3524,Z816⟩⟩,⟨⟨(R u1 Z45 1),Z1180,Z2387,Z3831⟩,⟨Z405,(R u126 Z1536 126),Z2753,Z3960⟩,⟨Z542,Z1867,(R (R Z3315 u96 96) u120 120),Z4111⟩,⟨Z923,(R Z2061 u120 120),Z3613,Z923⟩⟩,⟨⟨(R u65 Z118 65),(R u57 (R u27 Z1239 27) 57),Z2414,Z3880⟩,⟨Z470,(R u37 (R u1 Z1677 1) 37),(R u56 Z2875 56),Z4015⟩,⟨(R Z617 u108 108),(R u101 (R Z1904 u69 69) 101),Z3352,Z4135⟩,⟨Z972,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3653,Z972⟩⟩,⟨⟨Z162,(R (R Z1336 u89 89) u122 122),(R Z2511 u50 50),Z3911⟩,⟨Z491,Z1760,(R u123 (R u121 Z3028 121) 123),Z4038⟩,⟨(R Z694 u16 16),(R u37 Z1961 37),Z3460,(R Z694 u16 16)⟩,⟨Z1041,(R u101 Z2304 101),Z3718,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1129,(R u126 Z2367 126),Z3791⟩,⟨Z288,(R Z1470 u31 31),(R u114 Z2687 114),Z3943⟩,⟨(R u27 (R u15 Z518 15) 27),Z1818,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4092⟩,⟨(R (R Z827 u79 79) u96 96),Z2029,Z3564,(R (R Z827 u79 79) u96 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1190 32),(R u15 Z2391 15),Z3854⟩,⟨(R u1 Z417 1),(R u126 Z1546 126),Z2806,Z3991⟩,⟨Z565,(R u37 Z1873 37),Z3321,Z4117⟩,⟨Z930,(R u57 Z2076 57),Z3617,Z930⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1251 27) 57),Z2435,Z3884⟩,⟨Z474,Z1712,(R (R u56 Z2883 56) u64 64),Z4021⟩,⟨(R Z643 u5 5),(R u37 Z1908 37),Z3399,Z4148⟩,⟨(R (R Z1013 u28 28) u52 52),Z2181,Z3660,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z175,(R Z1340 u122 122),(R u114 Z2586 114),Z3918⟩,⟨Z497,Z1773,Z3052,Z4043⟩,⟨Z702,(R u37 Z1971 37),Z3488,Z702⟩,⟨(R u85 Z1061 85),Z2330,Z3724,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1141 21),(R u126 Z2371 126),Z3817⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 Z1501 32),(R Z2698 u120 120),Z3949⟩,⟨(R u27 Z522 27),(R (R Z1842 u44 44) u52 52),(R (R Z3232 u59 59) u64 64),Z4101⟩,⟨(R u21 (R u1 Z849 1) 21),Z2044,Z3572,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1199 32),(R u15 Z2398 15),Z3861⟩,⟨(R (R Z455 u89 89) u105 105),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u56 Z2814 56),Z3998⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1882 37),Z3327,Z4123⟩,⟨(R u27 Z944 27),(R (R Z2138 u44 44) u58 58),Z3632,(R u27 Z944 27)⟩⟩,⟨⟨Z151,(R (R Z1310 u28 28) u58 58),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3900⟩,⟨Z478,(R Z1737 u50 50),(R u57 Z2924 57),Z4025⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1932 101),Z3433,Z4156⟩,⟨Z1029,(R (R Z2194 u44 44) u59 59),Z3668,Z1029⟩⟩,⟨⟨Z179,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3926⟩,⟨Z501,Z1785,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4049⟩,⟨Z720,(R u101 Z1985 101),Z3501,Z720⟩,⟨(R u85 Z1066 85),Z2342,Z3756,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1157 85),Z2382,Z3827⟩,⟨Z400,(R u32 Z1514 32),(R u37 (R u21 Z2719 21) 37),Z3954⟩,⟨(R u27 (R u15 Z529 15) 27),Z1850,(R Z3261 u125 125),Z4105⟩,⟨Z894,Z2052,Z3578,Z894⟩⟩,⟨⟨(R u1 Z103 1),Z1214,(R u15 Z2402 15),Z3866⟩,⟨Z463,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2832,Z4007⟩,⟨(R Z613 u108 108),(R u101 Z1891 101),Z3337,Z4128⟩,⟨(R u27 Z956 27),(R (R Z2143 u44 44) u58 58),Z3645,(R u27 Z956 27)⟩⟩,⟨⟨Z158,Z1325,(R Z2483 u108 108),Z3906⟩,⟨Z484,Z1753,(R u57 Z2928 57),Z4031⟩,⟨Z688,Z1957,Z3439,Z4166⟩,⟨Z1037,(R u37 Z2278 37),Z3708,Z1037⟩⟩,⟨⟨Z183,Z1436,(R (R Z2616 u52 52) u59 59),Z3930⟩,⟨Z505,Z1796,(R (R Z3104 u108 108) u122 122),Z4082⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2011,Z3515,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2353 u62 62),Z3761,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1085 21),Z2359,Z3784⟩,⟨Z261,Z1447,(R u114 Z2675 114),Z3937⟩,⟨(R u27 Z515 27),Z1808,(R u126 Z3200 126),Z4089⟩,⟨Z818,(R u56 Z2023 56),Z3525,Z818⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2388,Z3832⟩,⟨Z406,Z1543,(R (R Z2778 u50 50) u62 62),Z3982⟩,⟨Z547,(R Z1868 u108 108),Z3317,Z4113⟩,⟨(R u114 Z924 114),(R u57 Z2067 57),Z3614,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),Z2416,Z3881⟩,⟨Z471,(R u37 (R u1 Z1678 1) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4016⟩,⟨Z618,Z1905,Z3385,Z4136⟩,⟨(R Z988 u91 91),(R (R Z2168 u105 105) u122 122),Z3654,(R Z988 u91 91)⟩⟩,⟨⟨Z164,(R (R Z1337 u89 89) u122 122),(R u114 Z2579 114),Z3913⟩,⟨Z492,Z1765,(R u123 (R u121 Z3036 121) 123),Z4039⟩,⟨(R Z697 u16 16),(R u37 Z1962 37),Z3463,(R Z697 u16 16)⟩,⟨(R u21 Z1044 21),(R u101 Z2317 101),Z3719,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1130 21),Z2368,Z3792⟩,⟨Z291,(R u85 Z1475 85),(R u114 Z2688 114),Z3944⟩,⟨(R u15 Z519 15),Z1822,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4094⟩,⟨(R u21 (R u1 Z836 1) 21),(R u56 Z2030 56),Z3568,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z87,(R u56 (R u32 Z1191 32) 56),(R u15 Z2392 15),Z3858⟩,⟨(R u65 Z434 65),(R Z1547 u96 96),(R u56 Z2811 56),Z3992⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 Z1875 37),Z3322,Z4118⟩,⟨Z936,(R u57 Z2080 57),Z3618,Z936⟩⟩,⟨⟨Z146,Z1288,(R (R Z2456 u44 44) u64 64),Z3885⟩,⟨Z475,Z1723,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4022⟩,⟨Z651,(R u37 Z1910 37),Z3412,Z4149⟩,⟨(R (R Z1014 u28 28) u52 52),Z2188,Z3661,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z176,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3921⟩,⟨Z498,Z1774,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4044⟩,⟨Z709,(R u37 Z1972 37),Z3491,Z709⟩,⟨(R u85 Z1062 85),Z2333,Z3742,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),(R u126 Z2372 126),Z3823⟩,⟨Z359,(R u32 Z1503 32),Z2700,Z3950⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R Z1843 u44 44) u52 52),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4102⟩,⟨(R u85 (R u65 Z862 65) 85),Z2046,Z3574,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u56 (R u32 Z1200 32) 56),Z2399,Z3862⟩,⟨Z459,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u56 Z2815 56),Z4000⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),Z3328,Z4124⟩,⟨(R u27 Z945 27),(R (R Z2140 u44 44) u58 58),Z3637,(R u27 Z945 27)⟩⟩,⟨⟨Z155,(R (R Z1311 u28 28) u58 58),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3901⟩,⟨Z479,Z1749,(R u57 Z2925 57),Z4027⟩,⟨Z671,(R u101 Z1933 101),Z3434,Z4157⟩,⟨Z1031,(R (R Z2195 u44 44) u59 59),Z3670,Z1031⟩⟩,⟨⟨Z180,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2594,Z3927⟩,⟨Z502,Z1787,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4079⟩,⟨Z721,(R u101 Z1986 101),Z3508,Z721⟩,⟨(R u85 Z1068 85),Z2344,Z3758,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1158 85),Z2383,Z3828⟩,⟨Z401,(R Z1525 u62 62),(R u37 (R u21 Z2720 21) 37),Z3955⟩,⟨(R u15 Z530 15),Z1851,(R u126 Z3291 126),Z4107⟩,⟨Z897,Z2055,Z3579,Z897⟩⟩,⟨⟨(R u1 Z104 1),Z1220,Z2409,Z3868⟩,⟨Z465,Z1659,(R Z2856 u120 120),Z4008⟩,⟨(R Z614 u108 108),(R u101 Z1894 101),Z3339,Z4130⟩,⟨Z959,Z2161,Z3649,Z959⟩⟩,⟨⟨Z159,Z1326,(R Z2484 u108 108),Z3907⟩,⟨Z486,(R u114 Z1754 114),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4033⟩,⟨Z689,Z1958,Z3447,Z689⟩,⟨Z1038,(R u37 Z2285 37),Z3713,Z1038⟩⟩,⟨⟨Z184,Z1440,(R (R Z2618 u52 52) u59 59),Z3931⟩,⟨Z506,Z1798,(R u57 Z3117 57),Z4083⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z2016,Z3519,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u21 Z1077 21),(R Z2354 u62 62),Z3762,(R u21 Z1077 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
