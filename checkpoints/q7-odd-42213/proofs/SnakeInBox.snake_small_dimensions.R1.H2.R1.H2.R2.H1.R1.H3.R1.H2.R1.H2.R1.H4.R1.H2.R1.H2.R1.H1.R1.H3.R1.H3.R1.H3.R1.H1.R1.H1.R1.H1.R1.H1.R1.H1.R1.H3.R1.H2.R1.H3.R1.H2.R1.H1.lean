import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2716364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080472116) (lf 57349) (lf 57349)) (lf 385069) (lf 745549) (lf 139104396091621)) (node (node (lf 86321394720901) (lf 131955757547606) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 16174948557) (lf 2056371)) (node (lf 954862087049461892) (lf 1548349) (lf 6107586587) (lf 3162411)) (node (lf 4362346513) (lf 869299194305052832) (lf 55531981545509) (lf 117657408552976))) (node (node (node (lf 2483101701) (lf 16912924726) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 1053962173398220994) (lf 69826572574799)) (node (node (lf 44533509529617) (lf 15435915366) (lf 44533509529617) (lf 44533509529617)) (lf 12282405043) (lf 14430150867) (lf 140754468946156)) (node (lf 118209782145171) (lf 106115557138605) (lf 12839366271999406604316) (lf 3178821)) (node (lf 105563922071696) (lf 55531042086981) (lf 1892455) (lf 117658213859356))) (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (lf 4228259887) (lf 1695823) (lf 62129856716849)) (node (lf 12013707411) (lf 99517749035156) (lf 117112082825364) (lf 141304157569248)) (node (lf 120409073885339) (lf 4362592311) (lf 69825364418639) (lf 3211601)) (node (lf 125906229469349) (lf 56630687883271) (lf 9076870068535266164902) (lf 15033172003))) (node (node (node (lf 13355901063) (lf 1032259) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 62128917192783) (lf 9445818464107209818288)) (node (lf 5704425477) (lf 1107986125593821334) (lf 8191327264458147414166) (lf 3293453)) (node (lf 6375612439) (lf 1581121) (lf 53332488618016) (lf 3211631)) (node (lf 100616656707719) (lf 15637995717) (lf 16175145129) (lf 15302197348)))) (node (node (node (node (lf 548871) (lf 12080627764) (lf 548871) (lf 548871)) (lf 876591) (lf 876623) (lf 139104396091565)) (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833297) (lf 132505178579089) (lf 1126035161941164210)) (node (lf 3691175955) (lf 35738221977645) (lf 14967070875) (lf 3309867)) (node (lf 4362346525) (lf 1153027620231053472) (lf 486445941139456036) (lf 15771762704))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 7315529805) (lf 69826438094895)) (node (node (lf 6493974569610265067656) (lf 15436071014) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388627) (lf 14430134419) (lf 140754468831420)) (node (lf 2214780949) (lf 139101174472877) (lf 53332690034775) (lf 3162439)) (node (lf 319523) (lf 11953940561512599404548) (lf 61029808365607) (lf 15771861020))) (node (node (node (lf 1543626759) (lf 15301640259) (lf 1543626759) (lf 1543626759)) (lf 7449468967) (lf 6375989319) (lf 508966138500743216)) (node (lf 14161207443) (lf 34638307680295) (lf 52232641372183) (lf 3187075)) (node (lf 981886983818403986) (lf 8523358271) (lf 123710025195735) (lf 3277139)) (node (lf 810742502202318980) (lf 14430101703) (lf 7047274597) (lf 1925155))) (node (node (node (lf 1140924423) (lf 125358553464916) (lf 1140924423) (lf 1140924423)) (lf 62125695688721) (lf 62127843418129) (lf 1007699)) (node (lf 46732801122309) (lf 4228358203) (lf 9076798001593970114710) (lf 3277083)) (node (lf 6375858199) (lf 35738289143856) (lf 1013431976446263456) (lf 3252619)) (node (lf 127005338427527) (lf 15637995657) (lf 876643) (lf 16107503728)))) (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 1679555) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 16913268832) (lf 113809185431687) (lf 113809185431687)) (lf 8855234388183685070992) (lf 132506252353681) (lf 2056315)) (node (lf 712727) (lf 11658630518499585654812) (lf 53332555817045) (lf 3309873)) (node (lf 4362346513) (lf 581699) (lf 130307497681061) (lf 10469269532))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 6241755149) (lf 132507191861423)) (node (node (lf 7674638256168252833928) (lf 2064619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 50583239802900) (lf 69827176546398)) (node (lf 2147663892) (lf 139100905971869) (lf 69825498701911) (lf 3342663)) (node (lf 55528894341157) (lf 15369674949) (lf 495453140528414758) (lf 1376291))) (node (node (node (lf 2582715319200744800263) (lf 876611) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 4058562945784431820814) (lf 14966989007) (lf 141303419363561)) (node (lf 1946329107) (lf 30239925518358) (lf 51682885550102) (lf 3260675)) (node (lf 51131384602653) (lf 4228309039) (lf 1843297) (lf 3277149)) (node (lf 56628540203047) (lf 14430036103) (lf 15638257893) (lf 12080971828))) (node (node (node (lf 9731907719) (lf 131955623329876) (lf 9731907719) (lf 9731907719)) (lf 62126769446929) (lf 12396716473473078771728) (lf 679987)) (node (lf 117110136283283) (lf 8254906427) (lf 15101272277) (lf 3227941)) (node (lf 423372451980951566) (lf 35738154827808) (lf 1153045214162190496) (lf 85771570872336)) (node (lf 97318121824421) (lf 14564237449) (lf 1925347) (lf 105565196386356)))) (node (node (node (node (lf 1597587) (lf 126456051843126) (lf 1597587) (lf 1597587)) (lf 128655344124076) (lf 1794255) (lf 1957999)) (node (node (lf 1187857) (lf 15772450916) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 5704933395) (lf 16980599003)) (node (lf 47832446984211) (lf 139101174472891) (lf 53332555767837) (lf 3178813)) (node (lf 106113677893777) (lf 1630403) (lf 1062977070778040484) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 16913006656) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 15906480325) (lf 1080995317913600174)) (node (node (lf 5570207763) (lf 16107159664) (lf 5570207763) (lf 5570207763)) (lf 32988905898004) (lf 119311307415701) (lf 141304224686305)) (node (lf 1269787) (lf 35738356244535) (lf 8523620447) (lf 3260747)) (node (lf 99517413531813) (lf 125908377182341) (lf 9076870068535266394310) (lf 548899))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 16040845519) (lf 141303419314353)) (node (lf 1946329093) (lf 135801968320663) (lf 135804653068487) (lf 3178761)) (node (lf 846764701413228692) (lf 106115691405495) (lf 53332622934096) (lf 3342691)) (node (lf 10847144907794593103878) (lf 127008023044231) (lf 15638257833) (lf 1597608))) (node (node (node (lf 11342520453) (lf 125358687682646) (lf 11342520453) (lf 11342520453)) (lf 132503030849705) (lf 132506252353743) (lf 2023635)) (node (lf 117110136283269) (lf 16845873339) (lf 6241869907) (lf 3211559)) (node (lf 6509830173) (lf 141300197744817) (lf 15504023779) (lf 100065222246416)) (node (lf 8560081976655523119240) (lf 1044953874094915720) (lf 62129722662957) (lf 117659824472116))))) (node (node (node (node (node (lf 155653) (lf 15772057652) (lf 155653) (lf 155653)) (lf 368675) (lf 876621) (lf 132507057823949)) (node (node (lf 95118293082253) (lf 16913186902) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 14027432081) (lf 1859795)) (node (lf 954862087519248516) (lf 35738222026805) (lf 4501428942933745877018) (lf 3195179)) (node (lf 6509830161) (lf 1153027620231151792) (lf 57731139018789) (lf 123154966773776))) (node (node (node (lf 4630585349) (lf 12214845494) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 1679437) (lf 69826572574767)) (node (node (lf 1771031555610981269512) (lf 15772467302) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12550840499) (lf 14698586323) (lf 1153060609606910140)) (node (lf 118209782145159) (lf 106115557138589) (lf 12839352759550854397980) (lf 3227973)) (node (lf 123156108116112) (lf 46734412128261) (lf 61029942616135) (lf 123155772080156))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 5436465223) (lf 508967238281003088)) (node (lf 14161191059) (lf 846776247694688404) (lf 118761551593620) (lf 141304157569216)) (node (lf 102265051635858) (lf 69823350956087) (lf 6376054863) (lf 3244369)) (node (lf 125905424130181) (lf 12027736550504854511682) (lf 9076870067985174806694) (lf 15301640227))) (node (node (node (lf 13356032135) (lf 1597566) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 53331750412305) (lf 9445818464106941382832)) (node (lf 5704687637) (lf 1107989974220062870) (lf 9076798002144061571222) (lf 3211535)) (node (lf 4228128783) (lf 35738356260913) (lf 123710025179297) (lf 3244399)) (node (lf 127005875314855) (lf 13356277897) (lf 1925227) (lf 15436415078)))) (node (node (node (node (lf 548883) (lf 105565330604086) (lf 548883) (lf 548883)) (lf 483363) (lf 745539) (lf 132507057627309)) (node (node (lf 918828892453707908) (lf 15033262176) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751733905) (lf 16175079633) (lf 16577781975)) (node (lf 5838659603) (lf 35738221977629) (lf 14698569883) (lf 3326251)) (node (lf 6509830173) (lf 1153027620096835744) (lf 468429893160960036) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 6241755205) (lf 110620845065368920025317422)) (node (node (lf 7674638247921714299016) (lf 16107044971) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 1744981) (lf 69827243663423)) (node (lf 1543675913) (lf 139101174472861) (lf 69825498701915) (lf 3211591)) (node (lf 417827) (lf 14295867589) (lf 56631493189671) (lf 131951865233436))) (node (node (node (lf 2617434119) (lf 15302418532) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 7449731143) (lf 132507192107241)) (node (lf 12013756563) (lf 34638307581975) (lf 51682885648454) (lf 3195139)) (node (lf 119859250946194) (lf 4228341815) (lf 123710025162959) (lf 3342675)) (node (lf 1026915284316102788) (lf 15503843527) (lf 7584161895) (lf 16107044899))) (node (node (node (lf 1140924421) (lf 126458065109076) (lf 1140924421) (lf 1140924421)) (lf 35737416605713) (lf 62128917192721) (lf 1007667)) (node (lf 83418980840616371454885892) (lf 4094124083) (lf 123709622509781) (lf 3293467)) (node (lf 279240770828025870) (lf 35738289143840) (lf 1153045214564909216) (lf 3187075)) (node (lf 127005875298439) (lf 14564335813) (lf 1007723) (lf 2064552)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 95667176464518) (lf 15033417824) (lf 95667176464518) (lf 95667176464518)) (lf 1466419) (lf 1728595) (lf 8523833435)) (node (lf 3691175943) (lf 11658617006051033448476) (lf 53332555816989) (lf 3326257)) (node (lf 6509830161) (lf 680003) (lf 130307766132901) (lf 11275567132))) (node (node (node (lf 11074117765) (lf 12885778496) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 3984911095072614285324) (lf 131407143362735)) (node (node (lf 1204243) (lf 1032299) (lf 1204243) (lf 1204243)) (lf 32988906012708) (lf 46734747664404) (lf 69827176546366)) (node (lf 1476558856) (lf 139100905906333) (lf 6510338135) (lf 3162443)) (node (lf 55528894275589) (lf 14295801989) (lf 468430992672604198) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 1925187) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 16040730831) (lf 141303419363505)) (node (lf 3556941843) (lf 34088551759894) (lf 119311441748119) (lf 3293443)) (node (lf 88521223397525) (lf 69823216672815) (lf 53332690051153) (lf 3293533)) (node (lf 56628540137479) (lf 15503777927) (lf 128108608659625) (lf 12215189558))) (node (node (node (lf 11342520455) (lf 16913170516) (lf 11342520455) (lf 11342520455)) (lf 11215908654132681342992) (lf 15101206735) (lf 67076786634802)) (node (lf 99516339626117) (lf 12819341499) (lf 123159866687700) (lf 3309861)) (node (lf 1318945) (lf 106115691421873) (lf 1859683) (lf 9663963152)) (node (lf 128104447402149) (lf 1044953874766020804) (lf 2056427) (lf 12080144436)))) (node (node (node (node (lf 106662426886276) (lf 12214689846) (lf 106662426886276) (lf 106662426886276)) (lf 1417261) (lf 1925327) (lf 69826572574823)) (node (node (lf 26939175854089) (lf 131956697071716) (lf 26939175854089) (lf 26939175854089)) (lf 3959873587) (lf 6107619411) (lf 16980598971)) (node (lf 5838659591) (lf 103916399665309) (lf 53332555702301) (lf 3277117)) (node (lf 123705863938193) (lf 1728707) (lf 1044961022799544484) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 12885934144) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 13758931085) (lf 1076488969238724782)) (node (node (lf 5570224147) (lf 2064510) (lf 5570224147) (lf 5570224147)) (lf 103915996881045) (lf 118761551708356) (lf 141304224686273)) (node (lf 10404369013426366930962) (lf 4362592315) (lf 69825364451415) (lf 3293515)) (node (lf 95119098552453) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 1597475))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 14966972559) (lf 9445818464107210014928)) (node (lf 3557007381) (lf 855784546461073558) (lf 122609976533143) (lf 3211529)) (node (lf 846764701413228684) (lf 106115691372719) (lf 436900847076114464) (lf 3178861)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 16175145189) (lf 14228455508))) (node (node (node (lf 11342585993) (lf 126458199326806) (lf 11342585993) (lf 11342585993)) (lf 106114751783057) (lf 123709085573265) (lf 2023603)) (node (lf 810733704834072708) (lf 12819325083) (lf 8255152219) (lf 3227943)) (node (lf 270353) (lf 141300197744801) (lf 1053968771944571074) (lf 9664225296)) (node (lf 1044928033423917192) (lf 1044953874766020744) (lf 13429734148749317144620) (lf 123157382692916))))) (node (node (node (node (node (lf 548869) (lf 131953475846196) (lf 548869) (lf 548869)) (lf 876589) (lf 647235) (lf 132507057823917)) (node (node (lf 112710479126669) (lf 14362329174) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 132506252353741) (lf 1859763)) (node (lf 1237015) (lf 35738222026781) (lf 14967070931) (lf 3244331)) (node (lf 6510092321) (lf 1153027620231151776) (lf 59930162274341) (lf 125353990062096))) (node (node (node (lf 2483134469) (lf 12885450816) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 5436448837) (lf 69826438291535)) (node (node (lf 2951623176328392572936) (lf 131956831289446) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12148170899) (lf 14295916691) (lf 140754468946108)) (node (lf 100065692762246) (lf 139101174472885) (lf 12839366271999003951132) (lf 3293509)) (node (lf 123158188531856) (lf 55531042021381) (lf 57731273252903) (lf 125354795368476))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 6376005711) (lf 508967238281003056)) (node (lf 10403111059) (lf 103366241058964) (lf 1761367) (lf 141303352131776)) (node (lf 119857237680274) (lf 4362592303) (lf 8523604055) (lf 3293521)) (node (lf 125906229502117) (lf 12027664488512300269574) (lf 1908841) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 117661971955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 62128917192781) (lf 9445818463007429755056)) (node (lf 46731190509573) (lf 9076653868811560468630) (lf 9076770979996205891734) (lf 3326223)) (node (lf 6375612431) (lf 35738356260897) (lf 141302345490593) (lf 3285391)) (node (lf 127004935774343) (lf 15638077639) (lf 893035) (lf 1376363)))) (node (node (node (node (lf 9518817198302440767492) (lf 12214362166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 1140973575) (lf 15772418144) (lf 1140973575) (lf 1140973575)) (lf 132504104607913) (lf 15101206673) (lf 16577781943)) (node (lf 188423) (lf 35738221912093) (lf 16846119067) (lf 3178801)) (node (lf 35736342732817) (lf 1597507) (lf 486444291670442020) (lf 16912613392))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 7315497029) (lf 132507192058063)) (node (node (lf 7674638256168252850316) (lf 16108052592) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 51132995510293) (lf 69827243532351)) (node (lf 2214764553) (lf 103915996946589) (lf 6510338139) (lf 3227975)) (node (lf 811043) (lf 15369609413) (lf 61029808136231) (lf 16912711708))) (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 7449862223) (lf 141303419363565)) (node (lf 7748434236364146507923) (lf 34088551858214) (lf 51682885648406) (lf 3227907)) (node (lf 1286173) (lf 69823216705591) (lf 123160269373646) (lf 3178845)) (node (lf 1026919682631049348) (lf 13893165191) (lf 7584161893) (lf 2064419))) (node (node (node (lf 1188959098322862084) (lf 14227955796) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 62126769446957) (lf 12396644407632502292496) (lf 811091)) (node (lf 99516339626131) (lf 8254890043) (lf 14564384981) (lf 3326235)) (node (lf 423355958903881742) (lf 292768064666468384) (lf 1153045214564843680) (lf 3219847)) (node (lf 819750800968704134) (lf 14027366537) (lf 1941739) (lf 1376382)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 1925325) (lf 9298240007368015970476)) (node (node (lf 113259362508934) (lf 126459138850916) (lf 113259362508934) (lf 113259362508934)) (lf 3691421747) (lf 5839167571) (lf 8523833403)) (node (lf 5838659591) (lf 106115557187765) (lf 51133398294557) (lf 3195187)) (node (lf 6510092321) (lf 811075) (lf 130307497435301) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 15772155968) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 14027432133) (lf 1080995317913796814)) (node (node (lf 1543675923) (lf 1925246) (lf 1543675923) (lf 1543675923)) (lf 32988906012692) (lf 50583239688212) (lf 69827176415294)) (node (lf 2147663880) (lf 9298010295745849426076) (lf 69825498701903) (lf 3195211)) (node (lf 10773132750418740527108) (lf 15369543813) (lf 495453140528185382) (lf 12214255651))) (node (node (node (lf 10134560903) (lf 1597547) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 14966972615) (lf 141303419347177)) (node (lf 5704425491) (lf 105015642841239) (lf 122610110881991) (lf 3326211)) (node (lf 103914654638235) (lf 8523341879) (lf 53332690051105) (lf 3342685)) (node (lf 10846928735012479320070) (lf 127008023109831) (lf 16175145191) (lf 12886278208))) (node (node (node (lf 92918464454789) (lf 14228111444) (lf 92918464454789) (lf 92918464454789)) (lf 11216124826914795126800) (lf 16174948559) (lf 2056439)) (node (lf 117108525670533) (lf 12685107379) (lf 1794139) (lf 3326245)) (node (lf 270365) (lf 106115691421857) (lf 6913040483) (lf 11275468816)) (node (lf 792726454291169416) (lf 972891882010476680) (lf 1941613) (lf 13087703092)))) (node (node (node (node (lf 1089541) (lf 15772074038) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 1794243) (lf 62129856897103)) (node (node (lf 26940249612297) (lf 16913301604) (lf 26940249612297) (lf 26940249612297)) (lf 3691405331) (lf 5839151123) (lf 1135045110511911098)) (node (lf 5838921751) (lf 139100906021045) (lf 51132995575837) (lf 3309885)) (node (lf 123708011454621) (lf 1859779) (lf 1062975421309026468) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 15906480269) (lf 1974385)) (node (lf 10134659219) (lf 103366241173668) (lf 118761551708308) (lf 141304224555201)) (node (lf 102814874558611) (lf 69823350956091) (lf 6376087639) (lf 3342667)) (node (lf 125905692598437) (lf 1630279) (lf 8781695141208057757862) (lf 14227767331))) (node (node (node (lf 11208351879) (lf 2064451) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 8781650092566125265038) (lf 9445818464107210014896)) (node (lf 5704491029) (lf 1107989974220161190) (lf 135804653068439) (lf 3293449)) (node (lf 846764701413179532) (lf 105565935583406) (lf 53332622934048) (lf 3309933)) (node (lf 96218610196615) (lf 14027382981) (lf 132506789388457) (lf 14362673238))) (node (node (node (lf 756683911430455428) (lf 14362173526) (lf 756683911430455428) (lf 756683911430455428)) (lf 132504104607919) (lf 132505178595473) (lf 2056419)) (node (lf 954848892909928580) (lf 16845889723) (lf 6241869851) (lf 3309863)) (node (lf 532513) (lf 106115557105825) (lf 1876069) (lf 13087408144)) (node (lf 1044931881915957384) (lf 1044953874766004360) (lf 13429734148749316948012) (lf 125356405981236))))) (node (node (node (node (node (lf 155655) (lf 16912908340) (lf 155655) (lf 155655)) (lf 483375) (lf 745551) (lf 139104396091597)) (node (node (lf 95118293049477) (lf 125359358771296) (lf 95118293049477) (lf 95118293049477)) (lf 132504104607917) (lf 123709085556881) (lf 1728691)) (node (lf 188435) (lf 33539064504349) (lf 16846151899) (lf 3260715)) (node (lf 2214830097) (lf 9445602264933595480224) (lf 486445941139456068) (lf 126453501706256))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 6241787981) (lf 69826438291503)) (node (node (lf 2951695242168969052168) (lf 16913317990) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12550856883) (lf 14698602707) (lf 139105000063164)) (node (lf 117657878806662) (lf 106115557073053) (lf 1826911) (lf 3342661)) (node (lf 303139) (lf 11953868503918561476612) (lf 61029808365639) (lf 126454307012636))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (lf 3154436111) (lf 7449747535) (lf 508967238012370992)) (node (lf 12013723795) (lf 1499191) (lf 52232641470535) (lf 3162371)) (node (lf 119859250954395) (lf 69823350956079) (lf 8523604047) (lf 3342673)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 62129454243941) (lf 876579))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 53331750395921) (lf 1007715)) (node (lf 46732801187861) (lf 1531963) (lf 9076798002144061472918) (lf 3277077)) (node (lf 6375858209) (lf 35738221944865) (lf 1153045214564909264) (lf 3309935)) (node (lf 127005875364007) (lf 14564253833) (lf 909419) (lf 1925288)))) (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 1695949) (lf 139104127590573)) (node (node (lf 9961593105863934074886) (lf 131956428636256) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030800529) (lf 16174948497) (lf 16577650871)) (node (lf 450583) (lf 33538661785629) (lf 1126021967331868826) (lf 3211569)) (node (lf 53330676293661) (lf 565315) (lf 486445941139210276) (lf 9664708624))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 7315628109) (lf 132507192058031)) (node (node (lf 7674638256168252850312) (lf 2064491) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 29140480991253) (lf 50583239802948) (lf 69826438225983)) (node (lf 17593662603272) (lf 139100905971885) (lf 53332690001999) (lf 3293511)) (node (lf 1351717) (lf 13758931077) (lf 495453140528414790) (lf 10470015004))) (node (node (node (lf 4765048839) (lf 15436636262) (lf 4765048839) (lf 4765048839)) (lf 7449468943) (lf 14027448519) (lf 132507192107185)) (node (lf 1220629) (lf 34088551858198) (lf 47834259308566) (lf 3252619)) (node (lf 51129505521685) (lf 8523341883) (lf 122610177982670) (lf 3244381)) (node (lf 1368103) (lf 15503909063) (lf 132506789404901) (lf 1032227))) (node (node (node (lf 92918464454791) (lf 15772319828) (lf 92918464454791) (lf 92918464454791)) (lf 62125695672337) (lf 12396716465226540220432) (lf 811059)) (node (lf 117108525670547) (lf 4228341811) (lf 15101272279) (lf 3178789)) (node (lf 423372451980984342) (lf 35738289045536) (lf 9445746397715736690848) (lf 3277179)) (node (lf 1035923583082487942) (lf 15638143173) (lf 1958123) (lf 100067638165556)))) (node (node (node (node (lf 1597575) (lf 125356540198966) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 1695939) (lf 9298226494919463764140)) (node (node (lf 113261375783055) (lf 15301697636) (lf 113261375783055) (lf 113261375783055)) (lf 3959857203) (lf 6107603027) (lf 13946306040904549089338)) (node (lf 5838921751) (lf 106115557187741) (lf 53332555767885) (lf 3227955)) (node (lf 53330676293649) (lf 1614019) (lf 1062977070778040516) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 131954281152576) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 15906513101) (lf 1080995317913796782)) (node (node (lf 3422724115) (lf 16913399920) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 117112149942421) (lf 69826371108926)) (node (lf 2147647496) (lf 1564735) (lf 6510338127) (lf 3244363)) (node (lf 10773348923200854310916) (lf 125908377247941) (lf 131407143526599) (lf 12885426211))) (node (node (node (lf 11208302727) (lf 1925315) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 16040714439) (lf 141303419347121)) (node (lf 46732801122323) (lf 105015642742935) (lf 122610110881943) (lf 3350935)) (node (lf 720662262378037388) (lf 8523341871) (lf 53332689952801) (lf 3318163)) (node (lf 10847144912193109418018) (lf 127007486173319) (lf 132506789404841) (lf 1376323))) (node (node (node (lf 9731907717) (lf 123159664394326) (lf 9731907717) (lf 9731907717)) (lf 106114751783081) (lf 14027448465) (lf 2023651)) (node (lf 117110136348821) (lf 12685107355) (lf 6376104027) (lf 3162407)) (node (lf 4362346525) (lf 106115691323553) (lf 106993846205060452603936802) (lf 98965710602256)) (node (lf 1044931881915957412) (lf 1044949476048404616) (lf 62129722662989) (lf 116560312827956)))) (node (node (node (node (lf 1409359877) (lf 131953610063926) (lf 1409359877) (lf 1409359877)) (lf 4094042157) (lf 1925339) (lf 62129856897071)) (node (node (lf 44533509398537) (lf 15301853284) (lf 44533509398537) (lf 44533509398537)) (lf 92484965266054652776169490) (lf 102157552558725185994768402) (lf 141304224653501)) (node (lf 47832446984199) (lf 139100906021021) (lf 12839366271999406669852) (lf 3350935)) (node (lf 123708011454609) (lf 1613893) (lf 1062977070777794724) (lf 116558702215196))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 1062963875027648652) (lf 62129856946257)) (node (lf 10403094675) (lf 103366241173652) (lf 972894631594852500) (lf 141303419248833)) (node (lf 120407060603027) (lf 35738356211759) (lf 8523604059) (lf 3178833)) (node (lf 99517145063557) (lf 56630687948871) (lf 9076843046387410583718) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 2064579) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 1712209) (lf 8892402629997261095088)) (node (lf 3556941829) (lf 1107989974220161174) (lf 9076798002144061571270) (lf 3326217)) (node (lf 4228128795) (lf 105015844192430) (lf 53332622835744) (lf 3342701)) (node (lf 127005338443943) (lf 14564253893) (lf 15638241449) (lf 15033761888))) (node (node (node (lf 9887797121271134789636) (lf 15772336214) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030849681) (lf 15101206733) (lf 2056403)) (node (lf 954862087519248530) (lf 9224227824150620029082) (lf 6376087635) (lf 3326247)) (node (lf 794657) (lf 141300197728417) (lf 59930162520101) (lf 116557896908816)) (node (lf 1044931881915941000) (lf 647245) (lf 13429720636300764741676) (lf 126455917625396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdaa34bc5eb0d2d 0x172c40f48bd8682 0x19ec17148bf9032 0xa8416f42db85b6) (w 0x3cc0df82c485c7 0x230e24a84cc9183 0x1342462c6690d69 0x38c15a48c78a66)) (q (w 0x4c2465c2951193 0x1bbc0db48cd81c6 0x233e00686c70d92 0x234633d86850b75) (w 0x1aca469c1170261 0x24405548d58c36 0x50a46bc4210116 0x52a46cc153017e))) (q (q (w 0x55e0ab815d05ee 0x1ad446dc66b059d 0x237e33884cc91bb 0x2386350867f0979) (w 0x474471c295059d 0x239e08e84ce91cb 0x125408e85450999 0x138433c84e691d3)) (q (w 0x139e2a583c909c3 0x23ae07c83b3097d 0x36c15a48ed8cfe 0x231e08888c691df) (w 0x201440386010ff9 0x23ce2ba85ae91e3 0x191a47ac4950995 0x18042cb48f78b96)))) (q (q (q (w 0x1a2c0f185be91f3 0x20c440588fb879e 0x16fa47ec82b0faa 0x176441848ff879e) (w 0x139247ec7d511fa 0x19a43584901879e 0x24161d584ba9207 0x862483c4950965)) (q (w 0x24260dc81c11132 0x221a485c3430d69 0x19ec15f490d8b92 0x24461408218921f) (w 0xb32489c295056d 0x130a123c24b048e 0xa341c5424b8756 0x245e19b836e922b))) (q (q (w 0x1aa248cc5f50d4d 0x1d5c39d491b8c02 0x2476106840d0e12 0xafa48fc1e105c1) (w 0x248e0788921854a 0x6a492c28d0705 0xcdc16f492787a2 0x24ae19286a49253)) (q (w 0x1c2e10686d70e15 0x1a92496c4a10979 0x1a6c10c492f8662 0x24ce30d86b69263) (w 0xfea49ac2a1057d 0x86221ac3f9086a 0x181c35449378452 0x24ee154801a9273))))) (q (q (q (q (w 0xb6a49ec331057d 0x1a1c260493f83b6 0x25060e083b10586 0x1a92493c399124d) (w 0x1a4c35a45658aca 0x19e434382e09287 0x251e34c850e928b 0x8324a4c6710965)) (q (w 0x7940fe47098e12 0x1afc331494b8bb2 0x253e21c865a929b 0x1a341e9893b05c1) (w 0x186435b493b83c6 0x254e33582b692a3 0x255614081b903fd 0x255e30482830cc9))) (q (q (w 0xb824acc8c50999 0xa8449e495b8d1e 0x178414681fc92bb 0x25861a182cc92bf) (w 0x132a4b1c3b10b35 0xd241b749658a66 0x1b324b4c18512cf 0x34382896b8ed2)) (q (w 0x166c119861492db 0x8cc0ff496f8b2e 0x8624b8c615045a 0x1cda4b9c31d065e) (w 0x25ae206800d12d6 0x1cda4bac2950565 0x199c2c449778ed2 0x25ee15082c092f3)))) (q (q (q (w 0x7fa4bec5310995 0x14e42af497f80ea 0x260e30685969303 0x16624c2c34306dd) (w 0x1a6c34449878c1a 0x19bc16642ab8556 0x262e14a82cc9313 0x263618f83330431)) (q (w 0x1b524c7c5390d69 0x19b42c346d58dae 0x3b449046d7895e 0x264615382189243) (w 0x262a4c9c0f312b9 0x39c25849958686 0xd641c249978a32 0x266e0ca855c9333))) (q (q (w 0x185c331822d0cb5 0x11ac2af499d8cb6 0x268606e8794933f 0x1b3636786cd0019) (w 0xe0a367c4950961 0x12c24d1c25904a6 0x4c24d2c2b70ce2 0x264416f49a7820a)) (q (w 0xa8415e499183ce 0x26ae17e86889353 0x244a4d6c1df0431 0x25b410649af81c6) (w 0x1c16382820c92db 0x10324d8c6670b0d 0xc5410c47378e6e 0xcb418d82189367)))))) (q (q (q (q (q (w 0xcb634082c28637 0xaaa4dac10f0261 0x252415b42ab8952 0x26e606e87aa936f) (w 0xada4ddc22f057d 0x43c46649bd81c6 0x268607189a0937f 0x25844e0c66b1215)) (q (w 0x270e0bf89be92c3 0x1e624e2c60f0b31 0x1ad24e3c1950316 0x1b1c00649c98cd6) (w 0x146425846c78d92 0x272e28c855c8d93 0x13424e6c18b0ab9 0x6ac4de49cf820a))) (q (q (w 0x43c16849d1834e 0x27560f187d493a7 0x4c24ebc2a705fd 0xd0416949d9819e) (w 0x277628c879693b7 0x22124efc29505a1 0xee42cd49e18a66 0x279606f813693c7)) (q (w 0x4c24f3c19902b9 0xa4c16f49e981a6 0xee426149eb820a 0x1f7429887ec93db) (w 0x1294154868893df 0x27564ea880a93e3 0x26ca4f9c4a109c5 0x14e42ae49b38642)))) (q (q (q (w 0x27de33484b293eb 0x1ad24fcc5f50c89 0x27f62a289fb8692 0x16ba4ffc66f0b11) (w 0x1e5a500c4cf0cda 0x2f407e4a0381ba 0x281e0bd8778940b 0xd72504c61b0d61)) (q (w 0x49a505c20f0422 0x137a506c011001e 0x152426f4a0f8a96 0x12a42724a11894e) (w 0x1392509c68f0242 0x26ca2b1c4e90ac6 0x86250ac3251162 0xaf218bc317064e))) (q (q (w 0xc9e10882a30396 0x285e030806305c1 0x247250cc4570c71 0x16ca50dc6250c4e) (w 0xd6c18b4a1d8cda 0x266250fc3890716 0xa1c13e8219062e 0x199c2d74999943e)) (q (w 0x288e23f85709443 0x15ba512c5f50d45 0x15aa513c4790a96 0xef42e14a298a92) (w 0x22ea516c6191457 0x28c64418a2f8a8a 0xafa519c10505c1 0xa1c10c4a358d02))))) (q (q (q (q (w 0xe141c5835906b6 0x28e60f382dc946f 0x1a9250eca1d099d 0xd6410c4a3b8d7a) (w 0x27ce27589f2947b 0x28fe016802f0589 0x21aa520c6010d45 0x24ba521c8710c36)) (q (w 0x95449b4a458d7a 0x291e02c85be926f 0xaf2524c5451185 0x1a141604a4b8d0a) (w 0x293e21b8570949b 0x29462ed848b0cc5 0x138236ac6d50019 0x9f44d94a538a92))) (q (q (w 0x295e0f582e094ab 0xe2c1c4835b1365 0xd76179835c94b3 0xb8252dc25b05b9) (w 0x297615082e304b2 0x297e33a869b0432 0x28e2530c5750b61 0x1a341714a398d1a)) (q (w 0xb8c52e835c94c7 0x29961e983fa86bb 0xb6a4ddc9bb0581 0x1912533c1cf066e) (w 0xcdc16e4a698c36 0x29b612982da94d7 0x16ca537c4910161 0xd7415f4a718aea)))) (q (q (q (w 0xec40e5435d8542 0x29d616084bf14e7 0x29de24585d507f5 0x17602b805d0151) (w 0x862054c05f05b9 0xcd253cc3290632 0x16e253dc20f0426 0x29b41c44a7d8af2)) (q (w 0x25dc3914a6d86b6 0x28da4bbc3a9081a 0x167252aca5914aa 0x1a722cec6a10cfa) (w 0x17bc31d469d8be6 0x18d62f786348c77 0x18da1edc39907b5 0xe742bd46378bde))) (q (q (w 0xeee1cb83ba8af7 0x18e2273c4ef09cd 0x17b430946398bde 0x18562f686148c27) (w 0x286230bc5ed0c2d 0x17942ff4a198bde 0x17f62f285fc8bff 0x7522fdc5e50bf5)) (q (w 0x6a40eb41d58352 0x7660d481d883af 0x127a14fc1ab053d 0xe3c1d4449f8726) (w 0xf161c883c48753 0xf1a1e1c3910785 0x69c0da43c78722 0xe9e1c783a6836b))))))) (q (q (q (q (q (q (w 0x15da315c5e70c55 0x69c0db45778bd2 0x252e039894a836f 0x26424edc11d13b5) (w 0x17b44b849918d1a 0x24ee1cc893a92e3 0x235a50dc5e71435 0x69c46748d7802e)) (q (w 0x1b4e369800c919f 0x32365c6cb0019 0x1c04106400d8da2 0x1c06381820c8da3) (w 0xa7a106c7070419 0x1c5414f47038e2e 0x1c1e399840c853f 0x103238ac7350819))) (q (q (w 0x1cec20647178e72 0x103639e840c8e67 0x127a39ac749093d 0x1d642bb449f8e96) (w 0x1a5e3b786968aef 0x1ca237bc76b0ded 0x1dac36847298ed6 0x1c1e3b587068da3)) (q (w 0x1c02365c76d0d95 0x1db414f47018eda 0x1c563b68714853f 0x1bea378c7690de1) (w 0x1da439146fb8ed2 0x1cb63b4872c8e47 0x32381c7690e05 0x1d94106400d8eca)))) (q (q (q (w 0x1c5e3b28716841b 0x1b8236ec7570db9 0x1d5c37546e18eae 0x1c963ab87248dd7) (w 0x1d12397c7570e5d 0x1d5c3a947398eae 0x1b4e3ab86d28e77 0x1b92399c7570e65)) (q (w 0x1c7c37a46e58e3e 0x1bb638f86ec8deb 0x1b7a37fc71f0dfd 0x1c7c38946df8e3e) (w 0x1c7e42b801a8e27 0x6a20bc4170035 0xe5c00d439b8736 0x1cf63dd801a872f))) (q (q (w 0x6a3a2c8550035 0xe6400d438d871a 0xe761ce801a8733 0x6a208c4110035) (w 0x1f6400d441d883a 0x1d2e425801a8e93 0x6a3a9c83f0035 0x217c00d4757904e)) (q (w 0x1d96431801a8eb3 0x6a3b4c85b0035 0x203c00d476b9086 0x1dbe427801a8edb) (w 0x6a3ddc8470035 0x1df400d47d98fea 0x6e3ce801a8efb 0x108200cc0190841))))) (q (q (q (q (w 0x5c21040138026 0x10860d68576802f 0x235a2bbc99105b5 0x19bc15b479d801e) (w 0x203e1a088e48feb 0x130c25283b30735 0xa5c4b64827897a 0xec41fe483f8532)) (q (w 0xb3a421c48b0bb6 0x16fa423c341023a 0x213e0f1884b8d1a 0x215630982370d49) (w 0x12f426184390cfe 0x8a40e6485791c2 0x7942ec894b03f6 0x217e1aa88e490b7))) (q (q (w 0xb02431c2950569 0x23860e088d7854a 0xfea4b6c34906d5 0x25b24c8c48b0bc2) (w 0x186c3ff4a598616 0x9c41b74a7f900a 0x2a0e0df82c09503 0x17343fe4a858542)) (q (w 0x173445c4a87900a 0x173440f4a89913e 0x173445b4a8b902e 0x17344384a8d913a) (w 0x17344524a8f90d2 0x7841cd4a918b92 0x21543504a93928a 0x2a560f185ba90ab)))) (q (q (q (w 0xe1413d82851479 0xd6c1c442858716 0xa1453c827b147b 0x2a661cf84c0952f) (w 0x1a3c091805d05c1 0x2a6e01b82bc80bb 0x25aa193c3270546 0x12d24b5c499092e)) (q (w 0x184a54ec51901ba 0x19d43524a9f8466 0x2a8e4a482b49543 0x1aa4352822d1261) (w 0xdc11981ca9263 0x1a9434082bd057e 0xc9c15f4aa58d52 0x19c05843278546))) (q (q (w 0x2aa608486cc954f 0x250a4bcc9790d65 0x11942064aab8a56 0x17dc3214aad88c2) (w 0x2ac633f84e4955f 0x1572559c9190c91 0x43c46e452d8a5a 0x179c32248dd86aa)) (q (w 0x1d742ff4ab58bca 0xcb4353475d8e66 0x2ade14e82ce865b 0x33c2594ab98212) (w 0x2af60b989a69577 0x157255fc511095d 0x2b0e2888ac18a56 0x4c2296c5110a59)))))) (q (q (q (q (q (w 0xb3a562c0d5020e 0x1a6c3524ac78ce2 0xc4c106871a9593 0x3600686e69597) (w 0x72a373c5131581 0x10ec04542298452 0xd5429c86b68877 0x3c407c838c9583)) (q (w 0x2b3e06886d2959b 0x15d4568c61b0b5d 0x5c00c875695a7 0x19ac1664ad58026) (w 0x4c00b876495af 0x1dc0584ad9916a 0x17d43214adb8102 0x2b7e232856095bb))) (q (q (w 0x1f0a570c34f0d69 0x2b8e0d381ad0b12 0x1d92554c1131551 0x43c1674ae58246) (w 0x2ba6360838a95cf 0x3dc575c4ed0979 0x2bbe17486b295db 0x1aca578c29b0ce5)) (q (w 0x12ba579c2410486 0x1ada57ac393071e 0x4da57bc2410486 0x1d6c2fe4af9819e) (w 0x2bca57dc5e50e0e 0x2b5e120823f15ae 0x199c2ba862b0d61 0x11bc383873e95fb)))) (q (q (q (w 0x1a2c1e784de95ff 0xe9c36a87269603 0x138a581c38f0052 0x1622582c4a109da) (w 0x1c0c3824b078bd2 0x96c4b94b0985de 0x4843ac4b0b8bde 0x8fc1694b0d8246)) (q (w 0x340754b0f8482 0x3ae02685b2801b 0x2c46121823f14c1 0x25aa589c5750b11) (w 0x2bd425884b50742 0x112422685ae962b 0xc9419187ac962f 0x2c6e19289349633))) (q (q (w 0x161a075c04b01d5 0xc944d44b1d8aea 0x101c200846e963f 0x202c35d881e88df) (w 0x10bc2c74b219042 0x3442914b238856 0x1c5c366875101aa 0x1aec4124b258e6e)) (q (w 0x2baa593c85d10b2 0x1a043524aeb8942 0x179c3584b298586 0x1a5435a4b2b8bd6) (w 0x1aec45c4b2d867a 0xb12597c8bb1076 0x10bc2c34b319632 0x2cd61e785b89667))))) (q (q (q (q (w 0x162259bc57501d5 0xc041b54b398ae6 0x2cf635283371677 0x14d42af84470d61) (w 0x2c1e2f28b06967f 0xe5a576c4a115d9 0x10942574b418076 0x128427689009687)) (q (w 0x2d1e34782e2968b 0x1ad25a4c0f90eb1 0x149c2704b4b866e 0x2b5641a8ad4969b) (w 0x1b5a5a7c1af0b1d 0x2d3236bc4250852 0x2c6449a4b4d877a 0x2d4e1a2836e96a3))) (q (q (w 0xe625aac6950d65 0x117c1fd4b578032 0x18bc0f385ba96b3 0x4c00b876a96b7) (w 0xe0a5aec87f0032 0x26ec53a4b5f86b6 0x29d647582a501e2 0x1a3c1e8812309c9)) (q (w 0x2d8e34d86a696c3 0x24d24e0c9c1059d 0x2c025b2c32301ee 0x1ac2580c4ed0942) (w 0x1b940474b678c32 0x2da61de84e08dcb 0x16fc2dc825b0431 0x1a94304867d0d36)))) (q (q (q (w 0x193c3514b6b8d52 0x2db61e783fa8c9f 0x1a6c3514b6f8baa 0x2dce222855c96e3) (w 0x17025bac5391175 0x5c5a04b778c5e 0x14d4295873296f3 0x14d4295873696f7)) (q (w 0x18b41e585c096fb 0x2afe24b8abe96ff 0x2b6645a801915b1 0x2e06143827d0431) (w 0x2e0e27486830b7d 0x2d5a5c2c3230589 0x1da25abc3c907a2 0x2e1e4568019002e))) (q (q (w 0xe625c4c4250b0d 0x12844754b8b81e2 0x2e3e1d783fc971b 0x2e4621a83bb07f1) (w 0x7b24e0c3431381 0x7b62df85b904b6 0x2e4e038848f07f5 0xfca2bdc5f10af5)) (q (w 0xfca5cac3fb0062 0x3c425f4b978776 0x2a6e54d82be9733 0x2e6e1e8812309c1) (w 0x2d4a5cec4530c71 0x6ac1684b9f84ca 0xdba5d0c10f0352 0x2bd441e4ba39622)))))))) (q (q (q (q (q (q (q (w 0x2e9e27f8672974b 0x2ea60878341059d 0xf1258bcb170abd 0x2dcc2b04bab809e) (w 0x2eb603381f896e7 0x2ebe19f81d10599 0x2aa45d8c1d305a1 0x2ece38487050da6)) (q (w 0x2ed622384430b5d 0x6bc1604b17962e 0x2e8e1a28ba2976f 0x157a5dcc26b06e1) (w 0x76c16e45378a6e 0x2ef611281b49777 0x2efe1d280e10969 0xb6a5e0c18f1395))) (q (q (w 0x11cc2b74bc3820a 0x2f1e22a83da978b 0x18045e4c6b90d41 0x2f3630086a09797) (w 0xc6453c8b811479 0x1a3452b4bcf946e 0x291e02b8a4694af 0x1fa25e8c6030cc9)) (q (w 0x2f3a5e9c7e10b9a 0x14cc4614bcf8d76 0x2f5e08e88c297ab 0x166a539c3b314e5) (w 0x1c841d44a4d949a 0x26ec0e54bd98d8e 0x172c3f44bdb8582 0x16625efc7e317bb)))) (q (q (q (w 0x97c52d4be18af2 0x2f8e25084e494b7 0x1d22539ca730985 0x7ba5f2c0f901e2) (w 0x5fc2ae4be780be 0x2f402f874897d3 0x1ac25f5c2df05ba 0x89457d4bed8c42)) (q (w 0x128425d4afb8b16 0x2fc629c87ec97df 0x13c45f9c3b10975 0x29ce2788a7297eb) (w 0x24da5fbc4eb1259 0x4445244bf986b2 0xb6c12981ee9493 0x2fe65fc89a897f7))) (q (q (w 0x2a5a5fec48b0cc9 0x171c2c44a97833e 0x122c2b74bff8aea 0x13fc2584c0189de) (w 0x1bac09d4c0389ee 0x26c135816b0e12 0x4d43bd882506de 0x1ee40b9819b033a)) (q (w 0xe44473409b8f36 0x38c2594c058726 0x2122603c38f0726 0x6bc2fa86010b1a) (w 0xe3c35d8b290d52 0x1e6c191885d072a 0x216425980cf01ba 0x301c3f9838f0726))))) (q (q (q (q (w 0x15ac35e885c9813 0x30361a188609817 0x303e25d80390979 0x43c608c17f0261) (w 0xafc1528b409827 0x36c0984c15858a 0x4c260cc18b182f 0x30542604c1b832a)) (q (w 0x3076259883c982b 0x217260fc183133d 0x12cc06e879b148a 0x2916286838f0726) (w 0x13ac610cc051081 0x20f456684bd1847 0x159a522c50b148a 0x3ea612c48b09de))) (q (q (w 0x12f425d80bf0072 0x43c60b4c278a16 0x302c0b9819d0f36 0x302e603883d1846) (w 0x308e07a83b30985 0x14245228c0b0fe5 0x3d425e4a45901a 0xd5429c816e9817)) (q (w 0x203409c8861021e 0x29144228c2982fe 0x2ea414d8aca948b 0xdac10f8267180e) (w 0x14641a0818506de 0x21443dc883d174a 0x30b647388409857 0x30be1c9839109da)))) (q (q (q (w 0x30bc6134c31897a 0x2fc566838d01ea 0x309e2858c2b1862 0xa5415a830b0f35) (w 0x2b341c687f301ea 0xdaa615c0cf017e 0x30363538301181a 0x7e2615cc2b1861)) (q (w 0x86403c81df04f2 0x1f5c09f8141071a 0x17240d7879b109a 0x161c2c685190b8a) (w 0x18043048849174a 0x30ac41e8c0d0bea 0x214c6138859030a 0x142c2868395071e))) (q (q (w 0xc0445e414190ba 0x143435c86a50b1b 0xe3c2e68586917b 0x43c0b54ba5872a) (w 0xb9c38086e3011e 0x2442887b9080a 0x704161408f8272 0x50c3f980bf0196)) (q (w 0x66c3cd814d0616 0x210424684ef0ad2 0x1f5c047877b180a 0xdac10f826704e2) (w 0x1634430834306de 0x30342fa8ba51092 0x22f442c85090a1a 0x23e42e8141108a)))))) (q (q (q (q (q (w 0x23a0a0c48d0ad1 0x2914412880d02fa 0x10161e585b8811f 0x2bc22c6c1c10589) (w 0x1b8e1ca839305da 0x29162a584730ad1 0xe32578c68b1669 0x1f5a606c0190026)) (q (w 0x39c15a4c27837e 0x30ce602880c81cf 0x1aa261ac2330391 0xcac3524c378656) (w 0x240634589009873 0x1f5a61dc5950981 0xc941624c3d8b1a 0x309e613838c987f))) (q (q (w 0xc9461380cb057d 0x31061d884be984f 0x309e42e8c27187d 0x309c0678acd1839) (w 0x2e5a60ec38f0726 0x13bc3038b97972a 0x1a92613cbfd0916 0x19ca61fc14705ee)) (q (w 0x310e1ca83930d22 0x16ba61fc295187e 0x3116426861b0b96 0x30bc09881051202) (w 0x1af459388450316 0xe443cd80db187e 0x21842508361072a 0x30144208c07107a)))) (q (q (q (w 0x2fc07a838c987f 0x20f42508c3f1862 0x21746028841180e 0x20340478c1d0fe6) (w 0x23be14a88ee983b 0x24f606580bf1279 0x20f461fc0dd0965 0x311e1c7839309d6)) (q (w 0xafa624c68b1889 0x32c05f814705ee 0x32e42e808f127a 0x1fcc49ec2951751) (w 0x3074412880d0196 0x312e2788c0e8197 0x312c626c4a11841 0xa8c0a54c4b871a))) (q (q (w 0x3743cd8331057e 0x301c3f984b3019e 0x312c41e838f0726 0x32c42e880d011e) (w 0x1b8c10f8aca811f 0x32e1b7836b15ae 0x301c54e88610686 0x6541c788510f72)) (q (w 0x2b3415f4c4b904a 0x20f46268c2a989f 0x209404788451896 0x1392047c80d183a) (w 0x2b9a60ec4e308aa 0x312e1aa8c2b852a 0x314626f806109c5 0x184a629c5090295))))) (q (q (q (q (w 0x6141b74c558872 0x3166300859898af 0x165a62dc4390d41 0x13b44824c5d8762) (w 0x14340a44c5f8942 0x14240a241498d36 0x318e14a867298c3 0x52a632c47507f9)) (q (w 0x52e00a869b0a1a 0x1af435282f70285 0xe3c1c984b28a1b 0xcac0a586a498cf) (w 0x524286414b8d7a 0x5120a4c14b002a 0x311442c414b802a 0x314445e868b10c2))) (q (q (w 0x31841ca8391188e 0x142c3cd8189002a 0x52e0a488250296 0x142e61984ef1081) (w 0x32a286cc29108a 0x32e1a188510f72 0x314245ecc0702fa 0x22f441e84a11892)) (q (w 0xe4435c886110b2 0x5344208845072a 0x19d433f8c50917b 0x311e0aa86a4988b) (w 0x143462288bd0ad6 0x21040a58149104a 0x23c61488451866 0xd040b7414b901a)))) (q (q (q (w 0x52c293810f02fa 0x23c09c8149104a 0x23e6148845101a 0xdaa09cca4f0d51) (w 0xc8c2c641498312 0x23e047885c8297 0x5be0ce832302b1 0xd04286c17d06d5)) (q (w 0x293e0ac8301117b 0x3743f9816f0f35 0xe4c2598c07019e 0x19920b7c83d071e) (w 0x1ae442e4c29851a 0x1664300885c9867 0x15c2624c7d70382 0x31862458c339866))) (q (q (w 0x26a634c3b10985 0x22f45cf83410dc6 0x1e6c0cd877b021e 0x5bc259882501ba) (w 0xe3c00588510726 0x5cc406808f0816 0x142c630800b8956 0x26c5fa883c8137)) (q (w 0x1f5a04dcc490d06 0x86204dc09b0bba 0xa0c13c86d105ce 0x9240da865f0dde) (w 0x16cc2fa82250c32 0x17842c585870b5e 0x2dbc42685c90fae 0x214c1c88c051082))))))) (q (q (q (q (q (q (w 0xe3c00288510f72 0x102e24582ad072a 0x2b34371c4a50979 0x1dec005883c8ef7) (w 0x30cc039877b871a 0x212420580310916 0x1f5c406850b0136 0x1cc03c877a8063)) (q (w 0xc43eb85e107fa 0xc6285848b1866 0x2dc204dc0171819 0x214c04d440b8c02) (w 0x1dee11c86148137 0x3744128a4f0f35 0xe4c00584b302de 0x12ac406808f071e))) (q (q (w 0x293e2bc859a82df 0xe3c1c98abb02dd 0xe445f78c2c82df 0x20f41d88abb8726) (w 0x5be285880d02de 0x251a5b8cc4d0979 0x2b4c4264c0d8a92 0x5c2a58b0110c2)) (q (w 0x3014420885d181a 0x2b3455d83ab096e 0x23c429839116e2 0x21242e6850b101a) (w 0xc6018885902de 0x33c0188c671079 0x1e6c198815882df 0x319c06e885d0016)))) (q (q (q (w 0x23c018883d02de 0xc635e892a8017 0x21820b7c34306d1 0x2c3f9880d1896) (w 0xc0462186a68017 0x1a8225bc29510c6 0xf3c2e0450b8cfe 0xd0c1674abb8d16)) (q (w 0x45c616c29516e3 0x122404280b09867 0x310e198891a8913 0x2182604c63d1811) (w 0xe3c0ca8a9d0196 0x301c0058845101a 0x32c60488248197 0x30260c589f48197))) (q (q (w 0x18c42e284750cc5 0x26c5c082190b0e 0x1a6c2fa86090c0e 0x1a9435488490d32) (w 0xe541c788531236 0x1994229865c9893 0x1fcc477879a989b 0x312418083250656)) (q (w 0x18f4406885d164e 0x2cec62748ef904a 0x20341a08ba90526 0x2c42288ef032a) (w 0x143a593c0cb107a 0x157c04d8527188a 0x10d41fd845f08ea 0x30bc1e885e100e6))))) (q (q (q (q (w 0x20340058845011e 0x654065883d0942 0x2c9c005884511de 0x23e4068c210fae) (w 0x1fcc14a8ba911dd 0x2fba047c80d011e 0x32e617809b8762 0x33c3cd83311879)) (q (w 0x301c2598a9d0fe6 0x21741c78393107a 0x2104065800b108a 0x157a065c80d180a) (w 0x1b4270846b0a4e 0x4c409b86dd020a 0x6d41e8818b0de6 0x30bc5768acd0f36))) (q (q (w 0x12cc25b883d0fe6 0x240028393019e 0x21045d285f90bea 0x21142c5885d180a) (w 0xe3c1ca880d0016 0x212404788590b9a 0x128461840058196 0x144068c051082)) (q (w 0x1e6c198832c8013 0x20f46038a9d0fe6 0x2e942fa80050012 0x21142c581af10ba) (w 0x17341c783950016 0x32c424808f10b2 0x26318865c800b 0xdaa005c5330ab9)))) (q (q (q (w 0xcdc172408f830a 0xcb625384e28197 0x1a0c2cd8c350b2d 0x203624583fc896f) (w 0x21261c9839112c9 0x246a477c1e303f5 0x1a3c17249658d72 0x2c9e0e785b295db)) (q (w 0xad25d2c1e305c1 0x5dc52c4ba98526 0xe541c88ad094b3 0xe4c08884ce95a3) (w 0x30be4208c218722 0x30ba2fec2250bf9 0x7044bd4c2f89da 0x144ae885c92f7))) (q (q (w 0x1e6c0678c070fe6 0xe4c1c784b301ba 0x7ea3cdcc2f107a 0xfd2617c5d900f2) (w 0x10e41dd4c3180ee 0xb4261ac3f3172a 0x643a94c3d91be 0x312643780170026)) (q (w 0xaf2627c2570c71 0x319e0e08c618546 0x7f2488c2771221 0xb72635c1df04f2) (w 0x12542674c6d8d1a 0x115c02c83da98df 0x2d12638c3f307fa 0xd4c48e4b458d16)))))) (q (q (q (q (q (w 0xec0e44c73869a 0x8be2cb822f18eb 0x75263bc3310f31 0x31e62d785b30492) (w 0x1aa263dc579109d 0x2d8a63ec32b0d76 0x1b525b1c219131a 0x303263fc0d701d2)) (q (w 0x11fc00b4c0d894e 0x237c1674c8188e6 0x2e1a642c1171907 0x305a5c3c8ad0026) (w 0xb40fa4c8782ea 0x20fc15a4c89806e 0x322e08884cc907f 0x174c63d4c8d892a))) (q (q (w 0x323e22183c698f7 0x32461a1853112b1 0x2562649c4930ce5 0x2eea64ac5450692) (w 0x186c2d84c9786b6 0x1f2c64dc7c51933 0x6a43d885d30bba 0x2a0a64ec5c5035a)) (q (w 0x48c48f4a8381f2 0x2e362768b8c923f 0x6b40d485d91935 0x17843e787cb0b8a) (w 0x15ec4d54c9b8f62 0x1f240dc81c10432 0xa8417982bc9357 0x6240338136993f)))) (q (q (q (w 0x26cc11587b703fe 0x26ac64f8219057a 0x1f2406180ed0f22 0xb8c52e80cf1936) (w 0x26ae15082e103c6 0x327c10c822b1535 0x1cf40df802d03fe 0x297417181e11356)) (q (w 0x326c15087c905c2 0x6fc01681fa9357 0x1edc64a87ce993f 0x7ec0fe82bb17f2) (w 0x1cf409180550f7e 0x326c3e482d7193e 0x4c25fcc0bd020a 0x2c7c3e64ca18312))) (q (q (w 0x3cc3c88ca10f6e 0xb7402f873d037e 0x26ac08280bd17f2 0x1f2a4d5c0cf0542) (w 0x1edc2e4828d1932 0x7f40e08c950f86 0x327c39e805503f6 0x6a408280bd05b2)) (q (w 0x1f143e78c9b035a 0x26ac34787bf0d1a 0x2fe60c9855e85b3 0x122c3b987c10a62) (w 0xa3432f845f091e 0x17d430c861b0f96 0x6b40d48ae30b62 0x7040d4c7c30b92))))) (q (q (q (q (w 0x1a3c3df87cf1936 0x1dce4d5868d0f8a 0x26cc3e1c35b127d 0xa843e48773057a) (w 0x9540fb42d985b2 0x2b8e0888c948ee7 0x1efc16c8c958f6e 0xb664d5868f0f9e)) (q (w 0x7da4d5cae30f9d 0x48412a873d037e 0x326c0ed8a5d05ba 0x3266150868f123e) (w 0xc6c09880dd0f21 0x2a0c0df87bd058a 0x414090873d02fa 0xa84347891f0f92))) (q (q (w 0xb644d587bf1932 0x327e16c8a848637 0x33417d89bb0431 0xb8c64f873d0952) (w 0x1a3c48f8c990636 0xa843e489ab0f7e 0x26cc15f42fb85b2 0x1edc16c82a10f92)) (q (w 0x6a43e7431b85f6 0x326463687bf0f8a 0x1edc18d835b03b6 0xa8416c897b05f6) (w 0x1cb43b141a99936 0x6a60d487b085b3 0x26d217dc9030999 0x7144e2431b82e6)))) (q (q (q (w 0x12842768c408e7b 0x6a45d087b48ec7 0x1ec618086a68353 0x1cd23dac5791669) (w 0x6e40fb47c98e2e 0x26ce12b88d09357 0x2dda59ac5271411 0x129453a4b7783be)) (q (w 0x2e8618a8c6694eb 0x2a620c3b10981 0xf4c2df400b82fe 0x6ec0ff4c9983ca) (w 0x327e0bf855e9937 0x7f2651c2a705b9 0x1eca652c1e30516 0x184a653c1a913a2))) (q (q (w 0x2b7a654c43d0472 0x6ac15b4adf8a2e 0x32ae0d487b3034e 0x19ca228c4510ae1) (w 0x6b40d5849b0d26 0x32b62138522835b 0x15c24cdc5311335 0x1af4657c48b09e2)) (q (w 0x32c63e68ca70f7a 0x184c3e28c9d0b71 0x186c33a867d087a 0x1aa411c83bd0c32) (w 0x57426882fb0d4a 0x33c06d87910656 0x1ecc65887cb1956 0x15143e686bd0352))))))))) (q (q (q (q (q (q (q (q (w 0x321c3c847c58222 0x1ecc08887c5033a 0x14c45f447918352 0x2b8c3db87910f82) (w 0x1cec6568c9e8f6f 0x82c10183110e3a 0x1ecc06d8531194e 0x19a44be42038352)) (q (w 0x1c1c105cb3f0886 0x157c65684270e9a 0x6b41598203032a 0x6ac2988cab01b6) (w 0x329c3e387b9034e 0x69e3db81a90f66 0x69c3e087911929 0x149c22f855e834f))) (q (q (w 0x69e0d387ce8357 0x1a142688a2d05f5 0x1a3416d82dd020a 0x15e447d41ad8a62) (w 0x1e464e887bc8407 0x1ede30384850cc9 0x1e423dcc32b1271 0x1ecc0d387bf09da)) (q (w 0x1ca439041a98352 0x329c49687bc8e43 0x6a40d387bf019e 0xe5421041a79956) (w 0xe5621e877a8353 0x1ee204dc4ed0135 0x13c442144218d76 0x1dee2e48a708e53)))) (q (q (q (w 0x29123c8c5c9166d 0x1a3c48f47b389de 0x1ef62eb8c6a8f73 0x80a3dfc5d716ed) (w 0x13c441342038ba6 0x1f162e38ad28f83 0x2e7a3e3c5c91625 0x3c42d47cb8302)) (q (w 0x1d762f2875c8f9b 0x309a3e7c6bd152d 0x4408148278d72 0x19dc2e040ff81fe) (w 0x1cc3e641038b7a 0x170621386d68b7b 0x1b5e1fc80391721 0x10323e6c1b9163d))) (q (q (w 0x2b3a421c5110a2e 0x30ea42dc1a701b2 0x1a943548b290cfe 0x247e00c8b7891f7) (w 0x3dc1988a35125d 0x1aa4654815c925b 0x28b60d982b693a3 0x1992522c1a717b1)) (q (w 0x24ba538c6090512 0x15ec344492f8d32 0x2b3e21c86a8952f 0x133a569c48d0ae1) (w 0x15b2589c49d0216 0xbac1664b778916 0x26242d842eb85d2 0x4ca4c4c2430482))))) (q (q (q (q (w 0xcbc3544b79822e 0x13c42b34b918c12 0x42c2664b9f8916 0x13c40ce857097b3) (w 0x2e2a613c6bf0916 0xa741684b8b81f2 0x14e44f04c3b8232 0x31ae35d88b093c3)) (q (w 0x4742a2835512b1 0x32762ba858a992b 0x329e0bc81830ee1 0x19b42c585fd0b0d) (w 0x4c00c877c8bfb 0x15aa654c789002e 0x924323445188a2 0x19a45f64cab847e))) (q (q (w 0x32c627584ba97db 0x13825dcc1911771 0x2472659c05500b2 0x162c2c4842d0bf2) (w 0xf3c5084cb5834e 0xecc6184cb78d16 0x1a4c29d86b09863 0x4442a282fa9973)) (q (w 0x44429e84cc9977 0x32fe46d86b2997b 0x1b54660c731078d 0x4d4098804701c2) (w 0x12ca661c1a7158a 0x1c5436580e10746 0x2ae402783c70e56 0x239c661816705a6)))) (q (q (q (w 0x44424a88c30a7a 0xa5c4644cc3834e 0x121c23d80129193 0x331e34184c0998b) (w 0x3326088817d0269 0x332e2af84270ab9 0x1b1a50dc1a71435 0x69c36546c7834e)) (q (w 0x25ae0d3896a8d97 0x1b3236ac1a70da9 0x69c36946cd834e 0x1c260d387088da7) (w 0x1c12385c1a70e15 0x69c3684705834e 0x1c060d387008da3 0x2c52106c1a70419))) (q (q (w 0x69c48e4b15834e 0x2c260d38b08923b 0x2c92565c1a71595 0x69c0064b25834e) (w 0x2c0e0d38b02801b 0x2eca554c1a71551 0x69c6394bb3834e 0x20fe0d3883e98e7)) (q (w 0x14320d3c1a718fd 0xec4658450d8692 0x18944524c7f8942 0x6c450d4ccd8c42) (w 0x1b4c37e81d8999f 0x205c2e4881899a3 0x335638b875099a7 0x17443da4cad995a)))))) (q (q (q (q (q (w 0x335e1a4808e8f6b 0x247266cc6d30e11 0x1332135caff04d6 0x174c2dd411b8236) (w 0x86266dc57903c6 0x1a0434d82e103b6 0x171c2d84cdd8cea 0x1b6266fc5750c36)) (q (w 0x233a36cc06d0d8e 0x1bec0ea4ce18042 0x5c3dd4ce38e0a 0x339644680190026) (w 0x339e30384810cb5 0x138a674c6d50819 0x33ae254868f0242 0x33b624586010cc9))) (q (q (w 0x33be0fe802f03ed 0x16ea678c6810d41 0x33ce342867b0bb2 0x33d611c823702b9) (w 0x4c267bc9ad0205 0x33ee0be8cf98222 0x1a2c0f283d90b7d 0x14bc294873699fb)) (q (w 0x2e963468ba499ff 0xecc261802d07e9 0x322e2a28c8a9a03 0x1a8a681c1e30b85) (w 0x336a682c5ed0be6 0x174462e4d078d1a 0x2a52684c5f10bda 0x17643f34a958d1a)))) (q (q (q (w 0x1cdc39683c69a17 0x17c42f68c5c9a1b 0x343e071813298bb 0xb7a5b4cb690b69) (w 0x34125f3c2dd17ce 0x344610a88b1142a 0x21bc43f80e3120d 0x36c3d44d13873e)) (q (w 0x64c2b04d15856a 0x11ac47b4d1788d6 0x32a413186bd19ca 0x105420f841b0516) (w 0x1f9c14688ad0c36 0x17cc3504415916a 0x1054458841b8bda 0x67c2b844159162))) (q (q (w 0x23de1de8102883f 0x1342654c1171879 0x1b546604d19822e 0x105468588a29983) (w 0xb941de89ce9a17 0x346e34685c3139f 0x239a68ec6a71161 0x45c68fc2d10ce2)) (q (w 0x78c1de881d1a43 0x21fc2dd85b9039e 0x348e2f785f115e2 0x1a3440e8c951169) (w 0x2bc443f87e71a46 0x228c2f785f11a16 0x31d42cb4415882a 0x4642664c758b32))))) (q (q (q (q (w 0xe405f83989a17 0x14c408b89c09a4b 0x349e0be89669383 0x1662694c44519d1) (w 0x85c10a88991212 0x2a5210ac5f10bda 0xb3210bc5f10bde 0x2b1c47349099392)) (q (w 0x12846584a95822e 0x32c62508c0e958f 0x138a695c17d06dd 0x17cc68e4945928a) (w 0x98c1b483010bda 0x20d41a48415106a 0x22d220ac8b5082a 0xa8416e4d1d8692))) (q (q (w 0x88c11385889a5b 0x172462e88989a5f 0xd401c81569a63 0x34ce126891c82af) (w 0x34d618183090e15 0xb9269bc6d50e61 0x34ee19b8d39820a 0x28761e0811f1439)) (q (w 0x6d60da86f10e09 0x2f0a69ec67b0579 0x6041b84bc3866e 0x350635c86a89a7f) (w 0xae26a1c18506e1 0xd2435b4d45835e 0x17e42fb891c9a8f 0xc041958d149a93)))) (q (q (q (w 0x352e2f0865c9a2b 0x26026a6c0d31765 0x341419587a90316 0x22d422f88b1111a) (w 0x10542f685ef0cc2 0x1982682c8ad106a 0x10542f685ef0916 0x354618082b49a9f)) (q (w 0x34164568d4f1a09 0x20d268cc5311a31 0x161a635c8ad18d6 0x1ac25dec58b177a) (w 0x34126a7c5350c4a 0x45c63c4c6b98d6 0x13262ba87910992 0x200c59287910429))) (q (q (w 0x214c2f180e301c2 0x33c575886f0a2e 0x2bc44518135026e 0x21ba682c5ef0be2) (w 0x1a3c1d48b050966 0x41463c881d0aea 0x4c41e280bb0212 0x1bec391872d0d9a)) (q (w 0x214c2f18b7d164a 0x21fc29a852709ee 0x2c7444c47238a62 0x10ac217886f18ba) (w 0x1ac03487230a2e 0x21fc57888a31a0a 0x1e2427b85350a62 0x117c24785610abe))))))) (q (q (q (q (q (q (w 0x17b42f785e10cbe 0x65445a84150be2 0x22b445886b9111a 0x69c4bb84b28e47) (w 0x200c28b884312d6 0x1724698821510de 0x1e2403580691146 0x178c2478d0515e2)) (q (w 0x171432f88530be2 0x21fc2f685ef082a 0x157c27b85350a62 0x171432f845f0ac2) (w 0x22d444681950e46 0x10542f685ef0d72 0x1f9c6a588b1115a 0x17b42f788ad18d6))) (q (q (w 0x38c55141a7882a 0x1e2619e8b548e47 0x17b42f983310d4d 0x11143108646915b) (w 0x1ea4456880298bb 0x34163858aac98d7 0x20d43d4832b0d4d 0x17b42f981950316)) (q (w 0x42c08a86d49a63 0x354e2ec82169a97 0x191c6aac61b1146 0x31aa6abc7e7034e) (w 0x228a6acc309061a 0x85e2e285cb042e 0x356e41a86bd0835 0x85e3f38217034d)))) (q (q (q (w 0x35764588d1d1ab5 0x22346ae8d2b1ab5 0x355435b4d2b9162 0x7626aac1a70fce) (w 0x207448488db0096 0x186c38086f91aaa 0x178c35a86b7165a 0x34740d3826704da)) (q (w 0x22346958d5b116a 0x176469148db9162 0x172c57888a29a3b 0x17be2f885ef0b8a) (w 0x32ea691cd530fcd 0x348c4518d2b8c36 0x34743f34d53834e 0x191c11086429aab))) (q (q (w 0x338c0ea86ff155a 0x16c42d78245009e 0x186c33386930d2a 0x1a3c6aa88a31412) (w 0x214c2f18d5310fe 0x69c46d8217058e 0x354e3d88370842f 0x2c9210bc2171169)) (q (w 0x4d424d8461003e 0x15742af8ccb0262 0x34c426884cd009e 0x69c42985e3187a) (w 0x236e08b88b111b6 0x2472698c0e11649 0xd5445a4d558a2e 0x22d210bc217103a))))) (q (q (q (q (w 0x207469188a31266 0x69c10b887f11b6 0x348e3d8836a91b7 0x24cc451868b1a39) (w 0x236c45a81a70fce 0x3746354217842e 0x151410b48db81c6 0xd9c3914c6b916a)) (q (w 0x109c217842b0c92 0x9b413387089a3b 0x1c1c3108c5d16aa 0x3474290874d0e76) (w 0x300c0d388530bc6 0x22b440188db042e 0x1d3645881890f52 0x18846ab84251239))) (q (q (w 0x35641b383030c46 0x19c433482b50d66 0x200c3a684b1096a 0x178c0c487a9115a) (w 0x85c60181a710a6 0x22c445a8d5d11b6 0x5d43d44367911a 0x20d435e838b0656)) (q (w 0x22c420a817306ce 0x35746914367911a 0x356c45885ed0be6 0xd9e44688b106ce) (w 0x35643108b15119d 0xad4359804b0056 0x200c16682cf137a 0x12d445686710cd2)))) (q (q (q (w 0x2ae43a687a90962 0x214c2f183430312 0x22c445a88db034e 0x1a8a20ac367103a) (w 0x344440182951a2a 0x17cc20a88350d7a 0x207444688b10bda 0xd9c40e89b506ce)) (q (w 0x1c7a1b3c8b111b6 0x10563478ceb18a2 0x20742f1c34306d5 0xc0441a817d082a) (w 0x128435386bd1962 0xd9c437841b09d6 0x17cc635887f116a 0x22c410b85270bda))) (q (q (w 0x14e445a4367911a 0x347a10bc367042e 0xd9e08b8047008a 0x165c40185ef1a25) (w 0x228c44c82151a12 0x85c2e285cb0b9a 0x1f9c0d385f10bda 0x85602786d4834f)) (q (w 0x103436f817b00d9 0x105638086f8842f 0xdaa20dc4270c91 0x10540ec45ed866e) (w 0xd1c19e8708882b 0x17c651088d48bdf 0x30da2f9c08902b9 0x3d44f6471f8d7a)))))) (q (q (q (q (q (w 0x1ea633385b08e9b 0x24723f3c61b1412 0x237c4234803888e 0x2f5240ec533023a) (w 0x74c50e4835823a 0x91412685b090a7 0x21fe22f83f490df 0x244a446c1cd03f1)) (q (w 0x11143234899835e 0x6445404445889a 0x22b618685ee9147 0x1c22458cd37191d) (w 0xf0426748b58446 0x12ba467cd4b0daa 0x19ca46ac3a11666 0x1d4429048db89f6))) (q (q (w 0x101c29047518e2e 0x148636f806c880f 0x31da4f6cae30fd9 0xdc07e4a1d864a) (w 0x210a599cb1b163e 0x14bc0988bd59a96 0x317624a84b10aaa 0x31ae19286bd1549)) (q (w 0x10ac1d28367042d 0x12cc4698b791806 0x125447384490962 0x274210bc1171186) (w 0x2dde0ce86bd16ee 0x31de35386910d61 0x224c45c86b91885 0x190c4554c43913e)))) (q (q (q (w 0x34461a186b29a13 0x1e944438b771139 0x34560118a449a27 0x4cc224802312ed) (w 0x8c09b4d1d899e 0x12cc2588c5d0aaa 0x300c68e4c5d892a 0x12c4259842b1186)) (q (w 0x2d0c2b04d1f892a 0x32fc2d682d29687 0x210c5a14d378686 0x15143f64b43881a) (w 0x22a26abc1111186 0x1c6a6acc2e10d1a 0x2dda6adc311041a 0x4c0444b778656))) (q (q (w 0x183434c8473091a 0x1a942b6815d0472 0x67435e871f0656 0x6c415c4089834e) (w 0x33ec3ea4d5d8612 0x175424583f29abf 0x18042ed86649ac3 0x25464a881029ac7)) (q (w 0x359619286bd0715 0x24ca6b3c44b1a19 0x210a533c7e714ce 0x69c52f4d698daa) (w 0x35ae0f585be94bf 0x19d43488b4b05bd 0xd641ad82189adb 0x2d3a6b7c1a705be))))) (q (q (q (q (w 0x2ca63548b290bea 0x22e462183310d72 0x19ca5a7c8930f5e 0x190a621c5eb0bd2) (w 0x2b826b8c4430896 0x188c35b4ae18d2a 0x5e60bc89ca9ae7 0x35d634a82e90d69)) (q (w 0x35de3cb832b1015 0x35e630085db0b3d 0x35ee19d83450e09 0x29121ffc3ff080d) (w 0x101e25884b30856 0x22ec4048b1b1045 0xc046a2859c9afb 0x2b626bfc6011236))) (q (q (w 0x1aec4164d818d32 0x10bc20d4d838d72 0x106e22284f70ea2 0x111641d86bd1125) (w 0x36163fd86b91009 0x2ada6c3c67d0b2d 0x183c0e441198232 0x8660d38218956f)) (q (w 0x15da3cec1a70f39 0x69c4c64577834e 0x25be0d3896e931b 0x267218bc1a7062d) (w 0x69c50f499d834e 0x29560d38a54943f 0x28da49bc1a7126d 0x69c53c4a37834e)))) (q (q (q (w 0x25ce0d3897294f3 0xa12009c1a70025 0x69c4984285834e 0x5e0d380169263) (w 0x2daa00cc1a70031 0x69c5c04b6b834e 0x2f3e0d38bce9703 0x2d5a4ccc1a71331)) (q (w 0x69c3e74b57834e 0x24460d389108f9f 0x2d8a640c1a71901 0x69c6624b63834e) (w 0x247e0d3891e998b 0x26b267bc1a719ed 0x69c66e49ad834e 0xb261648672834f))) (q (q (w 0x1f6252ac6bf14a9 0xcfc3844cdd8026 0x362e00c87589b13 0x11fc2398c810026) (w 0x6400b876e9b1b 0x233c2064d8f8026 0x12bc57a80d50742 0x330c24a8bbf0962)) (q (w 0x38c2584af5980a 0xc5a6c8c8091987 0x33c3674d9384ee 0x221c0a587a29b2b) (w 0x28520a5c0cf01ba 0x5c66e4d9783b6 0x38c4034cdd8032 0x366e29988909b33)))))))) (q (q (q (q (q (q (q (w 0x17740de86050b3d 0x2bd629e8af49b3b 0x33c3fd8b771341 0x3745bb87ae9b3f) (w 0x224c3678da1819e 0x22ec293857d0a66 0x1fec04489a09b47 0x369607180cf0ffa)) (q (w 0x3694192858d1a25 0x14cc25880cf01ba 0x355c45d8527092a 0x643a4458d9b46) (w 0x9dc4984d138026 0x35961928d651b47 0xe2c1c283591221 0x29e44888a3c9b4b))) (q (q (w 0x20ea51ecda50632 0x38c3f7458d8b1a 0x36a60758c789b4f 0x36ae36a8047099d) (w 0x65406a8d4b026a 0x177c5264dad892a 0x36be44e8a4d8382 0x3540888dab1991)) (q (w 0x8542674cc9892a 0xd0408e89db0232 0x20842a1853d081a 0x12bc01480050b1a) (w 0x36ba10ac6cf092a 0x12bc1d0839f019e 0x1b3c10a87eb092a 0xb0c342859a842b)))) (q (q (q (w 0x276e2e98a4e8d9f 0x362e00980171b15 0x36ae18183090e11 0x854410880f100d) (w 0x332420642158b1a 0x36be07187fa9993 0xe842a1853d1991 0x125425884af177e)) (q (w 0x229a29ec85d0b1a 0x25ea2c6c1cf0ef6 0x85429e889d1b2a 0x330c40342158fd6) (w 0x25ca10ac495042a 0x112457a453d847a 0x2bd624a882311ce 0x330e2ee86010b3d))) (q (q (w 0x70419885df0d9d 0x3741cf889f0f5e 0x2bd425884af019e 0x1b3e6ab8215092a) (w 0x33c06e895d0f5d 0x125436784b115eb 0x38c4024215842a 0x365607187fc8d9f)) (q (w 0x1a9c04180850c25 0x17845fe4db182ba 0x125410a8d909b67 0x4d41b38b24842b) (w 0x3846d64d9181c2 0x36d624a88e69b5b 0x13dc67d80e11991 0x5d40984cc9842a))))) (q (q (q (q (w 0xa3c2f081fc9b6f 0x36ee0e089da9b73 0x31ba6dec0cf19f5 0x364462e4dbf820a) (w 0x45c27b85550a2e 0x31726c8cdb50892 0x1a409a4dad9b5a 0x9e414182189b83)) (q (w 0x37162f081f91b87 0x85e10b81171a3d 0x36da6e3c111190d 0x7044d44dc98222) (w 0x37362ba8c789b97 0x69c0ce80bd1665 0x224c22280311aca 0x20246be87cd13c2))) (q (q (w 0x208c41d88bb0956 0x6741958da49afb 0x37466e487ae9b9f 0x317444984451b9e) (w 0x131441d8d7d01c6 0x208c45d88610fda 0x14bc6d68842888b 0x1d4421584b298bb)) (q (w 0x5344ae8543019e 0x218410a84f7092a 0x14f46e545439176 0x13242da889f03aa) (w 0x2e9436588a90df2 0x41408a810b0046 0x4c409b8449089a 0x3740c48cc90966)))) (q (q (q (w 0xa842a187af0a3a 0x208c45d87ed092a 0x854430844518ba 0x20240718cfa8993) (w 0x111622284c90a7b 0x1ebc06780891b41 0xa6c56544c981ba 0x9b45878847117a)) (q (w 0x2d3c264883b0c92 0x1d44404842f084e 0x33c25680dd01c6 0x45c4498449042e) (w 0x13dc2938d911b6a 0x111445d8861042a 0x157c033887e842b 0x5c00d442f826e))) (q (q (w 0x245a00dc0130032 0x1784331444584c6 0xef426544c98916 0x222463d888689ef) (w 0x211e53c83828a87 0x344a10ac2151919 0xd6410c487f802e 0x245e1508ba4917b)) (q (w 0x2d3e19f826706dd 0x17645d28685109d 0x332612281d898bb 0x85261dcc3b0232) (w 0x110c20642158a8a 0x157c5618ccb1a96 0xe44298812901c2 0x35f62fa85889a27)))))) (q (q (q (q (q (w 0x17644274d91835e 0x78c6364da18ede 0x359635e8d649b5b 0xa342f08c710991) (w 0x26840448d9e98e3 0x24aa6cfc7fb019e 0x323251ac325146a 0x1af46e74215842a)) (q (w 0x177c48881fe9b6b 0x22f26e7c1c11742 0x1cbc1e348bd86b6 0x38436a4dd38dfa) (w 0xe746d04dd581aa 0x22744ae87a49b43 0x376631186b29baf 0x376e4b9825503e9))) (q (q (w 0x23521b6cd2f06d9 0x70452748d58aea 0x31ec50c8cda949f 0x199c35a4cdb8d1a) (w 0x1ae423c856c9bbb 0x266635f89989bbf 0x378635f86b91071 0x361a6f1c6230c89)) (q (w 0x37965e685dd0c02 0x379e67781cd03ed 0x6da49dc93b18b9 0x37ae15a8de98446) (w 0x1ac2044c08916ed 0x8542f385eb0a8a 0x287a10ac2151166 0x16ea5bbcda51b26)))) (q (q (q (w 0x285c2df4d939432 0x37b64f08892942f 0xf26f7c39f07ed 0x3743d74395872a) (w 0x37ce06e87a29be3 0x33cc16d825f1431 0x31760f18c5d174a 0x12544618d130995)) (q (w 0x11fc1d783f499e7 0x37d664b8a149a27 0x376a6fbc42b0ea1 0x6e415e4ddb8576) (w 0x37d61508df49bf3 0x27126fdc3db07ed 0x1ec6dc4dfd837a 0x9e40ee81fc9b73))) (q (q (w 0x1ae424885709bff 0x380e29888c29c03 0x1662510c61b1441 0x862702c6010bba) (w 0x271410c4e078c1e 0x17641e986d69c13 0x319c5258e088daf 0x7ec0ff825312e6)) (q (w 0x319e0cc838084a7 0x16ea704c54f0acd 0x94a705c6b30c32 0x13c66042538382) (w 0x383e10e86449c1b 0x1efa708c66b0d65 0x862709c7bd07ce 0xafc16282a30372))))) (q (q (q (q (w 0x380e08b8e029c2b 0x187c70bc1d10b61 0x38663338cb48c3f 0x386e3ca832b0fe1) (w 0x191270ec0450db1 0x334270fc649088e 0x10443094e21808a 0x2dde0ce8b769c47)) (q (w 0x378a712c2af0b15 0x13dc1fc4e2784ce 0x38a630c810289ef 0x177c0e183b50b3d) (w 0x70c1da83951c57 0x38b60158aa2872b 0xed4717c6770b35 0x11247064e318386))) (q (q (w 0x125426788c305a2 0x38ce310891c9c1b 0x328a2c0c5810965 0x35ea651c91106f2) (w 0x12142b84d7b8d9a 0x38de24086649c6b 0x33a261acc3517f9 0x38a2674c3c1077e)) (q (w 0x97c16d4e29877a 0x38e60f18d0719b6 0xadc203802b0965 0xadc18481b69c77) (w 0x37dc2584e3d856a 0xe945ea4e3f8966 0x2f5624a84b30962 0x23ba217c3bd085d)))) (q (q (q (w 0xce46c448ef8bb2 0x2f2c33e8e049b13 0x390e1a489329c83 0x1a82718c5df1c61) (w 0x361e30683ad1b0e 0x356a722c0210571 0x39261748e478446 0xa3430488bd0705)) (q (w 0x4541e08a009c97 0x393e12a89309c9b 0x3946266810514cd 0x210a729c1111821) (w 0x2f41704e559baa 0x396618082b89caf 0x396e16e89a317cd 0x40a72ec4611649))) (q (q (w 0xeec1fb4e5f8c5a 0x398e30c8ac09cc3 0x2b54732c6990d49 0x1e544d086c89ccf) (w 0x39ae31686629cd3 0x1ad431186211c31 0x166a70ccae10d6e 0x166a55bc597156e)) (q (w 0x16fa736c3b5038e 0x9dc1c14e6f80be 0xeb4626891e9ce3 0x16642cb86991702) (w 0x198c24587de923f 0x35142cd4c4d8b8a 0xa9c6364e73873e 0x39de48881fc9ceb))))))) (q (q (q (q (q (q (w 0x2904205867d123d 0x20d4411491f8c02 0x223c2e688869cf3 0x39f60678b1a9cf7) (w 0x37f448889ad03ed 0x39fe2bc8ba10382 0x2d4072804d1161 0x12c44be88c30ab2)) (q (w 0x2d628c8531092a 0x3961da81c313b5 0x22c63f08ced0fbd 0x16fa676c69b13ad) (w 0x22f46364d939b26 0x3a0615081e30f9a 0x22f248fc5db123d 0x122c6b14e838f9a))) (q (q (w 0x28f455e893e9ac7 0x301c14c84069d0b 0x14446b386b09d0f 0x12c4335897d0746) (w 0x301c4838e3b080e 0xe4447a43a3892a 0x2e043178c4c880f 0x42c00e8a4491eb)) (q (w 0x230c55b842b022a 0x15e4483839f0962 0x1f443f087e301c6 0x8542e284950fae) (w 0x1cf445e8bea948b 0x1a3458d82a11cda 0x1f843f187d30af2 0x39fc545473d8b8a)))) (q (q (q (w 0x1f8a5f5c5c5117e 0x247c44f4c4d8b92 0x26bc6f488ca9acf 0x2a2473f88a89bd3) (w 0x38c6cf4e7f8b8a 0x244c2c189069b3f 0x318c4004e89842a 0x85c2f585e918c7)) (q (w 0x367c745c495180a 0x367e64685270a66 0x208c7258bfd1bd9 0x17346cf88b9051a) (w 0x323410a85c5098a 0x336a6f6cd571492 0x2a24454838304ee 0x22e2746c9251046))) (q (q (w 0x336c44f4e8f9ace 0x208c746835b1152 0x367c747863d0b96 0x355c52482151bda) (w 0x86434d892a9b3f 0x122c26489570c5e 0xa3445485331126 0x1fb410a85c51172)) (q (w 0x37b610a85c90b9a 0x39fe45c85cb1cfd 0x8546f687ed1ace 0x29266468a491b3e) (w 0x2f4c3f1899711e9 0x17242be87d10f26 0x323631784c891eb 0x20626b3c7ff0ff6))))) (q (q (q (q (w 0x379a6cfc815191a 0x394c6cf4de783b6 0x15f46f385c917ae 0x2a2a6f6c2150b8a) (w 0x15f46f38ded17ae 0x359a6f6c2150b8a 0x8542e48d9f1d12 0x3a245454d678a62)) (q (w 0x379c6f68d67100a 0x15f42e688f51222 0x268410a85c5092a 0x22c65c088b091eb) (w 0x1f8c48385791ce5 0x265c45887e90b96 0x12543e887e10f26 0x205a458c2150b8a))) (q (q (w 0xe7c6f24d679bce 0x359c4d08d9f920e 0x151410a85c517ae 0xe7c6a289da9bdb) (w 0x85445f89071ce7 0x3a1645e8e849d1b 0x359c7428e8d0fdd 0x151410a85c517ae)) (q (w 0x23d445889111bda 0xc64194830114f2 0xc66192832b1342 0xc0419288cb1011) (w 0x1fb474288229163 0x26841948a791162 0x292418c83250656 0x172c2988a448633)))) (q (q (q (w 0x2f4c3f487df0afa 0x1b3c72948b1842a 0x23d610a85cd111e 0x3a2c5eb85311b5d) (w 0xe6415482dc948b 0x1a340f1835b07a6 0x1ffc0728cdb18f6 0x36546d38a498b96)) (q (w 0x20526b3c0e30d9e 0x1ac42d183a30a86 0x42c1de8e3b0cd6 0x230c2658b2b022a) (w 0xe8e6038215092a 0x172c0828c5d1111 0x2054447888b1a3a 0x10ac1d185310a76))) (q (q (w 0x125460389070962 0x2924402453b842a 0x359c29d8a870fde 0x23d452288b1042a) (w 0x14ee18c86bd0d76 0x3a042988bd71641 0x17345488bd3111e 0x1af435d82150afa)) (q (w 0x85a2a1c53b0632 0x14c43ef888b0296 0x1cf20a5cbd7180a 0x225239ec7e90b96) (w 0x3a04458c89b0b96 0x52c39e8beb1b96 0x1aec10a853b0a86 0x347a0a5c3190d7a)))))) (q (q (q (q (q (w 0x3a2c4118c5d020a 0x39fc454880901c6 0x22cc43085cb0b9a 0x1aec10a8b2f0fda) (w 0xc940a543198632 0x2e020a5c3190a76 0x38c74443198816 0xa4c69d89c88817)) (q (w 0x241c2c189bd1186 0x14ee07182150a62 0x24e45b583cb1ccd 0x52c34682150b8a) (w 0x202c10a85c91062 0x397a205c14b0816 0x102c3f845438796 0x367c417440b8296))) (q (q (w 0x1fc407187d50816 0xaa469c440b8296 0xf4c1cc825f1a3e 0x341c66d80e50d1a) (w 0x20c440589d518f6 0x17342e5882f1d16 0x2094071840b106e 0x8543ea87f11066)) (q (w 0x143c56a440b8296 0x86435082f70c0e 0x213c3df867d0d06 0x133c46183bd0a4e) (w 0x20b424589570222 0x275434685430a76 0x20dc41888cb1016 0x171424a85cd0b92)))) (q (q (q (w 0xc0410a87d50fe2 0x20c22a1c14b0816 0x20dc2e589071ce6 0x150c41780e31b3e) (w 0x52c10a87d50fe2 0x260a205c40b0602 0x102c41d4543875a 0x11d4735440b8296)) (q (w 0x120430386648b07 0x1a6c6e1858315aa 0x172441886a50d32 0x52c10a85c50faa) (w 0x132405a882c8b07 0x25cc50e862f04f2 0x1f5420588250b06 0x52c10a85c91062))) (q (q (w 0x37122c1c14b1076 0x19743328b0b07da 0x29044b9831d04f2 0x70466185990cfa) (w 0x160c41786010faa 0x102c0a582150b8a 0x26b431985ba87db 0x1a6434d8ad50432)) (q (w 0x261c4e286a50cea 0x28722c1c5790382 0x293c1cf8583187e 0x172c3ea882f1062) (w 0x102c1f688370b9a 0x52c10a85c5092a 0x2754346853a87db 0x17244188bd71016))))) (q (q (q (q (w 0x2cbc6c18531042a 0xfb410a85cd106e 0x69a205c14b0fe2 0xe8a0d3c67d1bfa) (w 0x1ae43f880e3148a 0x2cbc6c185310816 0x52c3ea83ed0c7a 0xaa46df82e48747)) (q (w 0xef41e9825f0eae 0x31ec6838cdb0d1a 0x394474880b13aa 0x20dc3ea85cb1062) (w 0x20bc1d1883b042a 0x1b5a1d1c14b0816 0x2a6c05e875700e6 0x202c1508935122e))) (q (q (w 0x13142558bd709e6 0x20bc2e488310faa 0x2d450e440b842a 0x209441785c90816) (w 0x14c435c83a3042a 0xfb431e8b2f1b06 0x271c4e540b58296 0x202c4d48331143a)) (q (w 0xe8c05a81c117ae 0x360c298814b0faa 0x2d61f6863d165e 0x38416182931c19) (w 0x45c48380cf01aa 0xe7c34f8dcb1016 0x7042bc8a4f0b32 0x17342e5882f1062)))) (q (q (q (w 0xe8c3ea80b5106e 0x209410a85c507da 0x182410c40b58296 0xe8e31684048297) (w 0x38a21f6c6990d4d 0x2d6c10c4405839e 0x2f82205c67d0d36 0x1b4c6d5453b8b9e)) (q (w 0x1b5e34d8e068b07 0x1d7239ec60d0d41 0xa5c48e48f58852 0x261e21b88549307) (w 0x263435286d70d51 0x261e4c386a08daf 0x36aa4e2c6af0c8d 0x21421f49c784ce))) (q (q (w 0x290630683ad0906 0x32da21dc0350875 0xa845414a4589de 0x1ed634587b49493) (w 0x1eda527c4eb1961 0x1ae46b147b78d72 0xe8e2ea83a29617 0x32f24b5c39312d5)) (q (w 0x172c5344b5b8936 0x2dae3458b8294d3 0x33024a2c68f1289 0xe4468a4b838722) (w 0x26660ce899897c3 0x307a1cac0790729 0xe3c4bb4beb8a72 0x30fe1c88d0c92ef)))))))))) (q (q (q (q (q (q (w 0x3522658c38f1bed 0xe446744cb78bca 0x330635d8e4a997b 0x2622413cb0b104d) (w 0x1a046b6498983a2 0x30ee0038c3a99d3 0x32d220dcab50835 0x30147064cb5960e)) (q (w 0x34361988920980b 0xfc41f78dff0c25 0xa8c10c84bd0872 0x305400782330396) (w 0x1a9c34384c10b2a 0x3dc16282bf0d02 0x11c5f045958662 0x305606e8dc897c3))) (q (q (w 0x52a68ac1510969 0x52e35286a90d36 0x18c43314d1d931a 0x19f4353463188ea) (w 0x23e62ed88f89a3f 0x18aa69cc2270c89 0x11cc00942d985b2 0x1b4c45a4d4988fe)) (q (w 0x358e072893a916b 0x2e0a6b3c0dd0f25 0x45c47382d3009e 0x46608c849501c2) (w 0x26e257acaf51045 0x35b6067881f12ba 0x94c1da8073072d 0x1e9a129ca4d11c2)))) (q (q (q (w 0x76c0fe48e181ba 0x24d418e89731b86 0x367e3088012949b 0x36be13682670e15) (w 0x1f826dfc9731c29 0x6542174c4d989a 0x33ca217c53112fa 0x1a9a6e2c5311656)) (q (w 0x27b405a4ded8c02 0x19dc34282de9bef 0x15e4117853a9bff 0x14ee2a08118845f) (w 0x2d22a0c3bd18dd 0x1724454453d8a7a 0x17243ff4e07913e 0x24344444e0d8ffa))) (q (q (w 0x38a619b86b6921b 0x40c342861905ca 0x13341de81050b7e 0x38ee298868d12fa) (w 0x14f629e8ae30169 0x4c2725c5a30995 0x36e43c7819715ea 0x245c0f181051126)) (q (w 0x208a57ace07058e 0x2bd400288b3042e 0x85405a8df70a7a 0x14bc1b38b829cbf) (w 0x2f5c08b88e7026a 0x125406a80e1032a 0x14f457a88931046 0x168410a80b51bee))))) (q (q (q (q (w 0x20746694e5f9cbe 0x85457a8e5f121a 0x2bd629e8df7016a 0x8542e284951c75) (w 0x4c272fcdf703c6 0x397c6dc87830322 0x4140f180b515ea 0x397e29e8df7122e)) (q (w 0x33c6df85410f7d 0x245c34681051cbe 0x10ba72fc53d1bee 0x13142798907073e) (w 0x2052217c4950956 0x2bd4217888b042e 0x10be72f8005016a 0x20541a1853b17ad))) (q (q (w 0x168472f842f1b8a 0x2f52217c0b515ea 0x2cac2af8be10886 0x42c28b813712fa) (w 0x65448381310aba 0x101e2988407092a 0x14ee10a890d016a 0x238406e85c91bad)) (q (w 0x14ec067895d019e 0x8542178af50a7a 0x14ec4748cd28a77 0x10be10a8af5085e) (w 0xe407e80bd14b9 0x372c4bd833112e6 0x241c73c8df28a77 0x19dc29d8ded0662)))) (q (q (q (w 0x19f4661839f0956 0x10bc29e81c11c0a 0x380c6f948e19bee 0xcc447089071406) (w 0x19f41cf853b1bda 0x7047028cc30cee 0x14f46fb84ab085e 0x25cc5648218885f)) (q (w 0x14ec13c8c8c8a77 0x1ae429e8df71722 0x2b8c70348e1885e 0x2d410a88e111d3) (w 0x23840e08e4091c3 0x10be6fb853d085e 0x23866b685cd1bad 0x2d2458ca911161))) (q (q (w 0x19f4352495d99f6 0x33c16388e09593 0x23860718a8701ba 0x112408c83431511) (w 0x23845458bd711ce 0x168405a849512ba 0x2d610a842f1162 0x1ffa08cc25f19b5)) (q (w 0xb72217c8050b96 0x1a7c29d81db0ee6 0xa840e0859f1c5e 0x94a3b9cdcb065e) (w 0x8542e2895d019e 0x2d605a853d1bee 0x4c2129c10b0261 0x13e4265453d822a)))))) (q (w 0x23863978733191e 0x1ccc47084f90235 0x130a4aec4610237 0x13c455b8af5806e) (w 0x15e42e883b112c6 0x1b8e07786e297ab 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,77380144848956864486310063),(5,6510313559),(6,207993875794555023565875363844),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,981897982155915292),(24,1139548159779283125),(46,532369531816794499237045960839),(68,9335065933271935459476),(71,53330676531260),(77,15369691349),(84,9076653868811560345735),(90,16979255381),(101,9076622340864584368191),(114,127008962322565),(115,382838957232504861),(117,468430992672219143),(127,116560313417877),(129,1071984270166769830),(140,72544367761002404471300265),(141,67294317474597534345284946113369571394),(156,77380587521266241387331744),(160,1013431976445870225),(164,35738289143837),(165,1153060609002537134),(171,8043667713235424002181),(183,571992890830938160),(188,53332622876701),(211,76473819401111317408718998),(212,224307217989731),(213,122609573044256),(214,69822476669742844266422359),(218,32038674276312695781498884),(219,1315106069726666756),(234,1324087980348203014),(235,1324114369164197927),(236,1324114368627269638),(246,609136625549358428175966994566),(257,1040457422433869993),(261,4685909891720273322016),(262,1806001728584532012),(266,6980034645),(267,3911101603527679991828),(268,12483674284),(276,1026918033095172228),(279,596758434119240263244606505128),(291,30239925592079),(293,118761551667348),(297,47830903455763),(309,152464114477142015958780054190553332850734),(322,9445602263833748177041),(335,14499402080404399087634),(341,9335160511064610136211),(356,4501446951832817950759),(364,12064675088394053337134),(365,104465886920854),(369,1107989974220185750),(373,33539064520742),(381,572017632124526614),(395,106115557081245),(396,77380587593330981445533873),(397,10804977684),(403,1026924081684324520),(406,9076798003793396162710),(430,9076662876011016405140),(435,47832446869511),(438,257522057164158973076612423712),(454,80273342496835),(458,9298240002965606924421),(459,108311694327940),(460,109411205955716),(461,116008275722372),(462,124804368744580),(465,1108018014988288207),(467,1459212463857246212),(468,1459221259950268420),(477,1026937276964839556),(481,1468229559387799623),(482,1468220762757849094),(483,1468229558850871302),(493,1035945575865442438),(502,139104060399804),(511,1567305453124837404),(514,1044962114592628775),(515,4685909891720541642772),(517,626473529050466816413817823404),(518,15053020595190753755202),(520,112709740839044),(522,32040297616812779986280454),(523,113809252466820),(525,279805884492008677734298812444),(526,120406322233476),(527,9445746394416664813713),(528,1139543210634780829),(535,1080990366486569012),(538,1044953874564694152),(541,108313439338637),(546,105015239254048),(552,1153045214162182304),(567,1513271053555212304),(580,72845344589573134576918664),(591,15052948535398095282194),(603,70126147096801536703266948),(612,9445818464106471358633),(624,999917878962077846),(627,123709488226454),(635,70125667413868634723508306),(645,140754468831443),(646,8523358268),(656,1841981044291584004),(662,53332421550112),(667,53331683303456),(669,1153060604975890604),(670,47830903455751),(672,109407246131222),(673,1139538264443338957),(689,74357239909522245437104278),(690,9335178524913900683425),(699,1040435979809554582),(701,15436906723),(704,3726688205987186515988),(705,2150098845719558045365482201071620),(710,1135033561142566982),(714,139102516584605),(718,9445872506202756776100),(734,1040456870329131143),(736,468429892288651341),(753,571992890830938144),(758,105007723020320),(759,14905541226988472623148),(760,38387564232378275183771710),(761,505136361888357663348114980996),(765,1639371844329701420),(766,110016382124033657992216644),(767,1639370194458083372),(777,1080994217999302828),(778,1135039063399170220),(779,1135037413527748780),(783,4169432591651031146543),(789,13503521126143398363182),(792,9445818460806728515759),(794,131957436235982),(795,131957436235950),(796,131957436039342),(797,131407076245678),(807,77380587633869978248642737),(843,1801509128435875898),(846,138555311210682),(867,1751936540138848260),(868,436895898602283028),(869,1769950938648330244),(870,1787965337157812228),(871,1080962874132307989),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,1153060608197116061),(876,2435051291319650533380),(878,3318025),(879,3350793),(880,3318029),(881,118761551274131),(882,15089787958355189424134),(883,572010485097168925),(885,3318043),(886,3350811),(888,3252517),(890,3350821),(891,3186983),(893,3252519),(895,3350823),(896,1769972931565568044),(897,14646976032994075500562),(898,1783483730447679532),(899,14352044320389790793794),(900,1819512527466643500),(901,1842030525603495980),(905,3350833),(906,14499618272979467206722),(907,14794766178158820032578),(911,1139540463197888669),(912,2679109),(913,46733808074805),(914,3318085),(916,1085493419378909320),(918,3252551),(919,3318087),(921,14942340130748496445506),(922,14757800630218742456338),(923,14610298737421724516418),(924,3318097),(925,3318109),(926,1153060609606852813),(930,80273342496875),(932,92368775725188),(933,1026900988382969956),(934,1031443076219117701),(936,262472305979671133941301526556),(937,954843394345042004),(939,864771401797632064),(940,138548264091780),(942,32946918338680239438708780),(945,125908511531156),(946,80273342496894),(948,1080944183911415920),(949,963850593599782998),(950,819735405523927094),(951,1035908187637710950),(953,76473118411307575621886121),(957,56631627399206),(958,657604719426961424),(964,69826370871355),(968,56631627014151),(973,1777731),(974,4422080338314117699579800034803847),(980,554003234286264358),(984,139105000063037),(985,123709488226464),(986,130857387729111),(987,9335137996365679403184),(988,968374537145360519),(989,1008886589873487968),(990,1085494515534733448),(991,9076883578782177681577),(992,123709353525382),(993,869295345141883030),(994,572019281996062790),(995,59380540940324),(996,2150158273189152981948456065581074),(997,4362461201),(998,9334921796642577686697),(999,1139534413736370321),(1004,810728206269186100),(1011,4685981958661636603942),(1018,54429382639636),(1025,2251609936497483573855380341899308),(1030,8892375602351109079176),(1031,47833118335029),(1038,53332152950839),(1043,626470506219336878835851903152),(1050,53332153114679),(1055,2150098844208105591415719610859524),(1057,123314344747336099095494722),(1059,9445872482560639369390),(1060,6510272579),(1061,8560329705973257527462),(1063,8560329705973257527465),(1065,468430991934283783),(1066,9445872513900076630220),(1067,77380587588826833606058132),(1069,1823994134915096582),(1071,69824827285557),(1073,32989040254996),(1079,468430992672546863),(1087,119860593524904),(1094,4706083583113257583045430704406660),(1100,90713400713236),(1105,62126769553425),(1110,122106193731489567728967709),(1112,131956832239721),(1114,2150098844510521513756265575137284),(1118,106115691372716),(1119,1080990366620786742),(1120,846776247090651269),(1121,51682885672982),(1122,69825297276990),(1123,6510272582),(1124,46733271195701),(1125,46733271162933),(1126,46732801212438),(1127,123616465476733269268643844),(1128,1071984270166614182),(1129,47832447057940),(1130,3837386693624248025165),(1131,99516809379987),(1132,102265387180181),(1133,441403896880578610),(1134,8523595831),(1135,51682885394454),(1136,551275048751903001356574278560723528859654),(1137,34088551882774),(1138,47832917008437),(1139,47834259308599),(1140,1035953265667924033),(1141,972894631594729605),(1142,1130522268021465221),(1143,1040432130579267720),(1144,1067452075250319412),(1145,495453140528439366),(1146,32946918338681888840368172),(1147,1071984270166507591),(1148,1139543212245663940),(1149,77380587539278989488464020),(1150,8338793068526037368886),(1151,9076843046387410722982),(1152,1040450275608510614),(1153,69826371108947),(1154,118761551708365),(1155,47834460618772),(1156,572008833883758630),(1157,572024229194113079),(1158,1035953273654026336),(1159,135802303979668),(1160,106115355779241),(1161,30240126828564),(1162,9445818439364976648352),(1163,1040432131384615062),(1164,139104999669869),(1165,1153060609002873020),(1166,262470492037476332793191841836),(1167,9445872508951535820988),(1168,103366241001619),(1169,117110606307475),(1170,9445818439365111021737),(1171,118210855846020),(1172,1107986125593690175),(1173,1153060609606557877),(1174,1153060607123431581),(1175,1153060607526084765),(1176,1153060605445677230),(1177,572019281996005438),(1178,103366375415956),(1179,105015844151461),(1180,1153060609002676412),(1181,1040432130579153028),(1182,4362526773),(1183,855784546259771542),(1184,8449568155845845655700),(1185,69825297342526),(1186,8191327264456335212694),(1187,1139532766213980314),(1188,46733808001044),(1189,127005405552775),(1190,72846562326919316090921136),(1191,77380144857964063808397509),(1192,70126220825214540153864254),(1193,67623522172948),(1194,8560158544446727987336),(1195,77380587593332631719485609),(1196,572008835561537558),(1197,968374537145335958),(1198,551276211907548759822382445251893440118850),(1199,1085473624411127944),(1200,572008834085085222),(1201,1044961022799683748),(1202,1139543212245655740),(1203,69823350833184),(1204,69825498456112),(1205,32039670540121858879045636),(1206,69823350931488),(1207,76171182117838041390874820),(1208,76171182140357687318487176),(1209,139100905971886),(1210,32989040255012),(1211,32040223973969267557703684),(1212,38387453542906633537437732),(1213,1031424932129874068),(1214,572010484829143110),(1215,8560081976655388745861),(1216,69825498578976),(1217,2150158270771006118239079124811820),(1218,571992890495336480),(1219,9445872513900076630225),(1220,468430989786751023),(1221,34088551882790),(1222,139100905914525),(1223,69827176439870),(1224,8892344072204706979976),(1225,1139511323186667653),(1226,571992890495377446),(1227,436895898602479645),(1228,1085491218207924381),(1229,572010485164728385),(1230,633901471333153050184327495884),(1231,508960090515308561),(1232,98966516178965),(1233,1153027620096827559),(1234,414377898519330836),(1235,10133700628),(1236,103366375415972),(1237,8560104498502420471974),(1238,1040433780048076967),(1239,46732935602212),(1240,554002134774620228),(1241,8560329680133324923046),(1242,3691249684),(1243,382843355278901268),(1244,1080949679992774677),(1245,99517749108884),(1246,46732801359908),(1247,46732935602208),(1248,572010484829003831),(1249,53332018651189),(1250,38387564205351728073662512),(1251,122105677222655503727239217),(1252,69825297104947),(1253,436900846605959197),(1254,53332622934045),(1255,609126650398519927660924878935),(1256,633901773527669405504108732564),(1257,3691397158),(1258,1040437078246555702),(1259,9224227824150620070042),(1260,9999482902),(1261,1040457421158686884),(1262,6715317457704702353462),(1263,30240126844950),(1264,14362091615),(1265,8560320698775009263749),(1266,29139205685253),(1267,7121289975503428657292),(1268,29139205799955),(1269,1107989974219120663),(1270,11275001921),(1271,117659019255903),(1272,9224480046622218576019),(1273,9076811516241478590614),(1274,69825498677280),(1275,67625669918740),(1276,1067415241476603952),(1277,69827176415297),(1278,69827176357953),(1279,486445941139071012),(1280,4058752127208035762198),(1281,819740899793092629),(1282,954848893044170884),(1283,100065222246433),(1284,572024230469492830),(1285,12886466733),(1286,14362534021),(1287,74357239914028594649227462),(1288,9076811514592278274246),(1289,972895730301067411),(1290,106115557138606),(1291,609136625549358419929361334407),(1292,131957435981998),(1293,314470321470415540720478142508),(1294,1139514621720789020),(1295,9445602261084499345565),(1296,4686026999605779816518),(1297,1153045214162165920),(1298,1153060609606516845),(1299,77380144799408473029337248),(1300,9445746396066469306528),(1301,9076870067985174544455),(1302,454892702778163205),(1303,16912212055),(1304,16913186911),(1305,1107986125593821207),(1306,1153060605781254292),(1307,9445818439364976763040),(1308,1040435979809603759),(1309,1139548159779283132),(1310,9445872482560169549984),(1311,103366240837765),(1312,1139536613564719249),(1313,8855473099851636269140),(1314,127008694296791),(1315,9076843046387410083975),(1316,959367338091946117),(1317,124807187701924),(1318,626470506219147708956918579336),(1319,123709488275589),(1320,9445818464106740195504),(1321,8302021240249378193558),(1322,8892344059559316725920),(1323,1040432131183132807),(1324,69823350874141),(1325,1108016912255041711),(1326,1107986125795221654),(1327,9335183005420965167254),(1328,495453140528439334),(1329,1040435979809628310),(1330,8560329700476370092167),(1331,55313890842610679671480414),(1332,572019282331623472),(1333,1107986125593821247),(1334,9445602261084432236694),(1335,72846082459336082153635976),(1336,77380587593332631719485585),(1337,8301994194459203772564),(1338,972894629648466067),(1339,8892371098751481725064),(1340,139101174472878),(1341,1135011022027219100),(1342,9076870068535266418886),(1343,8855473082259450224692),(1344,508942496181780497),(1345,959366238378991749),(1346,824258248953725061),(1347,1080989266974941236),(1348,131956697186409),(1349,1080989267109158966),(1350,138554573095017),(1351,1080989269122424916),(1352,131956831232101),(1353,7785350250756039655556),(1354,47833453936695),(1355,9224480048822248685746),(1356,117112082432069),(1357,103366241173637),(1358,53332018757661),(1359,1080994217999302821),(1360,140754468921532),(1361,382843355748802580),(1362,9445872501801958678696),(1363,7674638256168252833801),(1364,1787965339640979460),(1365,69825498669118),(1366,123314603042287727034376258),(1367,4169459613798752714829),(1368,9261373529272213880982),(1369,76473782309401009408573488),(1370,62129588469808),(1371,626467786025566774630070681732),(1372,4161200147),(1373,1071984270166909094),(1374,10805764116),(1375,53332421550148),(1376,69826371133495),(1377,572010485097603104),(1378,5704515603),(1379,123709488275652),(1380,140754468757692),(1381,32038784983802034472189980),(1382,959366236432547907),(1383,1153060606586691772),(1384,572019282063188035),(1385,1153045214161797265),(1386,981897982156210240),(1387,69822679752751),(1388,119860593524862),(1389,7674638256169058181253),(1390,1067415241476603984),(1391,508960089911697440),(1392,8523595835),(1393,8523538497),(1394,7932924193449842868350),(1395,4161200178),(1396,76171182081789450612244640),(1397,14430150804),(1398,7932955736241568268438),(1399,572024230267822139),(1400,1071984270166999255),(1401,69827176046639),(1402,972894630655074437),(1403,69825296998447),(1404,9999482888),(1405,18611402981157677417001080959583944770),(1406,906210496284196716207894282286),(1407,277330608654923736974124138512),(1408,127008492937429),(1409,3099395315889445421062),(1410,1108007568553975958),(1411,58830852235300),(1412,262462330902642123870004674578),(1413,1139543212245655728),(1414,1135025315879510148),(1415,30239858483222),(1416,468430992873758767),(1417,5839044627),(1418,262473817100029646078455365636),(1419,3837386691975785865248),(1420,106115557138460),(1421,1139516820879220884),(1422,486445941273698372),(1423,1139516820879220900),(1424,1157525167309062198),(1425,468429892825489444),(1426,2150165702038093121384051967574020),(1427,752158319288533062),(1428,633901771608996330661837840452),(1429,8523702366),(1430,69825297129531),(1431,141295700803648),(1432,869294244891885596),(1433,76472380379407893694480530),(1434,1004372544080191591),(1435,468430992873545735),(1436,1022376496021151780),(1437,103908211408928),(1438,9445872513896786960416),(1439,572024229395554336),(1440,108312969494662),(1441,8275485590897981956027835883208736),(1442,127008023158934),(1443,968378385771700374),(1444,9298118379386046660742),(1445,105011884277854),(1446,972895727079120967),(1447,508942495712141344),(1448,869295345544364060),(1449,35737349513248),(1450,69826370846779),(1451,981902929958592644),(1452,1044953874094424145),(1453,745559),(1454,981902380337037398),(1455,9445602263833748308143),(1456,972895731106373767),(1457,1139540459775164573),(1458,959372835784401053),(1459,131400163344478),(1460,549710667369743584149977751590),(1461,70126220933327874010955926),(1462,8560329700476840444040),(1463,8892371093803612373128),(1464,571992890495352854),(1465,53332488609824),(1466,16912228447),(1467,9445746381770603176093),(1468,47832446959624),(1469,122408425186410819356295234),(1470,119688342092277903713206338),(1471,9076883579334148350118),(1472,132504104681649),(1473,3763487110841554223108),(1474,869294244891959444),(1475,1080983771162443888),(1476,3984965149814424215629),(1477,959376134184804486),(1478,118211795656837),(1479,8560262142083711697029),(1480,1153060609002479789),(1481,8892375597402098376839),(1482,1044953874766020741),(1483,70126110225840185393381574),(1484,7969952822025031950483),(1485,999917878961954951),(1486,131957436063918),(1487,1153054010859307221),(1488,1031430430090764457),(1489,3837386693622905561120),(1490,1040432131183288470),(1491,549493036985049138),(1492,98410317651988),(1493,1468220762757849127),(1494,8560081976655523119113),(1495,463906499438460975),(1496,463901001544548359),(1497,17614360195764928077450771906454241284),(1498,468430992672694351),(1499,99517748903973),(1500,35738154803217),(1501,9076653868811560542377),(1502,88255422209552704338296836),(1503,55531511914501),(1504,436900846606229533),(1505,100616454529047),(1506,9445746397715736682656),(1507,1035950524204638342),(1508,1139548160853377249),(1509,1139548160853319905),(1510,1153060609606951141),(1511,1139543209829392544),(1512,77380144830940816776732848),(1513,131956697530473),(1514,76473081517835373134643368),(1515,51682885673015),(1516,51682885648403),(1517,8412530547011919970436),(1518,131952670482535),(1519,131956831748201),(1520,3689691127350883926025),(1521,9076770979996407218326),(1522,959366237707739270),(1523,74357424264358147099312296),(1524,6510329948),(1525,69826572460049),(1526,572019281391935567),(1527,118761685950660),(1528,11275083871),(1529,125908578640082),(1530,125909182619858),(1531,123709488275604),(1532,53332622835729),(1533,69520245214845237038596230),(1534,9445818463007429894320),(1535,508966138433806372),(1536,9445818456959444770976),(1537,52232909922324),(1538,252566065286988412263367589892),(1539,5704802357),(1540,69825498677277),(1541,972894631594532997),(1542,1139534415481462938),(1543,118761551708293),(1544,6509740052),(1545,6510010388),(1546,5839167517),(1547,29139205857302),(1548,53329870954518),(1549,53330676203540),(1550,9076770979996205965462),(1551,62128917299217),(1552,712771),(1553,118761551274117),(1554,1153054010859307223),(1555,1085491219550183581),(1556,77380144848956864553558185),(1557,4161200181),(1558,571992890495377430),(1559,1040424433796546693),(1560,7969952820925654245509),(1561,572004985794388021),(1562,42540184500304883287636205883685912752),(1563,1153060608667033757),(1564,1153060609606557853),(1565,1324114371378864147),(1566,423386197419933718),(1567,32040297760945562395926534),(1568,125908377288852),(1569,7181320242),(1570,1130525566757953671),(1571,9445872513894774448283),(1572,981901280825409620),(1573,8523276341),(1574,126459139391593),(1575,131957436039345),(1576,9076798002144061571207),(1577,122608030015634),(1578,1080994217999245484),(1579,53330676531248),(1580,9335137996365948010660),(1581,1153060609606656197),(1582,1080990916444233878),(1583,14430150861),(1584,103366643851428),(1585,6641377364520427208759),(1586,8892375597402702774408),(1587,7121298999746992775313),(1588,125908578640020),(1589,9335079445720085209256),(1590,1040435979809603750),(1591,47834460635158),(1592,42540184495352216104079571086353113257),(1593,2576128490155799620174094440783916),(1594,71335183677961894102401192),(1595,9335115454171709292638),(1596,88859885128367218314625030),(1597,1040457421293019305),(1598,1139543212715155613),(1599,125909182636245),(1600,123709689569415),(1601,423386197889835030),(1602,51682885484599),(1603,3557007382),(1604,792726454291046533),(1605,8523538514),(1608,4685909891719199383574),(1609,116006664814642),(1610,8523538487),(1611,9076667379610442653865),(1612,9076843046387410346119),(1613,8560081978854747472005),(1614,468430992873914404),(1615,6510329936),(1616,35736074240020),(1617,77682560577619534850367654),(1618,70126220802705890684838024),(1619,85771571437601),(1620,51682885427238),(1621,508963937866604583),(1622,2150165702038314504837535380291612),(1623,1153054010859233440),(1624,32040076413534073967386652),(1625,999917878961578119),(1626,18777455061154226417482989511427604516),(1627,279807395833728110513388732462),(1628,69826371084375),(1629,8523726935),(1630,262474421489161483201370275844),(1631,572017629976780822),(1632,76473450488728050480898217),(1634,1013429776952729733),(1635,124808865546388),(1636,1324114369768120326),(1637,53332622811168),(1638,1080990362929848399),(1639,21103746035597721608254844369900052517),(1640,30830043577577798159613956),(1641,1035953270835454006),(1642,12876304794493026664514),(1643,69825498456124),(1644,262463237744553761983627837444),(1646,981897982156111924),(1647,572019281996062758),(1648,30225580658762184805916678),(1649,32038674285319895036256262),(1650,1008926177124515936),(1651,9445872508952140120269),(1652,1130504121851306078),(1653,999917878961954963),(1654,9334908288592877379738),(1655,1044931881915957381),(1656,140754468831411),(1657,38387305919408949462474773),(1658,1067448230181314708),(1659,71939646596761015184359593),(1660,5838733332),(1661,5839003668),(1662,8560329705974398263431),(1663,119687567288493311217205314),(1664,972894631460651141),(1665,74357719596934552016576681),(1666,2292174757820739162940200808988716),(1667,1071983720276615337),(1668,8854932610720404930640),(1669,423386199232012307),(1670,139100368904339),(1671,46732801130504),(1672,572024230267854903),(1673,8302007723402040770693),(1674,3136252770842604445716),(1675,62128917282833),(1676,572010484829044791),(1677,4827785482278566801817606686490711),(1678,1153060609002422429),(1679,139104060465340),(1680,47833453879334),(1681,9335178530950610403360),(1682,896324638145159302),(1683,8523358256),(1684,2150170653798360943369593620054020),(1685,69826572509271),(1686,1107989974220185766),(1687,468429893160902701),(1688,2150165702038351384813783734198278),(1689,2251609936497372893390938420232236),(1690,15089914069593136472110),(1691,4685936904520870584342),(1692,4169459613796068098093),(1693,9076622340864583655447),(1694,135802303979684),(1695,35738154827793),(1696,1139543212715417788),(1697,53330676514864),(1698,90713736257556),(1699,69826371108929),(1700,123709689569413),(1701,1842020080779714564),(1702,144296838723706290810587421937615167987716),(1703,572024229798355023),(1704,103907406004244),(1705,9335178530950610288672),(1706,17614238568165740802326436309092384812),(1707,11275001941),(1708,6752310062980900307046),(1709,32038895677780574146494492),(1710,454899300049461268),(1711,105564391268372),(1712,8892371098751481725124),(1713,1040457420286271638),(1714,9335065917328211648672),(1715,92369446412309),(1716,2150175606465360032561454028734468),(1717,74357498236005667501957255),(1719,9076667379610442629270),(1720,508966138500735047),(1721,572019281391763503),(1722,69825297096763),(1723,9334903781686459678748),(1724,1139543212245418148),(1725,262463238002884740209226858500),(1726,1067410293070250020),(1727,77380587593330981645754388),(1728,1139548708260118654),(1729,1157564208629153856),(1730,9482765963555997745204),(1731,1153060608398893261),(1732,14905446628856175190060),(1733,138553096519884),(1734,138553566380241),(1735,1035947774888738918),(1736,1067443828376248418),(1737,74357793388417197140197542),(1738,1026919677798555669),(1739,7121294493398921978023),(1740,138550545391637),(1741,138553498263639),(1742,1085493417432424617),(1743,9335119974269313196165),(1744,59848580340443732211957862),(1745,9445872482560505159849),(1746,9445602263833748250784),(1747,819754093932625941),(1748,88859885128367218314625047),(1749,14905446628856040955950),(1750,1040435979809603753),(1751,15089945617330784911409),(1752,5132068672287477046336167588561041),(1753,9445818463006959730857),(1754,9335065917328345866397),(1755,1946337300),(1756,132502493905041),(1757,1040457421158785193),(1758,9999933505),(1759,1139510223205376148),(1760,17593662578695),(1761,132503634845865),(1763,5838905373),(1764,5838708756),(1765,1031427681043259561),(1766,88859885128368867582066694),(1767,1031430429688012936),(1768,85770363396116),(1769,1328617970402385926),(1770,1842018981268070406),(1772,572024230469156911),(1773,626455393059973521956687487112),(1774,69825632911422),(1775,9335137992517187395744),(1776,141303419248704),(1777,4685981960860726591535),(1778,9445872508951535845545),(1779,574473093752453557095543177385),(1780,10773348945742050795524),(1781,88255274419400942188396548),(1783,1044949476047913029),(1784,85770363379733),(1785,1008892084881104917),(1786,9076667382909313130665),(1788,846776247694762153),(1789,574473699359187614263772512390),(1790,9335097462319832473769),(1791,124807321936022),(1792,9335137992516784357521),(1795,126459139047529),(1796,77379554472072916864991438),(1797,609136625549358410580089585726),(1798,1035953270701236276),(1799,4169459615997977010213),(1800,69826370846771),(1801,9076883578783452749993),(1802,846776247426293908),(1803,4058752127208773836847),(1804,21103786607845476247582132495257681956),(1805,9334903780586948034588),(1806,2435145868011806728196),(1807,508966138500735024),(1808,30830043577577798159638532),(1809,72544293960483971649290372),(1810,31435797993673398306627605),(1811,4685981960860726730799),(1812,105011884179550),(1813,129757741392005),(1814,3136216737647807332357),(1815,1112516666678870180),(1816,135805055344773),(1817,21103786620225480697436294949256937516),(1818,9445818456959042035872),(1819,9445818463007429730480),(1820,8855477612800871047318),(1821,574474000446755190729370951762),(1822,88255274473445787856699396),(1823,2150173129678587115110931150110740),(1825,572019281996005441),(1826,270245116042616837),(1827,32038895677780574146437148),(1828,32038895686789422668619804),(1829,4095650118955552137298),(1830,495453140528324615),(1831,1153060605647093937),(1832,453124441942654536740139360338),(1833,6510272532),(1834,262472608211103519599786893318),(1835,9076622340864584360083),(1836,103907405889556),(1837,5192905994554511962466671706652840),(1838,153825244086832351226100066035676909453316),(1840,574473094822490829554969542788),(1841,131400163139639),(1842,140754468692156),(1844,6641530481409327251508),(1846,1044961022799421573),(1847,74357498236005667501695111),(1848,9445602264933595472041),(1850,1040435980078080166),(1851,8560158547195238596744),(1853,1080989269927731296),(1854,1139516820879220757),(1856,9335092938926110187689),(1857,9334921801040758481065),(1859,247613700556247612757293187076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716364,get4 s2716364 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716364 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198a646c199143d 0x2bd44f14c8f8c5e 0x9ec49849e38772 0x14c46744387870e) (w 0x126c36a8aac95eb 0x11845c1897d0726 0x330e2988b2b0abe 0xb9266dc20b0abd)) (q (w 0x8445a4ce98526 0x112c69948b585d2 0x134417d849b118a 0x14c45968ccb099a) (w 0x22f40f38ce89a67 0xc041948a79056a 0x18fc63b4ce98d1a 0x1ae44494c778bea))) (q (q (w 0xdac4e3836e9adb 0x2b4a6e2c5ef138f 0x17444b14ad389e2 0x3ec25e4dd78af2) (w 0x128c4f88c0f1bdb 0x394c3ef4df78d32 0x231419b83869c07 0x1dd43c984cd0656)) (q (w 0x4c40bd81750a8a 0xe1e35e87ed0222 0xe1c702c17319f1 0xe2a1c3cd5f1c06) (w 0x7321c2c3851c9e 0x357e0fb8cef0466 0x862701cc4f03f1 0x8cc0fb425584aa)))) (q (q (q (w 0x1a041bb88bd0d46 0x28f40f18ba505b6 0xa3466086649c83 0x328469d836a9c9f) (w 0x98c5d64d3b8312 0x17ba5d6c371026e 0x35145d64e5384da 0xc2c5d48d3a975b)) (q (w 0x40c46889ce9a77 0x231435883370c32 0x1a342988e3b0cd2 0x6bc22b8e02939f) (w 0x1a1446882b7109e 0xe626a2c1e30526 0x35144278a4700f2 0x351634686850552))) (q (q (w 0x380e1ce8399109d 0x134208cc1191a0d 0x32ec2a2861911ee 0x78c67d81111076) (w 0xc3438448f7870e 0x394c1b84e3b860a 0xc3c3844e5386d6 0x6c441f4e5f860e)) (q (w 0x176447b4e678572 0x33a472048f7870e 0x28f40b98131020a 0x1af47028a3c99d3) (w 0x351451981329c0b 0x1aec65181fd00ce 0x28ce0f1868d19d2 0x28cc3fd89cf1011))))) (q (q (q (q (w 0x23dc2ec8e0503c6 0x8c2c54387870e 0x241433f8bc891ef 0x8046d54a338c0e) (w 0x315a674cdc51ca6 0x33ec4054d4584ca 0x2b4c5034dc5870e 0x204409881730d7a)) (q (w 0x22d2503c111016a 0x11c15a82b7049a 0x237c17d849d118a 0x208c29884cd09a2) (w 0x44440d80050266 0x1fbc6e28a07102a 0xc044b64387870e 0x281e14b82b4916b))) (q (q (w 0xcdc2e1868518d9 0xbec46283bd0c32 0x2b4e34684cd09a2 0x231430c8a2b0995) (w 0x310c3804a2b8d6e 0x76466886f9093a 0x841b3822305d2 0xb445bc8863048a)) (q (w 0x1414a891311ca 0xbea6e2c117058e 0x101668c8c3d080a 0x19fc2528c3901f5) (w 0x1af42788bf50986 0x32541c34d198762 0xe1c2d08dc51012 0xae410e8370870f)))) (q (q (q (w 0x45c2024e058612 0x1a4470544058a62 0x31a2705c6750cfa 0x2d9c68d4c6989e2) (w 0x2d9e33e86810d22 0xdc2720cae30f31 0x2d2c5b34e6b84e2 0x13c442b4b4b8d22)) (q (w 0x39ce067857d16cf 0x2fd273ccae3105d 0x2b8c4054e7f8cfe 0x39cc6348e789d0b) (w 0x12f2739c387019e 0x33da73cc67f09e2 0x32ec2688619077a 0x1a94199831f0222))) (q (q (w 0x39cc72085d71cf2 0xc7e1c380db019e 0x151418f8ae31059 0xcce06d8792863f) (w 0xe5a5b3c0cf16cd 0xee41db80170032 0x2b4c0f386d6876f 0x2d9c0888ae31016)) (q (w 0x79c68e43b98666 0x2b8c4058ad316cf 0x15141dc87930222 0xc7c3ef838701b6) (w 0xee65718828863f 0x33a218fc0b5063e 0x78c4e7495d92ba 0x332c595895c99ef)))))) (q (q (q (q (q (w 0x30fa4aec531032a 0x4d4665844b008e 0x5fc4638b5b1976 0x14c459585a10222) (w 0x15744ae855e9a3b 0xc7a4aec1950a62 0x175c67b431f9a3a 0xe441c984ca9a3b)) (q (w 0xf4c341884e9c83 0x13c42ec87c1097a 0x1f02744c0cf1ce7 0x3a12745cc690b7a) (w 0xe1c18f86c51d12 0x3a3657187d49d13 0x10a43224e899d12 0x2d474483b88853))) (q (q (w 0xee45718d828773 0x11c5c143b9863e 0x134417d844b1d13 0x14c406980df0256) (w 0x1b1468e8e848257 0xc7c1dc8e8d0aa2 0x4442a28ad2863f 0x39fc4e843b983c6)) (q (w 0x20546bb819d0d4a 0x34761b083b90f2e 0x1f7c2788bd510ad 0x39fe0ce838497ab) (w 0x3a163cb88151aee 0x36c0678d1d17a9 0x1a925eac31f070e 0xee440a8d771cf2)))) (q (q (q (w 0x15145a54d1d86c2 0x1e4c1958b670d4a 0x36c18f8bd51a3a 0x36c7428387019e) (w 0x151618f8361070e 0x2d9e0f1811115a5 0xf7c2dc4bd58a62 0x1ac430c85d907bf)) (q (w 0x19fc34884c1097a 0x35dc56486a50cea 0x3476298836117aa 0x37c08a81291985) (w 0xfbc1ef4cc381a6 0x130425e86b10c32 0x2b24352867f0d22 0x33c34683330656))) (q (q (w 0x151468e87d30a62 0xe1c06780db063e 0xe8c2e889d087bf 0x312422a84590b72) (w 0x5640ae8509087a 0x67438f80891592 0x1f6a044c79f0656 0x224433853116ce)) (q (w 0x2d41ef88110d1a 0xc7c1c380db019e 0x20541dc87de8113 0x56618f80890d7a) (w 0x36c3cb8bd50f25 0x22f41bd8cf487bf 0x78c5a581ad0d4e 0x4d20d6c32b0a62))))) (q (q (q (q (w 0x4ae661812b02fe 0x33c2d081ad0fd2 0x124c26641ad8d76 0x6b4095881e86f7) (w 0x56435d85a107be 0x22618f8089070e 0x2243f783b90fa1 0xcac35e8e7e8113)) (q (w 0x22664a80888257 0x5661c8839312f9 0x6b63d7812b1125 0x33c4118e730fd9) (w 0x27e218fc089070e 0xc7c4494391849a 0x3a2c3f6431f8112 0x4d41b38cd08773))) (q (q (w 0xee449e882c87bf 0xe1c0678089063e 0xe1c06d8089035a 0x6b604480b510ea) (w 0x1334267852f1d11 0x332c0238e5c863f 0x2d6c00581350abe 0x4440bf8533118e)) (q (w 0x133e2218b248773 0x4d42af8ccb008e 0x5fc4638b5b0016 0x22cc43089e10222) (w 0xe1c06f8089098a 0x2e0448809035a 0x1dd2044c49d1a15 0x31743e841ad84e2)))) (q (q (q (w 0x274635e83848a8b 0xc04352869113f9 0x15de45e857693f3 0x30624fec4a30975) (w 0x371c3d34b4b8222 0x18042e7822e96cf 0x2f560888c16845f 0x2d2e1958b4b0f5d)) (q (w 0x330e2f084751c9d 0x23944118cc10d51 0x2d2e5a58925066e 0x76c0d1807b03f9) (w 0xfae1f5866299eb 0xc9449283371909 0xfaa685c8090fda 0xfae26084bd0bc2))) (q (q (w 0xd7a037c06f0f39 0x13021afc20f0422 0x4c00b839b01f6 0x347630683b70032) (w 0xeda72ec67112f9 0x37965e68de50d32 0x2e1a739c6991799 0x19fc25d4e798d32)) (q (w 0x13040678d7e9cff 0x377c22c86609aff 0x2a6c0e54ddf88f2 0x72e19282a1163e) (w 0x32bc25e817313b1 0x2a645944e8589e2 0x2a66495867f064a 0x22320a5ca790295))))))) (q (q (q (q (q (q (w 0xfc41f7825b0766 0x83c25e84c107d6 0x30e46e387a287d7 0x52c14683eb0cfe) (w 0x269c49f43eb8ff6 0x217c40a88bd02ea 0x1fec449814b041e 0x330464a881487df)) (q (w 0xfbc3d1832b18fa 0xfae1f580cf1126 0x339423e806f0f75 0x68c30380f101f2) (w 0x24543548a350d32 0xfac49683251256 0x1be146814b041e 0x37f46e180090431))) (q (q (w 0x1774300867d0d36 0x2f243258d5e8013 0x17846f343eb8d32 0x33e21f7c20f051a) (w 0x246f243f1819e 0x11f66e387928013 0x2152325c4a317e9 0x360442a488d9cf2)) (q (w 0x7a41eb85c2946b 0x371c40241e98c66 0x1a0415e43d78f56 0x18ce192892b0382) (w 0x13c4594c4730acd 0x360605e80fa9793 0xc946fc86130d51 0x159a73cc8550d02)))) (q (q (q (w 0x29e2744c4f108fe 0x142c25d4e8b83b6 0xe6a285c3b71a3a 0x1d3433f873d002e) (w 0xedc28584bb0dc6 0x1cf65c8853a8a17 0x342a68ec42d074d 0x72a685c4c513c2)) (q (w 0x1f443e987d51722 0x2e4628d85608397 0x1b5261fcccb187d 0x3a362068aff00d6) (w 0x36c09b82530a7a 0x14c42af8ccb0dce 0x2b845ad8cce84a7 0x17d434887c70d62))) (q (q (w 0x94c3c98c371872 0x31343f18575162e 0x1f5c31e8ccb0016 0x1fb43e885310fca) (w 0x5cc5e7453d8faa 0x1f5464a87d30a7a 0x32540e5453d8fda 0x72e3f6853d055a)) (q (w 0x14f61aa811d12b1 0x72e3ef81cb0fc1 0x92422582d9078d 0x2724166897d0b5a) (w 0xd0c08f88c50d6e 0x335a08fc5311922 0xc345dc42cd93f2 0xb661058aff123a))))) (q (q (q (q (w 0x72e0e582cd0fd9 0x157c66586e705b1 0x1f7a166c531165a 0xec46bf41cb8396) (w 0x130216ccbcd0cfe 0x1f441d8859d0576 0x246c5e6867f0c02 0x8620e5c1cb05b2)) (q (w 0xcac23e427f84fe 0x1f5216cc7d50fa2 0x2a16cc2d9064a 0x1a4450487e3154a) (w 0x27bc3f687e90d4a 0x325440f43c7898a 0x72c16c83c688fb 0x190465c8732878f))) (q (q (w 0x1fa4320c3711ca6 0x5642af8ccb0416 0x1fb40c285311656 0x5660e583c70602) (w 0x238424d804d12f9 0x86c69985ef123a 0x1f4c68d81e70432 0x242c19b86190fc6)) (q (w 0x1a6c35a86b11412 0x2b2471386810d22 0x332c63b820b0d4a 0x1f943eb855d0abe) (w 0x27bc0ca820b965a 0x2f4c26287e90fda 0x5660e583c702b2 0x386a1e3c0cf1881)))) (q (q (q (w 0x19a472845ef943a 0x3641dc48e19412 0xe1c3f143b999f2 0x1a446208a09019e) (w 0x14c415686a50cfe 0x33e473e87d2870f 0xe1c3e885310a7a 0x1fb40ac81cb0fd2)) (q (w 0x7ac636495985b2 0x30de0b98384943b 0x5a61cce7f0d49 0xb6461b4c7783d2) (w 0x1fa216cc7d512b2 0x9b45d949598396 0x37c069833f0672 0xa5447287e306e2))) (q (q (w 0x1f5c3e8800b0262 0x338a19cc1170fca 0x99c13687e7067a 0x2f7430d836b1c9a) (w 0x1f4419c895d06e2 0xce629887e50fae 0x157c373826d1a09 0x1e4c11e8371165a)) (q (w 0x14c419c892d12e6 0x72c3eb87e50fda 0x6144ac830105b2 0x14c4105433985b2) (w 0x7a443f420b830a 0x14ec33a869917ca 0x1f442bc86a511f6 0x375c1198543070e)))))) (q (q (q (q (q (w 0x1f8c1d885790b2e 0x1fb410585c517ba 0x56416c833912b2 0x36220acc7df0396) (w 0x7a61b8836b04da 0x63c1b888ad18ad 0x38ec1c886a68417 0x63c1b88c570602)) (q (w 0x1ccc2328ab285b3 0x63c1b882d90602 0xce62328b9085b3 0x148a19ecb5b1959) (w 0xefc479438799aa 0x2cac45943918c3a 0x18762988cda8a47 0x1fa43f287d70771))) (q (q (w 0x15440ac87d50d76 0x1f4c5b2800a8773 0x133450481170fc6 0x157c656849b0d26) (w 0x1f5c05a8cdb0aba 0x13144f787ed0fca 0x15440ac86bb0fd2 0x332c3ea83b90f26)) (q (w 0x5660bf84c513de 0xee629485130ab9 0x297a0acc9ed02b1 0x2a615086750152) (w 0x117c331862f0295 0x342a456c6bb0abe 0x53c43148fb8d76 0x144c556414f82a2)))) (q (q (q (w 0x1ada4acc55f0aba 0x2d3c71d49ef86ae 0x30a2559c73303d2 0x114c6f24b4f8d76) (w 0x2d3e1468b4f0cba 0x2f7630085dd0d76 0x30a62f285e71a11 0x2aca0f4ce3b03d1)) (q (w 0x144c5924ab38672 0x157466584d10886 0x119c5c84c378abe 0x1b6c0368c3719fe) (w 0x7c06886cd0d96 0x14f6298853c81a3 0x1574665849b099d 0x148c26884cd0abe))) (q (q (w 0x4d41b3801f13c2 0x1426281170262 0x379a267c17f058e 0xa342f0814b12ae) (w 0xfda4abcbdd0d76 0x16ba5c8c5df0762 0x32b2263c66d098e 0x371c5ad88c7077e)) (q (w 0x148c2af855d1996 0x255a5eec0b51c82 0x1fbc0ac855f08be 0x23844024957899e) (w 0x1fbc40487f112ae 0xcf24abc4cf17ba 0x332c4548cdb1b8e 0x1ffc426855f0aba))))) (q (q (q (q (w 0x2c05a89571142 0x1cc03c8768867b 0x34424e800c92af 0x1334268801f008e) (w 0x30de72081350262 0x6cc47b4c918222 0x2bdc1054ccf93ca 0x39041dc82cd0e66)) (q (w 0x11ba105c61d1996 0x2c243a18d2f1772 0x2022166c6730e06 0xee619e8bdd15c6) (w 0x2aac65c83470c55 0x46c1298767195a 0x1ffc454861d12ba 0x157466583b91142))) (q (q (w 0x2d419e8e410abe 0x36e208dc5330016 0x68c192814b1346 0x2c841928915125a) (w 0x5642a8880b103e 0x249219ec11b099e 0xee61928e830d76 0x32f403380d9025d)) (q (w 0x12742f084d103fa 0x370c0ed80d9899a 0x18ae088831d12e6 0x24c434d86570d4d) (w 0x78406c82791b86 0x18ac49a80f10eae 0x20ec3cc86e70222 0x46c2ca8a490772)))) (q (q (q (w 0x1a9a06ccccb02b2 0x1da42ba80a91afa 0x372c07881af1136 0x2c6c3e68e83163e) (w 0x292406c8837064a 0x2a608d833d02b2 0x2a42678d2b1045 0x11c47b86d881b3)) (q (w 0x238409784d1113e 0x11ac266866d093a 0x1a9c0f08e22867b 0xcf40828a5f05b6) (w 0x372c06780f1035e 0x2c6c3e68e83163e 0x46c524863d064a 0x20ea19ec55f02b2))) (q (q (w 0x364054833d11c2 0xb3440b40a98a46 0x250426583470b4e 0x126c27d8aab1972) (w 0x1e5c65680f70662 0x208c30e8b2d0416 0x1574665855f099e 0x2a42918c370216)) (q (w 0x2d40ac811b055a 0xcdc49f897281b3 0x1d2a047c301011e 0x1f1c0fe81e11b96) (w 0x1b142fa86550cae 0x4dc35286a700ce 0x3c40d781b914be 0x23c49a89a9019e)))))))) (q (q (q (q (q (q (q (w 0xb361b085511492 0xd8c34882d91959 0x190450489331972 0x208c06c861d0c36) (w 0x332c61b8105059a 0x2a4291855f0aba 0xab42678159016a 0x177c4b140a98236)) (q (w 0x212429980a881b3 0x84011858e8153 0xab440d8c90859b 0x14cc267811b016a) (w 0xcf6569883a85b3 0x4442688b5b187d 0x3c43b7803f19b6 0x228441888a91636))) (q (q (w 0x56408d80a91492 0x3a04082833c86c7 0x5641b1891703c6 0x82c454433d8236) (w 0x30dc08289170f4e 0x82e15680b50a46 0x23c4548af50d49 0x148c61b8105122e)) (q (w 0xd84105863d0d8a 0xab42a880b5067a 0x46c16c85950152 0x23e0bf853302b2) (w 0x1aec0ac8b4b1011 0x38344788b4e8153 0x1aec2e485cb0b8a 0x198c30c8cb88237)))) (q (q (q (w 0x332c129845f070e 0x336c291855f0aba 0x2a408d820b8a62 0x56405a828d0d76) (w 0x23c2e5800b0b8a 0x22e429e88be8153 0x1404785cb0152 0x217c45440a98016)) (q (w 0x2c05488190ffe 0x23941aa883a8153 0x2a605487f11016 0x1684703811f19a5) (w 0x331c2cb411b8b96 0x45c60d83b1019e 0x25f208fc08f0b8a 0xe1c24d8cb90b46))) (q (q (w 0x18744cd8ccb04a6 0x47c40d88230a62 0x1405a811b0c02 0x47e047863d0152) (w 0x47c3f789c11011 0xf7c168411f8152 0x238c06f80d3067e 0x1ffc08b82951b8a)) (q (w 0x239a16cc0051032 0x16940678c410926 0x45c14a82d11836 0x47c402881f1136) (w 0x2c16c85cb0b92 0x35e2054c08f0152 0x227a08fc1c10762 0xb660ac811f0a7a))))) (q (q (q (q (w 0x334c5908325123d 0x168431e82d91016 0x46a16cc08f0b92 0xb640478159023e) (w 0x14c4456411b8152 0x14f4454411f851a 0x23c2e2840485b3 0xcf447d883a867b)) (q (w 0x206216cc2ad05b2 0xb644058823023e 0x2a404785c502b2 0x374c473411b8236) (w 0x344006849d1876 0x30dc00f83670a5e 0x3608b8131026a 0xab405a85331921))) (q (q (w 0x2a408d881d1036 0xc9452580d881a3 0x22c441b811b8382 0x22c208fc5a10b96) (w 0x46e08f88310236 0x46c2e284051511 0x375a08fc159011e 0xcf608d82d98382)) (q (w 0x56419e811f1515 0x47e06880a9011e 0x22c42d088ab0019 0x1bfc556855e801b) (w 0xcfc02781d90936 0x321461e84d1099a 0x225c2d0833d822e 0x34299808f0b9a)))) (q (q (q (w 0xab404780b51162 0x30f42d284d0801b 0xd8e0478533022e 0x228445285330679) (w 0x340e08dd706c6 0xb64545400d82b2 0x34408f800d117e 0x1404781590152)) (q (w 0x20c42e4882e801b 0x360bf800c8153 0x3463d385cb0f55 0x5cc2988e410415) (w 0x1aec5e78e0d1c0e 0x2d405483b9051a 0x3404785c502b2 0x3a2c48f411f8c7a))) (q (q (w 0x82e35d88bd05ba 0xb6624d8e4b1971 0x15746658253070d 0xb640bf853119b6) (w 0x20c43f8883b0a62 0x1a1410588251066 0x36743b985970cee 0x2d408f86010762)) (q (w 0x3404785c502b2 0x9e4647411f8c7a 0x33dc41d420b8e7a 0x23c2e2800b0772) (w 0x47e0ac800d023e 0x34ea129c0130735 0x23a404742d981b6 0xc2c15c433d823e)))))) (q (q (q (q (q (w 0x6bc571880901b6 0xc040678bac86c7 0x2d8c3538cc703b6 0x19f440487af032a) (w 0x1a9c0678e5886cf 0xd9a1efc67d198e 0x35e42cb836315c6 0x23c2e283b11b3a)) (q (w 0xcf4300811f001a 0x76c0fb436382b2 0x372c18e89731b86 0x56419e83630382) (w 0xc76006808f0b8a 0x194c327433d8016 0x7f45268ddb0816 0x18402a8a0b0206))) (q (q (w 0x31b448b868d1c06 0x12fa1b1c1e30542 0x36fc70987bf07c6 0xd8c25280f1149a) (w 0x171419e8a490d1a 0xc7408f8361011e 0x20c208fc159001a 0x305a18ec8370b96)) (q (w 0x28346b7433d820a 0x38ac06c860f0d0a 0xd8e4588e310386 0x19e462080bf01f5) (w 0x8641538d6f05fe 0x41449f81a714f2 0x5340c580db0262 0x183c45e83b10ee6)))) (q (q (q (w 0x19e40a98c4086cf 0xa9c1c08d6f05fe 0x69c06c821903e2 0x22f46ff893f05b6) (w 0x278426641f18656 0x1314202cc410926 0x33c60844cf820a 0x3440f88105099e)) (q (w 0x10bc1b1860f06ce 0x171445883b10ee6 0x564047800d023e 0x6bc1ef41f1898a) (w 0xd9e2cb859f06c7 0x22c41d88773085e 0x23c00681f10b8a 0x1b420f8c159023e))) (q (q (w 0x6dc37786c710a2 0x90414b8299022a 0xad40988e050572 0xc2c06d837106d6) (w 0x34407a8cc6899f 0x740e180d9099e 0xec43b9842f1522 0x6542e2800d1162)) (q (w 0x23c08f81f1063a 0x391409b44fb82b2 0xc2c06d84cf0a7b 0x1a1c1e382b6899f) (w 0x2cf4172458f8526 0x31022d1c6790cfe 0x163c0ca85a31b7a 0xb9422281f88b1f))))) (q (q (q (q (w 0xe74082806703c2 0x33c0778131026e 0x19dc3428591198e 0x1b5c0ed858e888b) (w 0x3640d785510d8a 0x2a4426780d1088a 0x7c418e819509f6 0x341d88773085e)) (q (w 0x47c04788b10b8a 0x33c20240d182b2 0x65406881050262 0x131445881f1063a) (w 0x10bc1b3808f023e 0x56445883b10ee6 0x47c006808f0b8a 0x39dc1ac8e7481a3))) (q (q (w 0x20dc2e6882e83e3 0x5640058e8106cf 0x47c04780d1001a 0x345718a88801b) (w 0x2a006c11f011e 0x34047cdd70382 0x1f7c006c15901a2 0x149c1bd8e8481a3)) (q (w 0x72c08fc111173e 0x153a0acc00d1b06 0x24ac13e86990c62 0x5cc4fc896c8397) (w 0xdee35c8caf0fda 0x562202c4f11465 0x7220acc0d106f6 0x34ac3f640338066)))) (q (q (q (w 0x31a20acc1590fd2 0x29fc65d437b9b7a 0x1641f944459012 0x5643f1405987fa) (w 0x29e41ba8bba82b3 0x30e227dc6870cf2 0x163e73c83250756 0x360c0ac806f1059)) (q (w 0xfac2a7406f801a 0xa34262814b04b6 0x47a1f5c45902b2 0x1be037800d1b06) (w 0x342d1cd2b1125 0xb2635682c88b4b 0x1bc00685a3111d 0xb261648cbe8b47))) (q (q (w 0x11444468d2b1469 0x34ac1eb45a79446 0x1af42c7462b855a 0x18ac6e8458f89e2) (w 0x215c06785a7033a 0x163c22286bd09e2 0x111603781590b46 0x111441b8d2b1075)) (q (w 0x874534406f80de 0x168e0068892888b 0x1ae408f45a795c6 0x134208fc06f0b4e) (w 0x2f62315c1150782 0x216c0f4449d893a 0x214c0f4c1891942 0xd040374641822e))))))) (q (q (q (q (q (q (w 0x1a5c64984c08c9f 0xabc58e820d073e 0x33c65a8cb70362 0x15d467d8b5b0676) (w 0x15d443783911166 0x22e4037811f1162 0x2edc65a420d823e 0x33ec5ad833b019e)) (q (w 0x208c40483910542 0x21bc327820d1172 0x47c45888610aea 0xac465a420d80de) (w 0xdbc1b58b110606 0x15d40be8cfb16b6 0x22c443088b90722 0xabe106806f023e))) (q (q (w 0x1ebc1c8c19b0281 0x228c0f484f10f1e 0x149c0e888b91166 0x45c4298c8505a6) (w 0x36f449a41e990c2 0x1ebc0c4836b0602 0x7a441188090b2a 0x1bc2d1820d055e)) (q (w 0x47e44f811f1162 0x47a0f4c189099d 0x2f2a037c06f15c6 0xb2c2da411f8012) (w 0x1ae408f420d9402 0xabe35e8632823f 0xb2e5fa868301b1 0x360c5a744cf8382)))) (q (q (q (w 0x168e41685dd0c02 0x342d185a5111d 0x168c57188928b47 0x70c16545a3801a) (w 0xab441d82cb9a32 0x11f608f847c8b4b 0xbec2d584c70591 0xb4423e861b041a)) (q (w 0xb1c08b829511ca 0xf5a106c5a30b4a 0x34ac41b881f1b6a 0x47c15685a5041a) (w 0x133c3f8420d8b46 0xbee15782ca8593 0x1bc2d1820d0592 0x46c165420d82b2))) (q (q (w 0x168c08f820d063a 0x168c1bd815900de 0x2d9a037c06f02b2 0x46e42f88191b6a) (w 0x8644698b5f1031 0x1a6c0678df91222 0xc454c81730d02 0x46c3ff8d65064a)) (q (w 0x22240ac86bd1152 0x47e0378895001a 0x20c4571806f1151 0x47e037811f041b) (w 0xabc3ff811b1151 0x340378889023e 0xdec418411b82b2 0x1bc444811f0236))))) (q (q (q (q (w 0x72c1f5411b801a 0xa340a58b9f0992 0x17140ac84c51162 0x1bc44486bd0236) (w 0x22240ac82fb001a 0x1bc106800d00de 0x46e0ba813480df 0xd644eb411f8222)) (q (w 0x205464a889282b3 0x20b4068800b1d02 0x1ba006c00d00de 0x169c00640d18016) (w 0x19e42ec8c98801b 0x2a7c16141cb8d06 0x31dc4b9420d8d4e 0x32106c20d0f82))) (q (q (w 0xabe06887d518d6 0x1a0c25183ab0419 0x130c33c867f0d0e 0xaba106c4f1097a) (w 0x84c39e42af93da 0x1ae4245820a8593 0x313c4a5420b8bb2 0x1cc08183fb08e6)) (q (w 0x3e43ab83d303ca 0x82c2c7820d01e2 0x3403785d909e2 0x34b2105c2af01a2) (w 0x1f02106c1e30d1a 0x36f427884bd0396 0x3403782af0416 0x32041e983f28397)))) (q (q (q (w 0x2fd44fe80f10736 0x71c00684f114e6 0x165c047860f01a2 0x15e46eb83b10ba2) (w 0x3862006c06f0396 0xd3435a406f9286 0x17642df408f8d2a 0x149c35b40d1879e)) (q (w 0x72e16d8945066e 0x33c0718bf710d9 0xabe3168a7c8417 0x5a60b381690261) (w 0xb72165c4ef19d5 0x25cc01681db1bb6 0xb2c3a28a9b150a 0x1f94150868f0f72))) (q (q (w 0x17ac0b486b28597 0x200410585230bce 0x21f445988af0596 0x149c595420b9036) (w 0x148a105c8b30416 0x82c44588b30a72 0xbee55482d08597 0x31417b81550285)) (q (w 0x261a18ec6a5018b 0x128c34c848b17ea 0xf5e735888086f7 0xfae34c841310a9) (w 0xc040aa8c0d07ad 0x2d40b986990d4a 0x159c24681a10916 0xad21ebc56b06c2)))))) (q (q (q (q (q (w 0x26fc4098c8713d6 0x2d40b9830106ea 0x1b4c72f883e88fb 0x1924021806b04d2) (w 0x204a134cc87026e 0x24fc3ee44c7936a 0x19e428780c5098e 0x399453c837508fa)) (q (w 0x6744d087f90f42 0x5cc34c882b1256 0x1fba23ec0b50ad6 0xc040d782b9136a) (w 0xf9435289870b36 0x268433b868f07ba 0xc7449584e309c2 0x122c2b581730342))) (q (q (w 0x311c18ec567091a 0xf5c23e84a7181a 0x1aa21ebc56b0d32 0x15ac18e815515ba) (w 0x172c05a878108be 0x1e2c3c3878f0c36 0x29142b3848b091a 0xf5c3c084a7181a)) (q (w 0x2d42b38699091a 0x20a4006882a863b 0x2194675881087af 0x1fdc06d8dc710c6) (w 0x1e7c0a181a11256 0x15ac28782f702aa 0x159c18e848d06f6 0x55634c86a50602)))) (q (q (q (w 0x6844958dc70fed 0x39ac41443dd8f3e 0x1dfc0b983dd033a 0x55425388650602) (w 0x21c42b586990d4a 0x159c245848d06f6 0x43436a4155863a 0xb9218ec40d020e)) (q (w 0x13bc0aa406380c6 0xf7635e837b8a92 0x1fe21f2c4fb0d49 0x73223ec7f7016a) (w 0x133e0fe81f50b26 0x98431a8bcb07dd 0x28342678073012a 0xdf453c81db127e))) (q (q (w 0x1a94350832906ea 0x1a6449584190d1a 0x148e0cf83dd0d7a 0xaa42678073024d) (w 0x76c49f82dd141a 0xca41ba837d14f2 0x49e49586a50d42 0x1a6435e83dd0fba)) (q (w 0x164e00687da899f 0x49c26785a3816a 0x49e1ee86bd0d32 0x49c29185a30fb9) (w 0x2d43a9412787ba 0x28f43ee44cf801a 0xf7609383dd0d7a 0x168a291ca3d0fb5))))) (q (q (q (q (w 0x1af409383dd147a 0xf7600687f6824f 0x148e00686bd0a45 0x1af41dc83ef0295) (w 0x168e488838287df 0xc943e68aa11add 0x2f43ed85a58542 0x67435e8b1b1666)) (q (w 0xf722d3c00d0a46 0x1e7c0b985a7182e 0x342918111033a 0xb7433a8a3a87bb) (w 0xe0c18c82911346 0xc9435e81c5117a 0xa463e78b1f0542 0x2d143ed452398d6))) (q (q (w 0x35bc170820f03de 0xaa400a868f0242 0x137a0f7c3dd0fba 0x293c6f645a78792) (w 0x1f742d5c4a109d6 0xf740f787db0256 0xca401941ef8a46 0x183421f86a90b3a)) (q (w 0xce35e847f075a 0x2fd221fc54b1651 0x148e35e8a3d09f6 0x183c34d88bd0b45) (w 0x1af429186a90d4a 0xcf45d2452383de 0xcdc359861b10f6 0x1a4434d89110706)))) (q (q (q (w 0x1e8435288850d02 0x1af451e817316ee 0x148c0f783ef1102 0xcf449f43ef87ba) (w 0x1fe41f7837514f2 0x28f40b98b770f42 0xcf61ee81ef0d7a 0x1f347418e710a75)) (q (w 0x7bc35e833d064a 0xee45678e78867b 0x621f7c6bd064a 0xb7c2a58375159e) (w 0x16ac154812119d6 0x2b1c1f78b77147a 0x148c19e868f09d6 0xcf60f781270d7a))) (q (q (w 0x19fc35185f51639 0x2a3c47784df10d6 0x13bc03c83c90076 0x31241dd854b1986) (w 0x49c35e839f159e 0x105a1f7c8690d1e 0xfd45cd852380f2 0x152c67584730792)) (q (w 0x22f46d183828b3b 0x167462486a90c22 0x1af409383ef09de 0x312430686a887df) (w 0x2e6c67587528b57 0x152c277859d076a 0x1af409383ef0b56 0x76c5d482dc87df))))))))) (q (q (q (q (q (q (q (q (w 0xfbc180837514f2 0x1e7c34787f701b6 0xfbe35e8a3d16ee 0x1f3459981211add) (w 0x2ddc1f7859d8542 0x7bc19e88650d1e 0x16720f7c6bd07ba 0xd640a3433d8d1e)) (q (w 0x12a409082df019a 0x1aa20a3c68f0552 0x139c27283991b3e 0x1af4347812709de) (w 0xf7433f83e487bb 0x1ee416f8d6f06ea 0x2ddc0a38a3d0d1e 0x29e21eec1270d7a))) (q (q (w 0x1a941f2c375127e 0x1af451e83dd0d02 0xa9c16a85a287bb 0xe0c17f891085ab) (w 0x7d4033812e87df 0x22f41bb82d70466 0x28f40b986a307de 0x4140938b77028a)) (q (w 0x3372097c6bd05aa 0x148c16ac01b182e 0x1aa4308823303ea 0x24441c188bd05ae) (w 0x5cc093812f0d36 0x1af45bb89a1147a 0x2ddc0a38123020a 0x4be1ee81270d7a)))) (q (q (q (w 0x159c22784370025 0x34431a43ef89be 0x25400982610c0e 0xb5204ac3ef0a96) (w 0x5cc04a84170822 0xb743428cf109de 0xdf453c84fb03b6 0x414091812f06ea)) (q (w 0xcf407f814707ba 0x1af45bb8a3d0f9e 0x1a3c0f784ab024e 0x24441be8cec812b) (w 0x1ea4359412f86ee 0x2f42d241478c36 0x393a16acb1b1666 0x17142e688810916))) (q (q (w 0x184445e433d8d7a 0x29840e786a905b6 0xf14220844b16ba 0x1cac43d857518f2) (w 0x1b4c365893b0dfa 0xb1c35e80110166 0x29a21bac841024e 0x3174134887b013e)) (q (w 0x21042fa8cc11102 0x221460b8107020a 0x22f410d86a904d3 0xdd40a2812f0706) (w 0x305c0358069020a 0x82c093833d026e 0x1e0451e8173058e 0x2ddc3d080dd0f9e))))) (q (q (q (q (w 0x1912097c0b50d7a 0x186c2fa826904de 0x69c43d86a30b96 0x321c09b81051ac6) (w 0x21e42ef891f1102 0xb1c1058885025e 0x1f3c3c08a3d02e6 0xb543fc87a101ba)) (q (w 0x2d435e84ab16ee 0xf92097c09503de 0x5cc06e812f134e 0x2545bb8a3d0f42) (w 0x2560f780b50d7a 0x7bc097c0b50fb9 0x13bc2d34145812a 0xdf435441a78a96))) (q (q (w 0x33ac5ca839a8417 0x11cc1e481a71736 0x9a62a5868f09de 0x4c40bd8c870ee1) (w 0xb561ab8dd884df 0x21fc19ec4ef087d 0x1af4148803306eb 0xce0a28095024e)) (q (w 0xa460678b1b1341 0xf3c3f185751b51 0x19fc62d43dd877a 0x1bf41ee856307ea) (w 0x1ac08281070da6 0x4dc098806700d2 0x11fc3eb87e10eea 0x674019829106ea)))) (q (q (q (w 0xb1c35e8173033e 0x13bc3478095024e 0x2f12019c1ef028a 0x21fc0f7c4ef0a96) (w 0x49c35e80331446 0xce0a284ef012a 0x363c1cb8b571ac1 0x5c00c8013170e)) (q (w 0x82c3db429189de 0x288c6c38bd30c0e 0x1af42e2826910fe 0x5142778095024e) (w 0x4bc3ed40338066 0x2d7405a8c48812b 0x137c34185c2824f 0x1a0c26f412f8d16))) (q (q (w 0x82e1cb8ac6828b 0x331462480170032 0x15240aa4375890e 0xfbe625876c87bb) (w 0xcc09244378066 0x21fc2b28d648897 0xf7409284e50cea 0x113e19280330d7a)) (q (w 0x1f64227844b09c1 0x1d9420b84ef086e 0x1af427783dd16ae 0x112e4d08130886f) (w 0x10dc227c43f002d 0x10de35e84ef07ba 0xf7421b844f0735 0x112a21bc6bd09de)))))) (q (q (q (q (q (w 0x7d43ed819d02e6 0xca4192837d039a 0x17c1fa8acf075a 0x11fc62f810500aa) (w 0xf4427786bd1446 0x13ee33a8ab0889f 0x268409b45238d42 0x288c0ce81730fb6)) (q (w 0x19c62f84fb0062 0x148c21c83f500e6 0xf4423f84ef0d7a 0x10de21b8411089e) (w 0x139a21cc0190026 0x10e2227c1ef157a 0x10e627786bd07ba 0x10e427786bd087d))) (q (q (w 0x1394282854c8a47 0x188435b450589c2 0x4841cb45638a6a 0x7c09845658246) (w 0xf04690401f826a 0x116c04b41d383a6 0xf0655a88aa812f 0x4c409b80431629)) (q (w 0xedc25d445b977e 0x10c011896a876f 0x4c409b84b50962 0x11402385b28b3b) (w 0x2fda2d1c791026a 0x48406645a581ee 0xdba066c4a90552 0x11466c45a7961e)))) (q (q (q (w 0xb4c00f81350536 0x169e55c85a7059e 0x16ae1cc839b09bd 0x183640980b51021) (w 0x17fe385875f0bfd 0x2e02308c465155d 0x2f9c1c4862d854e 0x2d400688668c67)) (q (w 0x194e50a8e148c9f 0x19563fc800d08f9 0x1d2232bc343197d 0x17843a446818bb2) (w 0x1a8624c84b08d2f 0x43c2d340d781ae 0x1c0438782728d47 0x1c0e1a68b548d5b))) (q (q (w 0x1cf62d88bab0b5d 0x1d0e0d989ff1459 0x4ca3afc2711a7d 0x6ac1fa4767808a) (w 0x13b425d41ab89be 0x1d223b9c39b072e 0x9b4351477f9b42 0xe343a2834306de)) (q (w 0x340a351c76502fa 0x24cc35b876f0c32 0x1e2e3a48399073a 0x16ac29c84ef19c9) (w 0x104420b841d0a4e 0x1a8c3b6868f0eca 0x16ac1a4878a8b57 0x1a8c3b6868f0eca))))) (q (q (q (q (w 0x1a8e29c8ce48b57 0x1a3c3c5c3550ed9 0x35407086d28f83 0x16e412d86388f9b) (w 0xe6434087cf8b7e 0x105c3e0863d073a 0x1fe6396873c8d03 0xcc3c5481d8e6e)) (q (w 0x107420b85ab15aa 0x1a8c3c5c7590822 0x212620e8411082e 0x332c58b801f1649) (w 0x13c0bf81310aba 0x282433386930b5e 0x13a408288490fce 0xe6c1cc838d0e8a))) (q (q (w 0x1dbc2e5861b0f82 0x105c3c58ce50d02 0x1e2c2a6841d0822 0x2b52340c417083a) (w 0x107420b85ab086e 0x263a3c5c7590822 0x10443c58ce50d02 0x1a8a3e0c41d082e)) (q (w 0x107420b84110f16 0xa84484876c8d47 0x1a2c2e18689039e 0x24cc35b876f0c32) (w 0xe743e086910d46 0x1a8e340839b0732 0x1db23e0c2231aa9 0x1dbc30d868f1582)))) (q (q (q (w 0x10dc67248498d16 0x16ac56a87591092 0x16ae208841d082e 0x13a4082817f1199) (w 0x1f642d5839b0732 0x105c3c58ce50d46 0xad2424c41d0822 0x12c431189bd0f82)) (q (w 0x231435b89c90d2a 0x38c42485270d6a 0x1a8c3ec838d0e8a 0x1e2c6728aab0ac6) (w 0x1a0420e8411082e 0xe5c563854c8d03 0x1a043a9841d082e 0x1a8c27684de8d47))) (q (q (w 0xe642d586810ea6 0x1d622d5c7650736 0x10742d58b5d099e 0x3142267c411082e) (w 0x152462845ab8a96 0x1afc248841e8d03 0x124606986ca883f 0x1a8e5c38013099d)) (q (w 0x1e2e23f8c810032 0x38523e0c0b51175 0xaba424c2bf1366 0x9ec18b42af87aa) (w 0x35bc153821884f7 0x214e06d891290a3 0x2b9242fc09b10e9 0x39bc0f6486f8242))))))) (q (q (q (q (q (q (w 0x1a2c1ea8a0e911b 0x22a47038c9c87ab 0x22b630b8db29147 0x1ebc4298ba51045) (w 0x2e2c07780c11012 0x1a2c27283d90eca 0x12e401d84a1035e 0x227c0d788a315d6)) (q (w 0x21d442f87ed073e 0x214e4ec8aea8973 0x202407b87af02ea 0x4142b288231132) (w 0xec57580cf0972 0x13b443a8bef10ea 0x15e442544b990ea 0x39dc1538dac9097))) (q (q (w 0x12945cc485f83c6 0x12fe25284be9133 0x12e4442800d1175 0x8c421d44b990ea) (w 0x10ee2a4832c8463 0x3582451c28d03ed 0x3c425e48d3879e 0x87415c48e5894a)) (q (w 0xac471f48e9843e 0x23de3058e3691e3 0x23ee5ab83c90025 0x3443ec82ab1359) (w 0x39467e868b1bfa 0x2a1c3e8842f0af2 0x18f423e80d18b8a 0x18f4580842e81cb)))) (q (q (q (w 0x121c23d8cdc8557 0x245612f821888fb 0x2df4492c6931411 0x1cb6395872d0e2a) (w 0x24b656f8b171039 0x2b2a3fcc7f90e09 0xdac175826d04ce 0x3c07d493198ae)) (q (w 0x289c71a8cdc927f 0x5ec3bb494187ba 0xf740b9857108fa 0x198c11b891488fb) (w 0x18ea48ac2f30cca 0x337232dc65b04fa 0x8745ff4943887e 0x25fa4a2c5f914d2))) (q (q (w 0x1f143ff495d8516 0xe0a4b5c3bd079e 0x196c332462d8c5a 0x19960c987768cb7) (w 0x9ee50f827b0509 0xc62142c48117a1 0x337218cc27d14f2 0xf544698a450756)) (q (w 0x26c706497f8942 0x1a224bfc4eb12fe 0x2f406084e30a0e 0xabe34582ae8183) (w 0x4d2271c193026d 0x19c03d87770326 0x1284480810516de 0x123c5fc8776930f))))) (q (q (q (q (w 0x2c04293898708be 0x26c5438e0d0fa2 0x15241db498789da 0x10bc54382ab07aa) (w 0x1fec275897f100a 0x362155c4a1130e 0x14e42ac40d98386 0x17c630d85f0876f)) (q (w 0x2ec24bfc5e10fa1 0x361c66e498781d6 0xfcc1ee8e0d0792 0x122c27786b911a6) (w 0x263e32a80d10b8a 0x247a4cdc9811011 0x116a4d6c6bb14f2 0x1fec28c89cb0a6a))) (q (q (w 0x20041b88263104e 0x268418087fd0b8a 0x1e540c482ab0fee 0x1f4434587bf131a) (w 0x19540688e0d079e 0x117c4c049a19012 0x1a9c32686a49367 0x20240ca8980937f)) (q (w 0x27ae0ca89f493af 0x73c4b0c9610fdd 0x2582427c5bf109e 0x40a4b0c1cf03c6) (w 0x213c4b0867d137e 0x17144eb89eb0aa6 0xf3c34587d101a2 0x383440486551342)))) (q (q (q (w 0x263c5678b968aa7 0x1fec6c2848b09de 0x3942e289a10aa6 0x38341e780d10556) (w 0x398c3f745538caa 0x1efc53c8e4f0cc6 0x209c3fd86bb0d16 0x1f442a987f1051a)) (q (w 0xf3c15580d10b8a 0x1efe70688090caa 0x1efc24786651365 0x1fc414688270ff6) (w 0xaac06885c50aa6 0x202432a83cf0fa2 0x39cc66e45539c1a 0xa164d682850c62))) (q (q (w 0x154c2e286bb0632 0x266a318c65501a2 0x117c2478777032e 0x2c2c3fd86310fe2) (w 0x199632a855301a2 0x1fec3dfc5391a8d 0x202431887f11616 0x1804332865f0c32)) (q (w 0x171432a80d10aa6 0x1fec6c2837a8ccb 0x6844a0437b8caa 0x1fec6c284ef0dae) (w 0xa3c31882ab01ca 0x3442a987d104f2 0x2022072c6650caa 0x3940cb82ab92ce)))))) (q (q (q (q (q (w 0x98c3e8828f0eee 0x34431887f10cca 0x1aec18c40d18caa 0x65e04d865481cb) (w 0x1a6c0c886011aa5 0x1f441478dc30eee 0xc6613180e50fe2 0xc6458581850ff5)) (q (w 0x18c629c87fa8aa7 0x9ac332c4470f7d 0x2cb4665855f15ee 0xaac31e88010fe6) (w 0x1fec2a988091586 0x65c3fb83191616 0x2c2c3fd88090a72 0x1aec14241978632))) (q (q (w 0x176c18c81970fe2 0xa1653f8808832f 0xaae30c87b514fd 0x1af41ee8d871285) (w 0x237218cc65509de 0x213e3f785538a72 0x30224b0c5390d61 0x80c3e8498f8a32)) (q (w 0x1fbc333892d0ffe 0x2b0c29c8ac10d62 0xaac26288010fe6 0x3440cb88051012) (w 0x1fdc3f883190ff6 0x1fec0bf86550136 0x2022101c7f10632 0x14e45f443198a72)))) (q (q (q (w 0x112e087844a9337 0x80e10185df0fa1 0x80a4d0c539193d 0x13bc4d6c7fb0f7e) (w 0x20224d9c8090caa 0x19544d982ab8556 0xaac32a49b3832e 0xef42d742ab832e)) (q (w 0x275e249866d09be 0x15e42e8825b0b7d 0x18d431c868b079e 0x202415589ac8c6b) (w 0x1ffc1a485f0935b 0x2b2a4f5c3bd079e 0x2d54136826701ba 0x5f469389ed8262))) (q (q (w 0x138408283490a1a 0x1fdc6a3852713d6 0xaac40489ad18fe 0x65c40282031366) (w 0x65e06886551002 0x349c4b689ed0fed 0x137c250834902fa 0x138408288010d1e)) (q (w 0x195c3f742038caa 0x195427081050406 0x80c27786308407 0x19544b585270caa) (w 0x80e6a381970ffa 0x1f42155c04f19c5 0x18c60e781030bb2 0x29fc1e786191212))))) (q (q (q (q (w 0x1fbc1a186550406 0x73c49849ad8c7a 0x170c29581951566 0x13a427786830ff6) (w 0x186440087f309c2 0x29fc1e7868b0c42 0x1fbc1a186550406 0x24c64d685270c7a)) (q (w 0x24c4082863105a5 0xf3c30c87ef0686 0x195431e820314fe 0x1f440f1812e8c63) (w 0x186429c87fb09de 0x18f41018a7f079e 0x4be29386310caa 0x80c53f85450c61))) (q (q (w 0x9b40da45458c7a 0xd24693806f003a 0x15140908123099e 0x188c318812f165a) (w 0x195440087f30406 0x20240cb87fd01a2 0x1fdc2498e68825f 0x20220dac6550942)) (q (w 0x80e404853911ba 0xfd41bc84d305bd 0x40401c807715b6 0x1ddc22f81991b62) (w 0x1fbc18c899f0abe 0x1a94404896b0406 0x1ff40bf81b50656 0x4bc3f8863d032e)))) (q (q (q (w 0x12a4343867f0cf2 0x1a920dac6550942 0x43c09880dd0bde 0xcc35e87ef08fa) (w 0x1fdc0da87fb09de 0x1fc432a867f0942 0x288c66e41b5825e 0x1af41ee819d087e)) (q (w 0x1fda18cc65509de 0x1af423e8c5f0896 0x195401987ef09de 0x195429183198632) (w 0x24b21bcc12f0fe2 0x17bc4f3443f9586 0xe43fb81790f2a 0x5fc0d583b3006a))) (q (q (w 0x2d8450984cf00ee 0x2fac3f787770d1e 0x1ff432a896b11ba 0x202429c81b5032e) (w 0xde43fd812f0fe2 0x14b4142892c806b 0x1fcc3ff857502fe 0x1ff406884c51002)) (q (w 0xde43fd863d032e 0x195401a84ed0fee 0x176403d8ca4806b 0x1fbc5f587770fa2) (w 0x4bc3f888090aa6 0xd601a83790ff6 0x19543fd8d851849 0x251a097c035100a)))))))) (q (q (q (q (q (q (w 0x317c25d88fb1a4a 0x19541e887f70942 0x272c3fb84ed15d6 0x272c6fb87f68357) (w 0x5b20dac57b0f2a 0x1c046c08d0276 0x5342d981d51b52 0x1cdc37486fb036a)) (q (w 0x332c31387ef0e2e 0x23cc58b88dd15c2 0x15440c1854d09ea 0xef406888010fe6) (w 0xf3c3ff85750792 0x149c3bb81970ffa 0x6d632a84d509b2 0xc6435488b50fe1))) (q (q (w 0x23ec142c1730c0e 0x36141bd848b0ae2 0xd440281b50ff6 0x6d6404865509aa) (w 0x2aac50d826b06d9 0xd245708ccb0abe 0x16cc12488090a72 0x20043f988f3162e)) (q (w 0x15d41de803501a2 0x65c3fe83cf0ffe 0x19540da812f0306 0x399447d43198eee) (w 0x19540a685ef0842 0x201418c87f10d76 0x14e40d54319806a 0x6d409781831012)))) (q (q (q (w 0xc643ca87770caa 0x197c6c881f8825f 0x1f442f0828f00f6 0x23cc2d98619039e) (w 0x1ffc2ba83bd01a2 0x65c3fe8655079e 0xd4402812f091e 0x60e5708a1a825f)) (q (w 0x20146c282851281 0x19543fd84ef006a 0xd46c2837b1286 0x202432a87fb09de) (w 0x1fdc29c8bc08357 0x6d60d5865518be 0xfdc1cf85fd0965 0xa1601f80731baa))) (q (q (w 0x34ba18cc5390355 0xc4e189820115fa 0xc4c1b8826504d5 0x1c5457f87190ec2) (w 0x19942af8b2d0e0e 0x654561855f04cb 0xc6421188010fe6 0x195462f87f7036a)) (q (w 0xd40cb87fd01a2 0x335a0dac8090356 0x1a640d586a70602 0x145c2e083b684d7) (w 0x65c06881ab0ffa 0xc645e082648627 0x20043f981951302 0x6ac27a80350ffa))))) (q (q (q (q (w 0x996189819701a2 0x14e41a489b10d69 0x1fdc27684bb073e 0x129c13585f504ca) (w 0x34432a81b519ba 0x6ac40481970ffa 0x9964bf8b94836b 0x1f640bf855f08be)) (q (w 0x1a3c50985050246 0x201432a88dd0fde 0x6ac2a8812f006a 0x5fc0d5426b9012) (w 0x1fbc66087d08627 0x1e542f78c7d11ba 0x13b43fb83131396 0x6d43f8865504d6))) (q (q (w 0x20240d58035100a 0x6d60d588090a72 0x6aa135c3191011 0x2346ea43138406) (w 0xe7c2fe84b301aa 0x1f442f0807907ee 0x2bfc38386ed0eb6 0x332c4e58ac31086)) (q (w 0x1f64570855d0abe 0x484091817f0fee 0x137c27484ed020a 0x9ac18987ef0d1e) (w 0x195440087f31012 0x4bc0cb87fd01a2 0x6d423a84410356 0x31f2046c035100a)))) (q (q (q (w 0x6960d283e51982 0x1f6403c815707ed 0x182434f85f282af 0x4f46e1865f0cc6) (w 0x19c57c8011019a 0x55c00883bb07ee 0x1f442f08285034a 0x2bfc38380990eb6)) (q (w 0x272c56188430f2a 0x1fcc27684d70fee 0x154409787fd1002 0x11d42208419081e) (w 0x157c22c8035100a 0x65c068855d1996 0x6d432a880902fe 0x1f6209ec1ab0a4e))) (q (q (w 0x4f45098b6104ca 0xd44028475025e 0x213c0da8655011a 0x1fba046c1ab1012) (w 0x2c7209ec1ab0406 0x1e41fb839f15f6 0x10343ad82850fb2 0x15d440087f30e0e)) (q (w 0xa7c3a0846e82af 0x12c40c982ef016e 0x2aac56186730ab2 0x2de34985110a56) (w 0x235405b81570fa1 0x110409780d11012 0x1fdc254849308ea 0x15d40d586550942)))))) (q (q (q (q (w 0x201434183a30ffe 0x23433c81b5006a 0x4f416381970ffa 0xd601a880512fe) (w 0x22a046c5cf055d 0xd4403408b846a 0x13fc05c87c8806b 0x3460ca85e2816f)) (q (w 0x1a3c154812105c1 0x4f635d814a825f 0x52e03983cd1721 0x143a0abc015127d) (w 0xdba0cbc4bb1a4a 0x169c06881a5843e 0x1b020d5c1950686 0x87c2d341b58656))) (q (q (w 0xecc2b28b448407 0x28c234807e846b 0x37c248407f814e 0xbcc11582548147) (w 0x244a12ac1f5014f 0x9964f280df0042 0x17ea135c0db0f41 0x35ea142c6d10eb6)) (q (w 0x1b3214fc107021a 0x147a157c107021a 0x35aa177c5250802 0x24d2189c68d07a6) (w 0x32453142f385e6 0x298a064c0c305e6 0xbe417e8935017a 0x15e434680c90d12)))) (q (q (q (w 0x8dc4d440c98542 0x79c10c81c50b32 0x395a179c0c90af2 0xbe634682f30542) (w 0x7142cc82370585 0x71452d8218838b 0x32417985bb05f2 0x32615085790d1a)) (q (w 0x22ec179cae31071 0x1a340f58a1685f3 0x1d2217ec2a10af2 0x39b406482fd1c06) (w 0x133c3b440c98af2 0x1a341ec8d6a85fb 0x1f7400687ea8633 0xde60918a5686db))) (q (q (w 0xdee07680f305f9 0x1f6a064c5d10191 0x1a721dbc7dd042a 0x24da1ddca190426) (w 0xa9426743d9854e 0x71e16281c7057e 0xb421f2c12906d5 0x4da225c2cf1992)) (q (w 0x97404b446f82fa 0x97612f8638812f 0x2412190c3211bf1 0x129c340447d89e2) (w 0x129e27788d28923 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,77380587638373577205129385),(5,139103724535895),(6,16980287575),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,981897982155915292),(15,2147663877),(24,1139548159779283125),(25,139103321989303),(26,1474612),(44,1044953874766004359),(46,532369531816794499237045960839),(49,74356280566225577106915463),(55,2576145826153012237253676672466980),(63,44531429889935437517165440723790659588),(68,51682885427219),(69,918838238302544004),(70,1085494519158989007),(71,69825297080375),(74,139102583947432),(75,122608365469839),(77,15369691349),(81,1769950940997263366),(83,12819341489),(84,1035953271506542656),(90,16979255381),(91,2150170652589545835751205056823317),(96,609134811717862121814629720211),(98,103914654621847),(100,127008962437301),(101,9076622340864584368191),(102,968374535534575763),(104,572010483352567863),(107,50583239565331),(108,1031448573777354885),(114,1139543212245393585),(115,382838957232504861),(117,468430992672219143),(127,116560313417877),(129,1071984270166769830),(140,8855477612801408032937),(141,1946337288),(143,5838708744),(147,9335034403677772824780),(149,139103321989277),(151,118209782268051),(156,77380587521266241387331744),(158,139104395731118),(160,1013431976445870225),(162,9076820523440800456902),(163,4685981958661636341798),(164,35738289143837),(165,8449568166842706763911),(167,418865005472260125),(170,9445872500154973249752),(171,98966516703367),(172,9224241334949502181530),(180,6375858196),(183,571992890830938160),(188,53332622876701),(193,314470321470433562816240173100),(203,5071152112487018891551840580837510),(210,292768064733552672),(211,1108009217821393103),(212,224307217989731),(213,38387305919393554823045142),(214,756683909819277361),(218,9482707440955534319773),(219,1315106069726666756),(226,70126147164347284642439316),(227,8449455562004655816817),(229,65289927183391671882604654),(233,56630687752199),(234,1324087980348203014),(235,1324114369164197927),(236,1324114368627269638),(244,450407795855368221),(246,609136625549358428175966994566),(247,1153045214095073440),(248,70126220802705890685010056),(257,2150098845719594974887376522051606),(261,8302003224196970233988),(262,1040435979809628329),(266,6980034645),(267,3911101603527679991828),(268,12483674284),(276,1026918033095172228),(279,76473450461726243993059496),(280,108312969576589),(282,1040449725718372535),(291,30239925592079),(293,118761551667348),(297,8043730788922128744582),(298,7047507509406495703176),(302,131957436039359),(306,30240126795781),(308,1044958823038181559),(309,963856087936049173),(311,702640710263947284),(317,9445602261083425579153),(319,1085469776657350801),(322,33853944816854225549377580),(328,68010121102126211715170406),(335,32038969482774016138862596),(341,32039153918684608174850087),(343,218257487486980),(356,1153060609002528949),(357,7181353014),(358,486445941138726917),(362,69827176570927),(364,9076622334260735811613),(365,104465886920854),(369,1107989974220185750),(373,33539064520742),(375,1567305453124878364),(377,138551351042135),(380,16913006679),(381,14647012062340715954180),(382,131951194325124),(393,1044962122311065735),(395,106115557081245),(396,8560329705974398378119),(397,10804977684),(398,32039854985043497655132164),(399,252569087675446006927650267140),(400,869294245831614633),(403,1026924081684324520),(406,9076798003793396162710),(409,92369446150165),(412,508960089374457885),(414,140752589611215),(430,9076662876011016405140),(431,12819284141),(433,76473265976262312764678197),(435,1080989267780247616),(438,14363041960),(442,68010121102127861117100116),(444,1040449723704950919),(445,1080963426908545158),(450,1153060605781311648),(451,262471399174598936929398964252),(454,80273342496835),(456,1013431976445845649),(458,9298240002965606924421),(459,108311694327940),(460,109411205955716),(461,116008275722372),(462,124804368744580),(465,1108018014988288207),(467,1459212463857246212),(468,1459221259950268420),(475,117661972627560),(476,9335137974922383892649),(477,9298289548613520146631),(480,131948576833584),(481,1468229559387799623),(482,1468220762757849094),(483,125908377288725),(490,8523409190731657134287),(491,1139528366354497600),(492,860288146155643045),(493,1035945575865442438),(494,9445872500154771898583),(495,76473265976262312763760676),(498,292768064666263573),(501,1153060608935755995),(502,139104060399804),(503,6715272442052011352117),(504,9999933472),(511,1567305453124837404),(514,1139543211977121997),(515,4685909891720541642772),(517,626473529050466816413817823404),(518,15053020595190753755202),(520,112709740839044),(522,32040297616812779986280454),(523,113809252466820),(525,279805884492008677734298812444),(526,120406322233476),(527,1085491219751510161),(528,1139543210634780829),(532,4169459613797410512944),(535,1080990366486569012),(538,1044953874564694152),(539,9335065929423644672132),(540,9335065929424517562561),(541,9076811514592278274198),(543,1416251146015577968656245512340924378250756128),(546,4685981960860659458085),(549,10847144912743133528070),(551,1153045214095073300),(552,1153045214162182304),(557,32040260876468462656159764),(567,4362240008),(574,123709354033357),(580,72845344589573134576918664),(584,9076811514592278274183),(590,6308945939),(591,15052948535398095282194),(595,1085494518890553540),(603,70126147096801536703266948),(604,11073994836),(607,972894630654935187),(611,963870381587038228),(612,9445818464106471358633),(615,80273342496881),(624,999917878962077846),(625,53327656263688),(627,123709488226454),(635,70125667413868634723508306),(637,1130522268155822230),(645,633901773121796015282944852148),(646,8523358268),(656,1841981044291584004),(657,1139534415212937409),(662,53332421550112),(667,53331683303456),(669,1153060604975890604),(670,270245116848013317),(672,109407246131222),(673,1139538264443338957),(681,8523620407),(689,572019281593229374),(690,968382234062151812),(699,1040437629076996246),(701,15436906723),(704,3726688205987186515988),(705,2150098845719558045365482201071620),(710,1135033561142566982),(711,626470203840308021488094978217),(713,139099495915604),(714,139102516584605),(718,32039928803546090067722260),(721,3837386693625120030727),(722,1013428127954018461),(725,74357239914028594649227399),(734,1040456870329131143),(758,105007723020320),(759,1139514613868953628),(760,4685981958661636407358),(767,32947139744644019507281964),(774,1139528367697477686),(776,4169459613798752854093),(777,1080994217999302828),(778,1135039063399170220),(779,1135037413527748780),(782,572010484829118496),(783,4169432591651031146543),(789,56631157776391),(790,77380144655278989490184371),(793,42540285934636425535326247629790445728),(794,1080995317578129614),(795,131957436235950),(796,131957436039342),(797,131407076245678),(800,18777495633402585003076129154050408477),(805,125909182669013),(807,139103254085719),(809,869294245563146388),(811,572017630178107414),(813,633898146602654646518383493313),(843,1085495613099917444),(848,50583239294995),(849,8855419053362740609158),(854,32038895664264827462058000),(867,1751936540138848260),(868,436895898602283028),(869,1769950938648330244),(870,1787965337157812228),(871,1080962874132307989),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,1153060608197116061),(876,2435051291319650533380),(878,3318025),(879,3350793),(880,3318029),(881,118761551274131),(882,15089787958355189424134),(883,572010485097168925),(885,3318043),(888,3252517),(890,3350821),(891,3186983),(893,3252519),(895,3350823),(896,1769972931565568044),(897,69826370822199),(898,1783483730447679532),(899,14352044320389790793794),(900,1819512527466643500),(901,1842030525603495980),(905,3350833),(906,14499618272979467206722),(907,14794766178158820032578),(911,1139540463197888669),(912,2679109),(913,46733808074805),(914,3318085),(916,1085493419378909320),(918,6632662411320140293001569326694466),(919,3318087),(921,14942340130748496445506),(922,14757800630218742456338),(923,14610298737421724516418),(924,3318097),(925,3318109),(926,98531513050719486512644174),(929,3984965149811403816965),(930,80273342496875),(932,92368775725188),(933,1026900988382969956),(934,1031443076219117701),(936,262472305979671133941301526556),(937,954843394345042004),(939,864771401797632064),(940,138548264091780),(942,32946918338680239438708780),(943,62126769537041),(945,125908511531156),(946,80273342496894),(947,21441953300487),(949,963850593599782998),(950,819735405523927094),(951,1035908187637710950),(953,968391027672006788),(957,56631627399206),(958,657604719426961424),(959,7305734892194133737574),(964,69826370871355),(965,1080987620258488526),(968,56631627014151),(973,1777731),(974,4422080338314117699579800034803847),(980,554003234286264358),(984,139105000063037),(985,123709488226464),(986,130857387729111),(987,9335137996365679403184),(988,968374537145360519),(989,1008886589873487968),(990,1085494515534733448),(991,69826371133505),(992,8456429653),(993,869295345141883030),(994,572019281996062790),(995,59380540940324),(997,4362461201),(998,1824004582758588422),(999,74357793388417197140459718),(1011,4685981958661636603942),(1018,54429382639636),(1020,18279035134983241956655650267629731884),(1025,2251609936497483573855380341899308),(1030,8892375602351109079176),(1031,47833118335029),(1038,18279035134983241956673669065528148034),(1043,626470506219336878835851903152),(1050,53332153114679),(1055,2150098844208105591415719610859524),(1057,123314344747336099095494722),(1059,9445872482560639369390),(1060,574474000631290212953500205204),(1061,8560329707622524969126),(1064,9076667379610174193814),(1065,118211794436118),(1066,9445872513900076630220),(1067,77380587588826833606058132),(1069,1823994134915096582),(1071,70126220802709739915255944),(1073,32989040254996),(1079,968374535333118078),(1087,119860593524904),(1094,609136625549358428175966994583),(1100,972894630655205523),(1105,8892375584755768672420),(1110,5192920853160820820690142976377001),(1112,131956832239721),(1114,103912372183072),(1118,106115691372716),(1119,1080990366620786742),(1120,846776247090651269),(1121,51682885672982),(1122,69825297276990),(1123,6510272582),(1124,46733271195701),(1125,46733271162933),(1126,46732801212438),(1127,123616465476733269268643844),(1128,1071984270166614182),(1130,3837386693624248025165),(1131,99516809379987),(1132,102265387180181),(1133,441403896880578610),(1134,8523595831),(1135,51682885394454),(1136,55313042229327946379411543),(1137,34088551882774),(1138,118761551470739),(1139,47834259308599),(1140,29140346839060),(1141,972894631594729605),(1142,1130522268021465221),(1143,1040432130579267720),(1144,144295676136054666420131823484289392353308),(1145,495453140528439366),(1146,32946918338681888840368172),(1147,9445818460806594298029),(1148,1139543212245663940),(1149,119861197504711),(1150,8338793068526037368886),(1151,9076843046387410722982),(1152,1040450275608510614),(1153,69826371108947),(1155,47834460618772),(1156,572008833883758630),(1157,572024229194113079),(1158,1035953273654026336),(1159,135802303979668),(1160,106115355779241),(1161,30240126828564),(1162,77380144830929270763659440),(1163,1040432131384615062),(1164,139104999669869),(1165,1153060609002873020),(1166,262470492037476332793191841836),(1167,9445872508951535820988),(1168,103366241001619),(1169,117110606307475),(1170,572019281996005467),(1171,118210855846020),(1172,1107986125593690175),(1173,1153060609606557877),(1175,1153060607526084765),(1177,572019281996005438),(1180,1153060609002676412),(1181,1040432130579153028),(1182,4362526773),(1186,572019281996062765),(1188,46733808001044),(1189,127005405552775),(1190,72846562326919316090921136),(1191,77380144857964063808397509),(1192,70126220825214540153864254),(1193,67623522172948),(1194,8560158544446727987336),(1195,1080956829100482672),(1196,1010193228122421062063626649629),(1197,968374537145335958),(1198,8560158537849054044293),(1199,1085473624411127944),(1200,69827176546401),(1201,1044961022799683748),(1202,1139543212245655740),(1203,69823350833184),(1204,69825498456112),(1206,69823350931488),(1207,76171182117838041390874820),(1208,76171182140357687318487176),(1209,139100905971886),(1210,32989040255012),(1211,32040223973969267557703684),(1212,38387453542906633537437732),(1213,1031424932129874068),(1214,572010484829143110),(1216,69825498578976),(1217,2150158270771006118239079124811820),(1218,571992890495336480),(1219,3837386691972967055367),(1220,468430989786751023),(1221,34088551882790),(1222,139100905914525),(1223,69825498619933),(1224,8892344072204706979976),(1225,1139511323186667653),(1226,571992890495377446),(1227,436895898602479645),(1228,1085491218207924381),(1229,8523620444),(1230,633901471333153050184327495884),(1231,508960090515308561),(1232,8523620432),(1233,1153027620096827559),(1234,414377898519330836),(1235,10133700628),(1236,103366375415972),(1237,8560104498502420471974),(1239,46732935602212),(1242,3691249684),(1243,382843355278901268),(1244,1080949679992774677),(1245,99517749108884),(1246,46732801359908),(1247,1139548160853401788),(1248,572010484829003831),(1249,53332018651189),(1250,38387564205351728073662512),(1251,122105677222655503794348064),(1252,69825297104947),(1253,436900846605959197),(1254,53332622934045),(1255,70126220757660545743331415),(1256,1139534413736411296),(1257,3691397158),(1258,1040437078246555702),(1259,609133602681357481412095959123),(1260,9999482902),(1261,1040457421158686884),(1262,6715317457704702353462),(1263,30240126844950),(1264,14362091615),(1265,8560320698775210991749),(1266,29139205685253),(1268,29139205799955),(1271,69826371108911),(1272,9224480046622218576019),(1273,9076811516241478590614),(1275,67625669918740),(1277,69827176415297),(1280,4058752127208035762198),(1281,819740899793092629),(1282,954848893044170884),(1283,32989308690452),(1284,572024230469492830),(1286,14362534021),(1288,9076811514592278274246),(1289,972895730301067411),(1290,106115557138606),(1292,131957435981998),(1293,314470321470415540720478142508),(1294,1040435979809603719),(1296,4686026999605779816518),(1297,1153045214162165920),(1298,1153060609606516845),(1300,9445746396066469306528),(1301,609136323133165828765366542398),(1302,454892702778163205),(1303,16912212055),(1304,16913186911),(1307,9445818439364976763040),(1308,1040435979809603759),(1310,9445872482560169549984),(1311,103366240837765),(1312,1139536613564719249),(1313,8855473099851636269140),(1314,127008694296791),(1315,9076843046387410083975),(1317,124807187701924),(1319,123709488275589),(1320,9445818464106740195504),(1321,8302021240249378193558),(1322,8892344059559316725920),(1323,1040432131183132807),(1324,69823350874141),(1325,1108016912255041711),(1326,1107986125795221654),(1327,9335183005420965167254),(1328,495453140528439334),(1330,8560329700476370092167),(1331,55313890842610679671480414),(1332,572019282331623472),(1333,1107986125593821247),(1334,9445602261084432236694),(1335,72846082459336082153635976),(1336,77380587593332631719485585),(1338,972894629648466067),(1339,8892371098751481725064),(1340,139101174472878),(1341,1135011022027219100),(1344,508942496181780497),(1345,959366238378991749),(1346,824258248953725061),(1347,1080989266974941236),(1348,131956697186409),(1349,1080989267109158966),(1350,138554573095017),(1353,7785350250756039655556),(1354,47833453936695),(1355,9224480048822248685746),(1357,103366241173637),(1358,53332018757661),(1361,382843355748802580),(1362,9445872501801958678696),(1363,7674638256168252833801),(1364,1787965339640979460),(1365,69825498669118),(1366,123314603042287727034376258),(1369,18777495616067495112125664433872830493),(1371,626467786025566774630070681732),(1372,4161200147),(1373,1071984270166909094),(1375,53332421550148),(1377,572010485097603104),(1378,5704515603),(1380,140754468757692),(1381,32038784983802034472189980),(1382,959366236432547907),(1384,572019282063188035),(1385,69822218338743175975985174),(1386,981897982156210240),(1387,69822679752751),(1388,119860593524862),(1389,7674638256169058181253),(1391,508960089911697440),(1392,8523595835),(1393,8523538497),(1395,4161200178),(1396,76171182081789450612244640),(1397,14430150804),(1398,7932955736241568268438),(1399,572024230267822139),(1400,1071984270166999255),(1401,69827176046639),(1403,69825296998447),(1407,277330608654923736974124138512),(1408,127008492937429),(1409,3099395315889445421062),(1410,1108007568553975958),(1411,58830852235300),(1413,1139543212245655728),(1414,1135025315879510148),(1417,5839044627),(1419,3837386691975785865248),(1420,106115557138460),(1421,1139516820879220884),(1422,486445941273698372),(1423,1139516820879220900),(1425,468429892825489444),(1426,2150165702038093121384051967574020),(1427,752158319288533062),(1429,8523702366),(1430,69825297129531),(1431,141295700803648),(1432,869294244891885596),(1434,1004372544080191591),(1435,468430992873545735),(1436,1022376496021151780),(1437,103908211408928),(1439,572024229395554336),(1440,108312969494662),(1441,8275485590897981956027835883208736),(1442,127008023158934),(1443,968378385771700374),(1444,9298118379386046660742),(1446,972895727079120967),(1448,869295345544364060),(1449,35737349513248),(1450,69826370846779),(1452,1044953874094424145),(1453,745559),(1454,981902380337037398),(1456,972895731106373767),(1458,959372835784401053),(1460,549710667369743584149977751590),(1461,70126220933327874010955926),(1462,8560329700476840444040),(1464,571992890495352854),(1465,53332488609824),(1466,16912228447),(1467,9445746381770603176093),(1468,47832446959624),(1469,122408425186410819356295234),(1470,119688342092277903713206338),(1471,9076883579334148350118),(1472,132504104681649),(1473,3763487110841554223108),(1474,869294244891959444),(1475,1080983771162443888),(1476,3984965149814424215629),(1477,959376134184804486),(1478,118211795656837),(1479,8560262142083711697029),(1480,8449568166842102784136),(1481,8892375597402098376839),(1482,1044953874766020741),(1486,131957436063918),(1487,1153054010859307221),(1488,1031430430090764457),(1489,3837386693622905561120),(1491,549493036985049138),(1495,463906499438460975),(1497,17614360195764928077450771906454241284),(1498,468430992672694351),(1502,88255422209552704338296836),(1504,436900846606229533),(1505,100616454529047),(1507,1035950524204638342),(1508,1153045214564884687),(1510,1153060609606951141),(1513,131956697530473),(1514,47832312840221),(1515,51682885673015),(1517,8412530547011919970436),(1519,131956831748201),(1520,3689691127350883926025),(1521,9076770979996407218326),(1522,959366237707739270),(1523,74357424264358147099312296),(1525,69826572460049),(1526,572019281391935567),(1528,11275083871),(1529,125908578640082),(1530,125909182619858),(1531,123709488275604),(1533,69520245214845237038596230),(1534,9445818463007429894320),(1536,9445818456959444770976),(1537,52232909922324),(1538,252566065286988412263367589892),(1539,5704802357),(1540,69825498677277),(1541,972894631594532997),(1543,118761551708293),(1545,6510010388),(1546,5839167517),(1547,29139205857302),(1548,53329870954518),(1549,53330676203540),(1550,9076770979996205965462),(1551,62128917299217),(1552,712771),(1553,118761551274117),(1554,1153054010859307223),(1555,1085491219550183581),(1556,131948576833616),(1557,4161200181),(1558,571992890495377430),(1559,1040424433796546693),(1560,7969952820925654245509),(1561,572004985794388021),(1562,42540184500304883287636205883685912752),(1564,9445872495206566756540),(1568,125908377288852),(1569,7181320242),(1570,1130525566757953671),(1573,8523276341),(1574,126459139391593),(1577,122608030015634),(1578,1080994217999245484),(1579,53330676531248),(1580,9335137996365948010660),(1582,1080990916444233878),(1583,14430150861),(1584,103366643851428),(1585,6641377364520427208759),(1586,8892375597402702774408),(1587,7121298999746992775313),(1588,125909182619796),(1590,1040435979809603750),(1591,47834460635158),(1592,42540184495352216104079571086353113257),(1593,2576128490155799620174094440783916),(1594,71335183677961894102401192),(1596,88859885128367218314625030),(1597,1040457421293019305),(1600,123709689569415),(1601,423386197889835030),(1602,51682885484599),(1603,3557007382),(1604,792726454291046533),(1605,8523538514),(1606,9445602261084499320977),(1610,8523538487),(1611,9076667379610442653865),(1613,8560081978854747472005),(1614,468430992873914404),(1616,35736074240020),(1617,77682560577619534850367654),(1619,85771571437601),(1620,51682885427238),(1621,508963937866604583),(1622,2150165702038314504837535380291612),(1623,1153054010859233440),(1624,32040076413534073967386652),(1625,999917878961578119),(1627,279807395833728110513388732462),(1630,262474421489161483201370275844),(1635,124808865546388),(1637,53332622811168),(1638,1080990362929848399),(1639,3837377684773577949189),(1640,30830043577577798159613956),(1641,1035953270835454006),(1647,572019281996062758),(1648,30225580658762184805916678),(1649,32038674285319895036256262),(1651,9445872508952140120269),(1652,122106193763037305243082784),(1655,1044931881915957381),(1657,38387305919408949462474773),(1658,574471884826615927517700432028),(1660,5838733332),(1661,5839003668),(1663,119687567288493311217205314),(1664,972894631460651141),(1667,1071983720276615337),(1670,139100368904339),(1671,46732801130504),(1672,572024230267854903),(1673,8302007723402040770693),(1674,3136252770842604445716),(1675,62128917282833),(1678,1459226208289464324),(1679,139104060465340),(1681,9335178530950610403360),(1683,8523358256),(1684,2150170653798360943369593620054020),(1685,69826572509271),(1687,468429893160902701),(1688,2150165702038351384813783734198278),(1690,15089914069593136472110),(1691,4685936904520870584342),(1692,4169459613796068098093),(1694,135802303979684),(1696,1139543212715417788),(1697,53330676514864),(1698,436884902143975441),(1700,123709689569413),(1701,1842020080779714564),(1702,144296838723706290810587421937615167987716),(1703,572024229798355023),(1704,103907406004244),(1707,11275001941),(1708,6752310062980900307046),(1709,32038895677780574146494492),(1710,454899300049461268),(1711,71637415128336662732808358),(1712,8892371098751481725124),(1715,92369446412309),(1716,2150175606465360032561454028734468),(1718,1157564208629399648),(1719,9076667379610442629270),(1720,508966138500735047),(1721,572019281391763503),(1722,69825297096763),(1723,9334903781686459678748),(1724,1139543212245418148),(1728,810733704968315012),(1729,1157564208629153856),(1732,14905446628856175190060),(1733,138553096519884),(1734,138553566380241),(1735,1035947774888738918),(1737,74357793388417197140197542),(1738,1026919677798555669),(1739,7121294493398921978023),(1740,138550545391637),(1741,138553498263639),(1746,9445602263833748250784),(1747,819754093932625941),(1749,14905446628856040955950),(1750,1040435979809603753),(1751,15089945617330784911409),(1753,9445818463006959730857),(1755,1946337300),(1756,132502493905041),(1757,1040457421158785193),(1760,17593662578695),(1762,459414994439020564),(1763,5838905373),(1764,5838708756),(1765,1031427681043259561),(1766,88859885128368867582066694),(1767,1031430429688012936),(1770,1842018981268070406),(1771,127008962683044),(1772,572024230469156911),(1774,69825632911422),(1775,633901773564598942792666185888),(1776,141303419248704),(1777,4685981960860726591535),(1780,10773348945742050795524),(1781,88255274419400942188396548),(1782,65289853518020263967604868),(1783,1044949476047913029),(1784,85770363379733),(1785,1008892084881104917),(1786,9076667382909313130665),(1789,574473699359187614263772512390),(1791,124807321936022),(1792,9335137992516784357521),(1793,70126220757662196286144644),(1794,292763115857379348),(1795,126459139047529),(1796,77379554472072916864991438),(1797,9261310487120478986302),(1799,4169459615997977010213),(1800,69826370846771),(1803,4058752127208773836847),(1806,2435145868011806728196),(1807,508966138500735024),(1808,30830043577577798159638532),(1810,31435797993673398306627605),(1811,4685981960860726730799),(1812,105011884179550),(1813,129757741392005),(1814,3136216737647807332357),(1815,1112516666678870180),(1817,21103786620225480697436294949256937516),(1820,8855477612800871047318),(1821,14905446628856040898589),(1822,88255274473445787856699396),(1823,2150173129678587115110931150110740),(1825,572019281996005441),(1827,32038895677780574146437148),(1828,32038895686789422668619804),(1834,262472608211103519599786893318),(1837,5192905994554511962466671706652840),(1838,572010484829044787),(1840,574473094822490829554969542788),(1843,2150185501824502583400235148558340),(1846,1044961022799421573),(1851,8560158547195238596744),(1853,1080989269927731296),(1857,9334921801040758481065),(1859,247613700556247612757293187076),(1860,1153045214564884685),(1862,18611342099260499994968268330653261830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716364 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd2269c6bb123d 0x17942ff437588f6 0x135e053891489ab 0x102a142c5e50509) (w 0x1ae46ef440b8cea 0x109e2138cac89b3 0x1ba27fc5c90b45 0x63c559406f960e)) (q (w 0x229c2e4889c831f 0x22f448889aa8a0b 0x8360f1820d06b2 0x33c5ce8def120d) (w 0xbf403982150b8a 0x40c13b83151092 0xf4c0f2894b1cee 0xbf40398dcf1162))) (q (q (w 0x2a3218ac2150b8a 0x229a28fc215016a 0x77c292c8b70b96 0xc84488821903ee) (w 0xa9428f81c11742 0x8542e280b5062a 0x1e46e7851e862b 0x33bc17e4315862a)) (q (w 0x31745bb80bd1946 0x371454581e30d1a 0x22c454385a10b7a 0xfda28fc0cf0b8a) (w 0x1c9c23f8d4b0a82 0x1e471583a912e2 0x8542e280b5003a 0xe3e2be838f073e)))) (q (q (q (w 0x10ac0998be118dd 0x150648384950962 0xe3c08080b30222 0x241c24a84b10856) (w 0x3fc28f857d019e 0x2ce10a83150956 0x17ac2f48c631035 0x2d410b882081ff)) (q (w 0xc5407f8101800a 0x59c09a40ff892a 0x2e0c027804705a6 0x45c5eb88e70892) (w 0x172c24a80e101aa 0x3fc6d382150d9e 0x31c63640ff862a 0x78c08c83130732))) (q (q (w 0x31e2bc8c7b1c72 0xe5406380e3085d 0x171436785cd1b2a 0x300c62189768233) (w 0x230c00182990892 0x10ac0888c6f0a82 0x15f424a84b30962 0x17140638215085e)) (q (w 0xc5405980ff0232 0x2d45468215016a 0x6ec45e40c7842a 0xe5445888ef10be) (w 0x2d407f80c700f2 0x1fac05982150b8a 0xa4c60240b3816a 0x33c07080d5038a))))) (q (q (q (q (w 0x20840808615022e 0x36ec0648599075a 0x172c45785c50382 0x2a342928579116e) (w 0x33ea063c215016a 0x2d441c80c71b32 0x36b2059c0b31aae 0x325441040c7917a)) (q (w 0x1eb207fc7c1016a 0x20e46f08b77182a 0x22ec3f58ae3016a 0x2ce07f80b3016a) (w 0x117207fc94f1339 0xeb4148410188f2 0x1684253808d148a 0x2d443441198c7a))) (q (q (w 0x4d40898dd482cf 0x22f416e41c5826e 0x17441da859a842f 0x15e42e888fe862b) (w 0x121c6c7438f8d16 0x2d4006886a872b 0x15c45148374885f 0x2a9c09b44798336)) (q (w 0x214693817d04c6 0x66c4548d8f06ea 0x21ac25084bd019e 0x21ec23c86bd1062) (w 0x15240a04375885e 0x10bc43d83750283 0x50443d43758336 0xe520a0c19b016a)))) (q (q (q (w 0x11b4324439588f6 0x247465b874104da 0x1a4c3118ccd0e2a 0x213459686b50d6e) (w 0x229404c85511142 0x225445888a90692 0x108c35e88311482 0x15c4293854b1b1e)) (q (w 0x38040a083950ad2 0x13bc05a887b0336 0x15a20a0c0b510f6 0x13ac1ba847b0a96) (w 0xdd60a0886b0336 0x21ac1ba800d10f5 0x10bc43d41418282 0x20c41388d2686eb))) (q (q (w 0x4e449c819d114a 0x25b21cac1410f0e 0xc0419588310302 0x5043c388a9072a) (w 0x9c469388a8872b 0xcf46c7442f914a 0xe561ba83dd072a 0x1af441886b9085d)) (q (w 0x13bc0a08787072a 0x48c576414186ea 0x10be2c987ea872b 0x916122824d0b69) (w 0x2e455c82f10ce5 0x1bbc36886c70536 0x2c740138225177a 0x31a205cc575193a)))))) (q (q (q (q (q (w 0x220c0598873019e 0x11ee2ef87ea88f3 0x36341d884f107fa 0x121e05988730c96) (w 0x11e4243806716f1 0x1abc45d44799106 0x121e54a8a0109a2 0x16841de84790a0a)) (q (w 0x121a23cc883022e 0x121e2d08505022e 0xd34253ccb70c85 0xd3642e88bb0c36) (w 0xb4c14d85ad094d 0x13d442e834d059e 0xb4e2ba88b70c3e 0x149c64283551175))) (q (q (w 0x363424582d2869b 0x141444e811708be 0x129e24383bf0b42 0x66c41c86410f59) (w 0x187c42e88af033e 0x1684282889d0aea 0x11a40698cbc89d7 0x13ac3c682d30172)) (q (w 0x217445788b70c3e 0xefc0e9889d0aea 0x130c1cf801f09ea 0x14140b98131019e) (w 0x2cc43981170b42 0xefe2f087ea85a7 0x4d403383fb05a6 0x45c1a6856902e6)))) (q (q (q (w 0x121c059887309e2 0x34dc45d42d3894e 0x26443f5434d9bc2 0x15bc0b9813500ce) (w 0x21cc2788117069a 0x11a625384870166 0x19c1fa839f0171 0x13ae0988135182e)) (q (w 0xe7c41c880f0171 0x33c3d684c3033a 0x15a40b9813109d6 0x22bc23488b70c3e) (w 0x21cc278811710ba 0x74c44e85750166 0x2e625385a10a0a 0x32f4010802716f1))) (q (q (w 0x15d42c585870bee 0x2de406784c288d3 0x11a41cf83f500ce 0x2cc43984f1115e) (w 0x126c04484a7090e 0x16842828117099a 0x11a644e80b90a4e 0xeac07f84591b15)) (q (w 0x22dc1a685e107e6 0xb4c05c87eb08d2 0x13c408b8487094e 0xfca05cc0b310e6) (w 0xec43258d8d08f6 0x21cc27884790172 0x7da05cc8830166 0xb4e0e08ba11222))))) (q (q (q (q (w 0x4d41a6c1930f19 0x2272234c06700f6 0x119c2ad8b231882 0x7c06786d9197a) (w 0x126c0bf8131026a 0x22426684d10926 0x21cc42e88af0a66 0x74e0e98117042a)) (q (w 0x1afc448846912bd 0x1eb223cc2db020a 0xe246468173182e 0x349c45d447b8516) (w 0x1302243c83904c6 0x22ea01dc1f50076 0x2c3424dc88315c6 0xec43944a785b6))) (q (q (w 0x1d40fa81af137a 0xa8440384a71912 0xee41c82930d0e 0x126a253cae31105) (w 0x20e401d82dd0d1e 0x2f43ac403b890e 0x7d4160805500ea 0x23846dc88b680eb)) (q (w 0x1d40e085051462 0x36b4453828b05b6 0xb7434788831176 0x149451888e080eb) (w 0x201c23d8479116e 0x1a3c45d888300ea 0xec6d682dd114e 0x326a01dc2db020a)))) (q (q (q (w 0x33fc27b407580f2 0x19c01185170d9a 0x4dc258810b022a 0x22bc483839f0262) (w 0x13cc2e2849510ba 0x224410a84c50956 0x1444592410b8166 0x230c2ae804d0886)) (q (w 0x22bc2658ccb0abe 0x2cc448849510ba 0xc7c09a411581c2 0x2d0c24a8d4b119e) (w 0x35408a852f0a52 0x2174457810b01c2 0x5fc0598891092a 0x7fa06ac0b31122))) (q (q (w 0x29ec4d1410b8386 0x29146c68b94822b 0x256a18fc89109de 0x158c0c744438542) (w 0x1c3409b806b04ea 0x38ec36886d310b6 0x4244c28aab15ae 0x6ac182830d0226)) (q (w 0x141a1819501a2 0x1e243fc40d1858e 0x6ae2e48b1c831f 0x7c2186c35515cd) (w 0x10f430b41f183c6 0x296c5f342398472 0x9fe144827e887b 0x30ba144c079171d))))))) (q (q (q (q (q (q (w 0xd1c368447b8376 0x78c23d893a890f 0x127400f8cbc88f7 0x14cc0bf88c70222) (w 0x123c03d8b90892b 0x42e03c810a8937 0x1ab20a2c14515e1 0x88632186470442)) (q (w 0x5e643b81790f41 0xc9407283271701 0x246c55240e5851a 0x157c10f88028983) (w 0x2bdc5558ae11996 0x6141b7896d0f7e 0xd2c6a644cb8692 0x133650a80348697))) (q (q (w 0xc04195826b10c5 0x16ba135c0331026 0x173443c44eb8892 0x13de2458c7089e7) (w 0x9ac28fc3250069 0x14a62ef82d284d7 0x285407881dd0eb1 0xa4c15e82c11506)) (q (w 0x45c29481cf05a2 0x2d22168c1c1001a 0x14a650a86531246 0x2e2c1f383e3097d) (w 0x18bc03c81030eb2 0x252c29487bd03be 0x17142828a8d051a 0x4d40c3878c87c7)))) (q (q (q (w 0x176473b806700f6 0x244450a8c6087cf 0x11a40d781f504ee 0x2e41f1889103a6) (w 0x34262811705a2 0x68c23e88ac83a7 0xa3423c82d30712 0x19e401d8b650bc2)) (q (w 0xa8419088bd042e 0x22dc29288e08077 0x208445d8a310076 0x3445384c503a6) (w 0x74e0068a2e8077 0xb460f281df0a51 0x31e1508321018d 0x33c07b8dc90f59))) (q (q (w 0x2c62190c00d0ca6 0x7c0b9838107ce 0x22419b804f19a2 0x217464184d11952) (w 0x9dc0e981170b42 0x20841908213047a 0x22600682d1018e 0x131465480b91b35)) (q (w 0xec00681cf114e 0x78429440b98112 0xec05c882103b6 0x2d2201dc00d0112) (w 0x4245d9408981e2 0x12442d580168173 0x45e28c8872818f 0x1a2c1e784ef0289))))) (q (q (q (q (w 0x59e0068166828b 0x74e4628bed18e5 0x3882109c23507f1 0x288450442d186a2) (w 0xd4605a80d48643 0x35644180d510e5 0x39619280e50715 0x2e1a1f1c09501a9)) (q (w 0x1af41ee8c5f067a 0x11a662588b887cf 0x189c0e8898904a1 0x2aa223cc353048e) (w 0x62c60c84bf84ca 0x74456b825089a3 0x7461a982470c4e 0xf740f78139170d))) (q (q (w 0x2d4438413989de 0x2bac4384247801a 0x23ca128c0cf01c6 0x14be452889b1162) (w 0x22042a0c247116d 0xc9435e81388a8b 0xd42a08881116e 0xf341f9413988d2)) (q (w 0x22041f388b6879b 0x4c21f3c8b9192a 0x43c1f388711372 0x4e609c8173033a) (w 0x13c444080b310e1 0x34a209cc13909de 0x125c01184250226 0x4c42b081370932)))) (q (q (q (w 0x3743648a9d1396 0x116a1f3c18b0a32 0x154c45c446996e6 0x156619288b6892f) (w 0x125e09c8497111d 0x372c2ef8d9705a5 0xdf467a42d38fd2 0x21c22adc323142a)) (q (w 0x4bc4918881042a 0x243c0a982fe8b27 0xa2c10b81a30cea 0x7f473b895506ee) (w 0x156c150859312ae 0x23044ae81a285ff 0x3a0c45b459b837e 0x2204347812105c6))) (q (q (w 0xbf44918871042a 0x156c17f81e10b36 0x22e2171c20d1162 0xdec3d589cb0a72) (w 0x164c43881f3058a 0x7ce2e280151246 0xbfe0df8b1f116d 0x156e24b881f006a)) (q (w 0xd415087b90a89 0x164c2ad82fc8b27 0x7ca2adc497103e 0xb4c171855b0ab2) (w 0x207c4478173006a 0xbf20f9c7e9092e 0x111c29742e38552 0x157c2898aff0136)))))) (q (q (q (q (q (w 0x149c1de855d1996 0x22ac5a28b0509ca 0x125c40f868f10b2 0x2644d384a109da) (w 0x5cc0a680db0346 0x302c17e4447911e 0x92c09f88fa8a5f 0x14bc07780cd1426)) (q (w 0x12845b084470f56 0x33624b881f09da 0x157428b81830d6d 0xcdc45c85391556) (w 0x35bc16f88a50436 0x4415481211276 0x13a209fc68f10b2 0xf4403282db012e))) (q (q (w 0x1a3c17e8a9303c2 0x145c58b873680cb 0x226c2ae82af0aea 0x177c29c8aab0262) (w 0x1d445c88a50b8a 0xcdc45e837708f6 0x740b988591156 0x2c5c296840c812f)) (q (w 0x4342ba83a10daa 0x4c444d81ab020e 0x8ec2e285df0bea 0x229404381bb00ea) (w 0xa9c0f189110432 0x7404b82df05b6 0x22ac3e1831700ca 0x255c071868f10b2)))) (q (q (q (w 0x1960cc8173027e 0x5cc03281051199 0x43401086d880cb 0x26946438ac5026e) (w 0x1eac0d185190132 0x33443880e300ca 0x7cc3f4817310b2 0x15144478497103e)) (q (w 0x286c714838080cb 0x2294428821b0502 0x4143f487c318ba 0x4c45708ccb0a5a) (w 0x216419588b90a72 0x125c40f868f02fe 0x21e123888104a2 0x2cbc04bc5391395))) (q (q (w 0x26451e87e88133 0x207c1b080870f56 0xbf2043c17f092e 0x303c2a6857b0182) (w 0x2c1460e809b15d6 0x2d840988105168a 0x21c43884ed0942 0x91c440868f04a2)) (q (w 0x125c40f817f116e 0x2ba2043c065111e 0x37d41ac8e831222 0x22043478b470fd2) (w 0x36941148ae88133 0x29b450a82bd1536 0xb4c04c82470d82 0x83445840998542))))) (q (q (q (q (w 0x22da066c5c517a6 0xbf209fc0f11636 0x15044408123171a 0xbfc17e413f827e) (w 0x220409181210fd2 0x33409f8871042a 0x26424b881f05a6 0x207c0328087006a)) (q (w 0x48417e4065892e 0xcc45b40878246 0x3362ec81f08133 0x125c0328099103d) (w 0xa2403a861680cb 0xa342f08bfd0216 0x26624586bf0066 0x2d1c16d811510a1))) (q (q (w 0x2f9a08ac8bd0d1e 0x4fe53d833505ea 0x4d20c1c62d1cb5 0x60c09f8a5502e6) (w 0x2e5468985d500ce 0x152c2a484db0026 0x13bc04c868f0916 0x266408a8105117a)) (q (w 0x4fa0f8c0330d7e 0x19842ea843d0542 0x1afc019837d17fa 0xf3c5ca413f8916) (w 0x18ec33141f38baa 0x18ea106c48b04d2 0x152c22e4229867a 0x276401e423b8792)))) (q (q (q (w 0x284408283e107d2 0x8cc11d80130876 0x8a4330860b0472 0x22f41ad8093041a) (w 0x60c0b9819f06ee 0x1afc347800f146e 0x26424581f30066 0x8a4330409389de)) (q (w 0x22f41ad8373046e 0x18ca128c48b0d7e 0x8a2169c27d06fa 0x122c330813f041e) (w 0x4fe35f83890d1e 0x1afc11b81f11849 0x944169813e83e3 0x7c44cc868f0d7e))) (q (q (w 0x122c0f9868f0306 0x4fe35f84ef0132 0x2e0410685db0125 0x4fc1ac835b04a2) (w 0x122c27781f30d7e 0x1f7405987da8127 0x1e40668dfa827f 0xebc207800f0bc2)) (q (w 0x336049848b027e 0x3340c1c54f1d11 0x24c35f840f0826 0xb42ea880c819b) (w 0x122c68084c307b6 0x7c61d984f1001e 0x2fea0f9c3cb1ac1 0x444137420d86ee)))))))) (q (q (q (q (q (q (q (w 0x33c07c80351106 0x8e430b8233007a 0x198c3308a5107d2 0x15bc0cf8a0d041a) (w 0x122c35f8bc708ae 0x2640198c23001e 0x13c41d981f103e6 0x4d40bd8770807b)) (q (w 0xd204cc111023e 0x19c04c4111947e 0x30c41fa80331106 0x13c461183b3007a) (w 0x42c30b403d8916 0xa342f08db300ea 0xf409f86bf0066 0xf60328093019a))) (q (q (w 0x1d63d080b30f3d 0x47a049c03301a9 0xe5c1cc83f500ce 0x122c00b80190036) (w 0x1faa00dc4f1184e 0x13c40198d6109ee 0xefc07f40998d7e 0x116422a80990762)) (q (w 0x122c35f80330ade 0xa845ed409989e2 0x3341998034819b 0x17842ed8cf9019e) (w 0x15416d40ff82e6 0x22f4394810b80ae 0x29d44dd80cd082e 0xd2066c4f10542)))) (q (q (q (w 0x1e4c1f880cd17aa 0x2e7a066cc2702e6 0x33414684c908b2 0x6c04c801b0d7e) (w 0x78c451401b8126 0x185c10782330c76 0xa342f084c91b66 0x37b204cc6bf0066)) (q (w 0xfec03e80151352 0x16dc4f8841c80fb 0x8cc11b807d07a6 0x141c2518c270c2e) (w 0xcc4ce868d173e 0x107c20c864b0132 0x1f624584f10d7e 0x2ff41be81591701))) (q (q (w 0x122c278857100fa 0x1afc5cf85090a0e 0x196c107861680fb 0xcc4ce807d0c76) (w 0x192c20c848b0d7e 0x1afc00d857101fe 0x24c61384f10916 0x1f601988828037)) (q (w 0x6e01e80650036 0x4842b2839907e5 0xe5c1f940938246 0x10ec47d80170032) (w 0x1a3c27782690126 0x284c21d88fa8133 0x33634784ef0242 0x48c24884e7002d))))) (q (q (q (q (w 0x1a5a07fc68f09de 0x3fc2458099019a 0xf4032801b01ff 0x175431d86608037) (w 0x83c14388f70c16 0x1afc0198999022a 0x104208ac40f0916 0x45608a81230242)) (q (w 0x104c20786bf0305 0x6c08a803301aa 0xd200dc065007a 0xc94260403d96ca) (w 0x247208ac6bb0772 0xec3f5411f86ae 0x21ca01dc88301aa 0x1ee464b85291396))) (q (q (w 0x1fac01d868f0542 0x6e4598413f8316 0x1d6458680ed10a2 0x1fac3dc8c971182) (w 0x2dd409f87ad1632 0xd4150803b0d1e 0xd408a801b1122 0x23ec27440ed80ca)) (q (w 0x22f430486a8827f 0x11a444f41598d76 0x60e071817f1336 0xd6c53c815900c9) (w 0x4f609e806482b3 0x21da0cfcccb070d 0x240c25841f18c9e 0x4f413e838283e7)))) (q (q (q (w 0x4f60ac80650d76 0x36c27f8ccf1ccd 0x1f8c3c985750316 0x1f843ef87e50fae) (w 0x8f41958301189a 0xf3c3ee420d94f2 0x18bc0f3800b0206 0x29e4156820d0baa)) (q (w 0x59e0b3887883cf 0x19409e801b03cd 0x1a1421e41e781da 0x8bc63a865d0cee) (w 0xab40f385db0c02 0xca40ac86bb01da 0x19409e8a7904fa 0x76c6dc81a282b3))) (q (q (w 0xcac53c8159147a 0x19435d801b027a 0x5662168b02827b 0x23220f3c13d0fd5) (w 0x1b8c267420d8606 0x1c2c42142299846 0x24e0498900845f 0x8de01a80f71709)) (q (w 0x265408281cf16d5 0x12ac1f14239985a 0x9be5238a6484a3 0x2e5213ec2bf0069) (w 0x11cc56a42879a92 0x320412942bf88fe 0x1a8a169c47f08e6 0x20aa17ac019002e)))))) (q (q (q (q (q (w 0x94a17fc829016a 0x14642344253802e 0x2fc1cb43178316 0xc9625d8c0f0a1e) (w 0x235a194c4250c91 0x1d7c3bc433381e2 0x12941694335903e 0xec43258bf507fa)) (q (w 0xdde0be87d486e7 0x11fc1bec54910fd 0x7bc27785710ad6 0x1a640cb84bc8713) (w 0xc8e19180348743 0x1f721d7ca9b0069 0x6c3e987ed192a 0x13bc2b843b38c7a))) (q (q (w 0xecc35f848b0773 0xf2e6b38130877f 0xf2c3ed84050fd5 0x18f400d87d3021e) (w 0xf861df8173033a 0x1f6c1f0837d173d 0x5cc0ce810f0796 0x18f400d87d3077e)) (q (w 0x1afc19e83b30d7e 0x25c3c9437d8766 0x25e0b987ed0332 0x79e2a981e70fa5) (w 0x1f741d9c351085d 0x1f7c31e81e6877f 0x2aea0f3c7ed06fa 0xf7443f437d8baa)))) (q (q (q (w 0x317c27686bd067a 0x1fac255842f0fba 0x15ec34789f08797 0x2f42a98b450fa6) (w 0xf2c3ef87ed0e92 0x13b42508c0f0136 0x317c43f869915d6 0x12ac3f5842f0fba)) (q (w 0x2d842a987d287c3 0x13b425083e107d3 0x10bc3ee83cb0fbe 0x1fb21f0c7ed0956) (w 0x1f7427684a107d2 0xf2c3ef84ab085e 0x1b9c268873687d3 0xd40c587d30672))) (q (q (w 0x1d245f287931426 0x11041e483e90452 0x1f5c6078aeb07c2 0x1fb40f387e90fca) (w 0x10bc3ee84ed0942 0xf2e1e587df0956 0xe7c2578e550965 0x291c3ef849307ee)) (q (w 0x7b4273813f007e 0x1f6c3f287d7111a 0x1a2c1e785c50796 0x103c22984590af2) (w 0x1ed431a84410832 0xf860f38bd317be 0x21c09f84a90e91 0x1dd407184e2827f))))) (q (q (q (q (w 0x1f7c1fb806700ee 0xd409f8269076a 0x10641f083190192 0x18d422c8453081e) (w 0xf3c34587b50af2 0x79c2e28bd317be 0x307a1f0c3cb0fb6 0x1fa403b877517e2)) (q (w 0x2bbc188407783ce 0x12cc4db82230cd2 0x1c6c01a80e30e46 0x18443f587171636) (w 0xed455f8a9d0fc2 0x1dc1fb839f0072 0x1164229813f0fbe 0x106422082690c32))) (q (q (w 0x1f3c2dc8319081e 0xf841b087e50fae 0x79c3f483cb0fb6 0xe61e7868f0fda) (w 0x2ab425686f51779 0x26845618131119a 0x1f7c00e817f1336 0x13a42778105010e)) (q (w 0xf843f287d709be 0x1a3c3f681e70fd2 0xd203bc3cb0fb6 0x33c06e80e316a2) (w 0x2a6a09fc3cb0fb6 0xed634280351632 0x144409884610639 0x60c0bf89a10a2e)))) (q (q (q (w 0x79c3f487e50fae 0x60e1e587db0fda 0x1f9409f8317076a 0x743f083cb0fb6) (w 0x13bc5228286876b 0x15e41e783b50fbe 0x5fc66743b58072 0x13bc3ef85730306)) (q (w 0xf3c347808709ca 0x15e43f081e707c2 0x2c6449041838d06 0xc5c0c18793006a) (w 0x139427787df027e 0x1f941da80870e92 0xf2c3ed868f03ce 0xe434185790fc2))) (q (q (w 0x116412e413f879e 0x4fc0f583950206 0x15cc2bc87e100ee 0x79c01c86850d06) (w 0x16044de4039879e 0x1de071866f0cda 0x4fe2fc8e0f0b11 0x79c3f485390641)) (q (w 0x60e3f683bd0fc6 0x60c1e583cf076d 0x7ae1578c868307 0x148212ec5390995) (w 0xf121cacaad08d6 0x169401a43b58882 0x3de07b8034876f 0xad2152c2a50069))))))) (q (q (q (q (q (q (w 0xdc41208e051306 0x2bcc32343e986d6 0x27141b743f18c46 0x22bc006886c87eb) (w 0x10662e588e087fb 0x381220fc22514d1 0xd2216c18901b6 0xaf401a41b98372)) (q (w 0xb061608034857b 0xd2161c2c30069 0xab407d42c5858a 0x3ce079803481f7) (w 0xd2078c0f10069 0x6fc01a40f981f2 0xa861508034837f 0xd2151c2a30069))) (q (q (w 0x23b401a41c18382 0x72615681c8885f 0xd20e6c2ad0399 0xcc401a42bb8576) (w 0xcbe19780348663 0xd221ec9a90069 0x25cc01a44479326 0x115e52e803488ab)) (q (w 0xd222eca4b0069 0xc9c01a447b950a 0x12465a38034864f 0xd224bcb1b0069) (w 0x23ac01a44af963e 0x132e49580348983 0xd2018c0310069 0xab425b44d1959a)))) (q (q (q (w 0x136e5c68034896f 0xd227bc97b0069 0x34f401a4507925e 0x146652f80348a13) (w 0xd2290cdf50069 0x372c01a4529922e 0x150649080348a5f 0x2ada2a2c5950069)) (q (w 0x343401a4559855a 0x159673680348ab7 0x357a29dc53b0069 0xab4285456f855a) (w 0xb2616480348a17 0xd22b8c58f0069 0xab400545818ca6 0x163e1568d808017))) (q (q (w 0xd22c9c8e50069 0x248c01a45959132 0xd761ae80348b37 0x55a1bdc37b0069) (w 0x71c01a4157855a 0x3260648034838f 0xd2156c4430069 0xec01a40e581ca)) (q (w 0x22604480348077 0xd208ac1150069 0x252451640358666 0x844db4333874a) (w 0xa5407343a58046 0x5d406e84c681cf 0x15642bc83148887 0xc564ed85790ba2))))) (q (q (q (q (w 0xe12221c44300e9 0x1d21c2c6bd0a3e 0x2744180832b01ce 0xcc3068865070a) (w 0x39c0ce844281cf 0x39e06a88650066 0xe162ba861b0e79 0x110e0748e2d0571)) (q (w 0x1602263c0dd1b6d 0x33c264895f04b6 0x4d40988c8700ce 0x1e84087828d0d7e) (w 0x204c4408173033a 0x9ac441407d80fa 0xa3435f807d0716 0x1e2a03ec7dd1102))) (q (q (w 0x13bc5b6426b88e6 0x55c01683988717 0x31a425282d307e6 0x192c5fa83b106e6) (w 0x1566250847c85a7 0x293c1054581819a 0x160427784a116c2 0xa4431e82f48417)) (q (w 0x28441d088a68523 0x152425084ef018e 0x151c65b43a1948a 0xa6c4e48dd90b0e) (w 0x2294167866b0cde 0xa6e1aa88951162 0x236406280fb064d 0x122c4c8856902a6)))) (q (q (q (w 0xf4427081050536 0xe7c19280bf1966 0x12ec25e850f1152 0x20641d08675181e) (w 0x13bc27a8a450a92 0x82c002809b0942 0x20c421b88a6817f 0x16c11d86190cae)) (q (w 0x206425e80bd0ede 0xf2445481051a02 0x13bc273847307aa 0xa42062c20b0942) (w 0x128423e80c5017e 0x27cc05e8124817f 0x13840cb8018818b 0x303c2c780fb09ce))) (q (q (w 0x156425084ef0cea 0x22c11882bc832f 0x2e4c02d86590156 0xf44659867b09c2) (w 0x22e24584ef018e 0x1afc35c81a10112 0x15642458b9f0ad2 0x128425d84db0a4e)) (q (w 0x1cac1c240ab89de 0x6ac2f285f70e2a 0xa462a3853f0463 0x10dc032889d1176) (w 0xa6e2d088b1098a 0x20bc44d861b0cad 0x1a9c45b42cf913e 0x1eac0ba836b0602)))))) (q (q (q (q (q (w 0x14fc1aa8231106e 0x8c60d585f50a8e 0x22ec0ba83411a45 0x17d411887af1076) (w 0x131414d82cf0356 0x13840828c45000a 0x149c27782fd07a2 0x207a118c5a11162)) (q (w 0x8c441188170522 0x164c1cf80ab1162 0x13bc26284db0976 0x82c002809b0942) (w 0x312055c0bf0b42 0x149c0558157032e 0x23ec27240ab8416 0x13bc06381250876))) (q (q (w 0x139c5298016818b 0x682063c3d109de 0x2e7c2b486bf0116 0x12ec60785590916) (w 0x682045c4ef0942 0x1b0c2b3856b091a 0x1adc1aa8820824b 0xaf425c861b02af)) (q (w 0x3154353812500ca 0x12ac0a1821105ee 0xaf40ab84b8824b 0x1e740d0843706fe) (w 0x186431b820f04ae 0x9ac19e87b30476 0x22c092850f05ea 0x31c26e805500b6)))) (q (q (q (w 0x303c25d80fb072e 0x13bc06286750cf6 0x82c04d84a10956 0x2ac2ac80bf0b42) (w 0x15240cb832c8117 0x164c05e84e70032 0x22c2ac84ef002a 0x202c1808334802b)) (q (w 0x17d4410871f0d4e 0x6aa045c8170356 0xc0444f88bb1232 0x33c04588631896) (w 0x31c26e83910cea 0x128425d839f0ab2 0x82c05f8015076e 0x5a045c4ef0136))) (q (q (w 0x54c328850f0202 0x122c5cf856907f6 0x137402a805b0116 0x128427783d1018e) (w 0xe5c33a80150ab2 0x13bc61184a10976 0x3bc062801501de 0x156410584a1002a)) (q (w 0x5625084ef097a 0x22e35f828d1b65 0x2192055c065106d 0x147c13e40bf992a) (w 0x31e28f84d2818b 0x4063668ccb0e6d 0x7bc511815505e9 0x18d43da412589de))))) (q (q (q (q (w 0x284c0398e028287 0x13bc15f84350512 0x152456a83cf0bb2 0x237440541538a96) (w 0x1f5441d852702a6 0x137c34188fc82a7 0x168426283cf09de 0x165a0aac1530d16)) (q (w 0x55e1d686030bb6 0x65e2ef81c10b3d 0x262a0d0c61b1101 0x562105c249049a) (w 0x16244898c9d01a6 0xa542ba85c9137a 0x12944f180fa82b3 0xec425d84c30d06))) (q (q (w 0x319400b420f8bb6 0x12dc1cd815700e6 0x1d3437186830946 0x83c2ed83b10976) (w 0xe6c23a814a841f 0xec42528253096e 0x11d41e6414b8bb6 0xe6c25d4211802e)) (q (w 0x8c61d8820f0b2a 0x166108848100b1 0x8462b286830981 0x8441d880590461) (w 0x2fca02cc5db041e 0xdb202cc0590946 0x1e02107c05909da 0x8461a6800d0326)))) (q (q (q (w 0x35e40cb83630b2d 0x65e2ed83b10c02 0x157c0cb85331105 0x123c108820f08be) (w 0x94a0cbc05909da 0x2242118c4a50946 0x13b40cb823b83e2 0x8ea0cbc05909e2)) (q (w 0x92602c84f109da 0xfdc02b805505c9 0x15e030806280ab 0x2212030c5530491) (w 0x186030805909da 0x5fc09880cf198d 0x92403083b1023a 0x18e251814a80c3))) (q (q (w 0x18c0d783c71225 0x3642ed89630382 0x1860308157041e 0x13b4409800d1041) (w 0x152030c05900c2 0x138c3be405580ae 0xef472e82b680af 0x329c09b40d99106)) (q (w 0x3641fb849b00ce 0x13b4067819701de 0x12e430081af00b2 0x18140e482490956) (w 0x258c01b83b10b2e 0x19c02b411d8bb6 0x4741cc83f70936 0x72412480cf032e))))))))) (q (q (q (q (q (q (q (q (w 0xdc1d885970c0a 0xfda02bc5db12c6 0x72402b807301b2 0xdc25c86010c0a) (w 0x12ac4b18597035e 0x9240cb85db0762 0xde02c84ed019e 0x16427683df1105)) (q (w 0xdc2c883b1035e 0xcdc0828dfe80af 0x15c29886b511be 0x33c03082b70cd6) (w 0x12ac25c81af006e 0x18ac08040578492 0x1eb4298818b0dce 0x110445788bb114e))) (q (q (w 0x220c1de83db1626 0x7401680f507ee 0x3a342af400f801e 0x1b9c09b861d1996) (w 0x366298849d0316 0x15419b88c51915 0x3643d680ef073a 0x22ec45385310c56)) (q (w 0x19dc0678883115e 0x35e43cd800f0d0a 0xec401b857900ae 0x16427685db0c7a) (w 0x3e0308249032e 0xef425c897d0fb9 0x18c0e1802f07ee 0x31044b181570926)))) (q (q (q (w 0xec4255800f198e 0x65c02c84ed0bb6 0x18043f5400f8492 0x176c66384f70b2e) (w 0xde030800f0762 0x13b402ac2f91105 0x3c31e80ed00b2 0xaec68f405780c2)) (q (w 0xec43008d790b2e 0x15c01b800f0bb6 0xde0438490801f 0x1d8c26d80f105f9) (w 0x2d6c24a4057801e 0x186278839080b3 0xefa031c6bd0fd5 0xabc09a40d9802a))) (q (q (w 0x40629c8ae081eb 0x97208ec25d0fd9 0x1f7c0a5c7d70fca 0xf2c3ea80d902af) (w 0x6b469340d98fda 0xc0446541978336 0xcc01886a50fa6 0xc606c87db0d7a)) (q (w 0x11940e4c72d0789 0x172c30d86431ae2 0xcac4cb8792841f 0x83c2fa86a70a3e) (w 0x19a402780310fbe 0x1f9c50483210d22 0x1f6c3eb87e50b96 0xc0c503420f81b2))))) (q (q (q (q (w 0x83c72187d48493 0x3643ed83510fd6 0x19141138368841f 0xc04286422784da) (w 0x52c3ef8965049b 0x52e10787e90fd6 0x1f52129c173026d 0x1fa40a5825783ce)) (q (w 0x35ca0a5c7ed041e 0xc43f5420f868e 0x3cc0ae40318d22 0x1ae42b640f38102) (w 0x87610e89748513 0x73c3e983551211 0x174404a838f0072 0xe63f587ed01b2))) (q (q (w 0x1ed412d86c50dad 0x1f8c01c83bf071e 0xfb443f40958296 0x263404a808d0c9a) (w 0x1f7c5e087930dae 0x96c3ea80d90fb6 0xe41df838f0f6a 0x1f8c2bc85d10a86)) (q (w 0xeb406640398296 0x9bc1f9874903da 0x13bc08c826b050e 0x1a2c2e88579148a) (w 0xe43f5408d879e 0x52c3f183bf011a 0x2345f887de8073 0xd543e9408d8072)))) (q (q (q (w 0xe7c0d789b6812b 0x33607185970b32 0x1ea20a5c1eb0e6d 0x7b630d83f11956) (w 0x1cf20d2c1a506d5 0x1acc38086670e56 0x8fc3d4428796aa 0x1ae4612429195e6)) (q (w 0x7b447a8e268537 0x186c1a48227050e 0xcc04a86b2844f 0x186c11387d50062) (w 0x151c3ef829b0fd2 0x1f943f585390a7e 0xe4293857d0fae 0xc604687e3098a))) (q (q (w 0x14e43ef829b0fd5 0x2345ef80390a4e 0x3641f187ed0062 0x262c02588e28063) (w 0x12d4212859c8073 0x19a459a89d68097 0x1f9408e408d8c36 0x79c3ea80958fae)) (q (w 0x21fc1268938823b 0x15242a587ed044f 0x79c3ea829b0d72 0x4763f5811d0fbe) (w 0x157c321844d0e29 0x144403683950db6 0x4dc2348043059a 0x10fa126cadf0262)))))) (q (q (q (q (q (w 0x47a15dc5750c36 0x1ac435b84610d2a 0x2b0c3eb87e50abe 0xc43f0813f15be) (w 0x1fb429c80d90fb6 0x1fa404a87d507c2 0x12b4126411f823a 0x15742af863f0b0e)) (q (w 0x1f9408f8bf1133e 0x1fa401887e10fae 0x3643ed83e1023a 0x1f4a08fc0950faa) (w 0x3cc070803705f6 0x18fc19b8097049a 0x267c2af86b50eea 0x1cdc03b83230cde))) (q (q (w 0x2b7c5618667167e 0x1a2c30c85c3039e 0x1f8c08f85730306 0x2543ea83e10576) (w 0x131408e87e90fda 0x3643ed80310fc2 0x25845f887e50fae 0x5fc3f6811f0cce)) (q (w 0x6740318388806f 0x2f4a031c0370fbe 0x6441fa40978062 0x15a43ba81ad08be) (w 0x3ce0cb85270722 0x2b2c310869311e1 0x1adc35a806f118a 0xddc1a4896d034a)))) (q (q (q (w 0x25c0798b2d041e 0x1f7c27780630faa 0x4743f487ed006e 0xc43f087d70fca) (w 0xde0a680d90fb6 0x942031c0e90665 0xde06c87db006e 0x139c3f583dd044d)) (q (w 0x359c0c48131020a 0xdc3c980d90fb6 0x1f541d987dd09de 0x1f7a074c7ed03ce) (w 0x3a612b80e9012a 0x55c07486b90fd5 0x63a074c7ed04ae 0x2e8c3e2861b0892))) (q (q (w 0x1f942ba8e43128a 0x1fa41d980310fc2 0x1f8a04bc0e9012e 0x25c08284931202) (w 0x359c0c48ca10962 0xdc3c980d90fb6 0x1f7404a87df09de 0x1f8a079c7ed0766)) (q (w 0x1dd4522818d012e 0x1e4c3f6848d04d6 0x3a404a87df006e 0x328208ec3b30fba) (w 0xf3c27081051ace 0x15a40b980970fc6 0x3643ed87ed09de 0x2543ef80370f26))))) (q (q (q (q (w 0x25608e83b30fba 0xd240d28e330d6d 0x149c596820f02ee 0x145428e87ed012a) (w 0x1f6c3eb87e501e6 0x1fa401b879301b2 0xc6c511409581d2 0x113c1ee87d310fe)) (q (w 0x1f7c35e803309de 0x1f543f58d67062e 0x1e4c1d987dd012a 0x1f6c01887e1006e) (w 0x2b62018c7e501b2 0x13bc1ee81ef1446 0x6746f88130806f 0x21d4087803702e6))) (q (q (w 0x21d204ac0150d7a 0x25e44280b5001a 0x149c46e8095812a 0x1af423f84ef0ace) (w 0x184c1af838281b3 0x36606c852281d3 0x36404a8c9501cd 0x132422c8016812b)) (q (w 0x15c41468397173e 0x10bc1d583b10062 0x164c2658c390d32 0x25427886bd0a3e) (w 0x47614684c881e7 0x244416380e90d51 0x116408e88550d36 0x25435e840f1792)))) (q (q (q (w 0xa5442b80cf1aa2 0x116408e84f101e6 0x3a635e80951792 0x67407485df05a5) (w 0x25427886bd08a2 0x192c28540e981e6 0x9ac704411f89e2 0x55e27886bd07d6)) (q (w 0x1a9453c825b0add 0xa3408e854f0d32 0x55c5cf85e10116 0x36435e80e9023e) (w 0x22e01880f3012a 0x98404ac2770061 0x3a601c841481b3 0xb72079c03919a1))) (q (q (w 0x13dc018411d84aa 0x55e0de8030823f 0xc20bbc5dd0061 0x78c01841838a5e) (w 0x42408986c6831b 0x343c022844a831f 0x1bbc37b818f13be 0x45c3d6418f9bd2)) (q (w 0x65e12e88ba822f 0x22120d6c9dd1021 0x204a0dec875016a 0x78e40a88110166) (w 0x2f320c7c295031d 0xcc40940098012 0x341c01841e78116 0x20ac1a18b3a841f))))))) (q (q (q (q (q (q (w 0xe8c1ba422783ce 0x1a641cf8b5d0356 0x1a9461c85f50cea 0x5cc1138d411592) (w 0x21e465784f1080a 0x89e40988850d72 0x1ae411380090061 0x2f3434889fa8013)) (q (w 0x79c41586b9110a 0x98c4b342278a4e 0x18040f3882b09b2 0x89c144424d910a) (w 0x9345ae8227890a 0x93635c8bcd0d32 0x136413f81810f01 0x1a6434d822716ba))) (q (q (w 0x79c41586b9179a 0x20aa0c0c24d0c02 0xc0444281e712da 0x6064b2818102e6) (w 0xc2113c5d70061 0x6fc018424d8bc2 0x7fe0ff803084a3 0xc212ac1b90061)) (q (w 0x70401841e583ca 0x39635d80e48383 0xc20fac1f50061 0x148401841df83be) (w 0x7ee0fd803084af 0x2d5212dc95f0061 0x19bc697426185d2 0x9de7238d5b056e)))) (q (q (q (w 0x20fa13fc62f06f9 0x10c1b5842d0482 0xc2c09b813106e2 0x76c08e424181b6) (w 0x11ec1d7802d08aa 0x308a08ec1bf0542 0x13c437141bf89e2 0xa843dc80308513)) (q (w 0x7860f080308577 0x2a4a15fc2550879 0x14642bd86890186 0xa8413e83af0a52) (w 0x269c21e81b90a5e 0x1a3c0be827d019e 0x25b443742cd8542 0xc04347817d023a))) (q (q (w 0x1a3c166845508ae 0x2b8c00681bc823b 0xb342868884859b 0x1a92166c11d0602) (w 0x7c408286b90a32 0x33c0be825d0262 0xb1c16582a104fa 0xb3421e81b91082)) (q (w 0x33e408e8885023a 0xa84166827d019e 0x24e208ec03102fa 0x3430641b98d72) (w 0x2ab429b42cd9026 0x6141848d35123a 0x7e60fc8030859f 0x32a169c00d0eb1))))) (q (q (q (q (w 0x1dcc3b540cb8d1e 0x5fc23442d385a6 0xe5c47c874b0e8a 0xbf43a980e3073a) (w 0xfa2174c75905a6 0x2e8c28b87331b56 0x6541748ac3162e 0x1d142e480ff0f76)) (q (w 0x1d2c03b80e3071a 0x1d4c1ce839711f2 0x1074169812705fa 0x1dfc3ac84170822) (w 0xe64267813d0eae 0x1de3b283ef0eb2 0xff207fc11d05f9 0x122c135411d86a2))) (q (q (w 0x9ae0cc827a824f 0x49213dc2a1042d 0x5441341259802 0x30606180c085a7) (w 0xa4205bc393016d 0x14c467940c38486 0x38607083a48487 0x74a148c57509fd)) (q (w 0xa0401841d38726 0xa0e14180308503 0xc20ddc1bb0061 0xa34018428b8516) (w 0xba62e98030851b 0xc217bc5df0061 0xa3c01842fb8bb2 0x9e613c8030851f)))) (q (q (q (w 0xc203dc07b0061 0x76c018407380e6 0x7760ee803083b7 0xc20e1c1c30061) (w 0x7dc018407980f2 0xc60fe803083ef 0x1d92084c10913d1 0x80c28641fd8aa6)) (q (w 0xd0c087817d1a4e 0xdbc101836a862f 0x1d5c18b87648407 0x1d140fe87bb0116) (w 0x1d620fec759071a 0x1dc0fe876d01fe 0x3fc08a875681ff 0x1d6417e81fd0eda))) (q (q (w 0x49c1f9407780ee 0xa3401840ff89de 0x7f60c685be822b 0x7f217ec20b1c2d) (w 0x66c53741fd8d1a 0xada040c081051e 0x66e06f81330042 0x2a340c683d31095)) (q (w 0xa9c170431b8a4a 0xc413c82830432 0x354347812300e6 0x129a190c31b001e) (w 0x295c14688390246 0x1a1445d818d0062 0x6341e985bf00e6 0xc8418d85050d1a)))))) (q (q (q (q (q (w 0x4bc03b431b83c2 0xc82192c02f0643 0x3c06a832780f2 0x122404080988657) (w 0x1eb4448828f091e 0x64416c81950f1a 0x3a1a040c1730d1e 0x10ac1d440998ce2)) (q (w 0x1264350832d8966 0x1bbc37986c70e4a 0x38402180991c7a 0x217404081370262) (w 0x20607181151072 0xcac04081c103f5 0x15f4007887301aa 0x104c1dd89f08103))) (q (q (w 0xec40e1896f00ee 0xe3c2dd80d51bae 0x1494346884b0af2 0x6fc3d640818102) (w 0x1a344e782d91122 0x94408a88391176 0x84409a402f805e 0x2244033807b020a)) (q (w 0xbe400d811505c2 0x1dc15488830d1a 0x17342828a8d005e 0x7dc4418081113a) (w 0xbc1468054805f 0x2c32017c081151a 0x13b45a283f900f2 0x141401783cf046a)))) (q (q (q (w 0x122c1c5402f8102 0x15412e889080ab 0x22bc42e81151072 0x35419380d51176) (w 0x2045468505005e 0x20619080d4805f 0x65e457885d032d 0x7ec63681bb1179)) (q (w 0x20e40cb831e8377 0x1a1404080790376 0x35434783cf0b7e 0x1e440228d0e8103) (w 0x1adc2a38e3e832f 0x188c108c6690d26 0x6340fa42f985aa 0x6bc68788a700ce))) (q (q (w 0x9844de81610c36 0xbe46ad82971aea 0xcdc42e88af01c6 0x22dc45d88bd0436) (w 0x5fc3d688911332 0x5cc180828b0702 0x314c03041619072 0x21cc0ae815b01de)) (q (w 0x22f4041835902c2 0xa2c1c0817f1122 0x20e43d681730602 0x1741bd82c480c3) (w 0x18401d82a104aa 0x20c0bf88911332 0xc041458381117a 0x17641c81730f5a))))) (q (q (q (q (w 0x17602e817b0f19 0x36c185853d0481 0xbe18d802e80c3 0x6240304083831a) (w 0x1f3435086d280c3 0x56e31288f281df 0x57614182790431 0x14e05880530159)) (q (w 0x2b6262800b06e9 0xb8419b86851455 0x634569810505b6 0xb3441040b18d1a) (w 0x9061ba88a682c3 0xb6a141c027036d 0x321a091c1e10246 0x2e5403b42f9820a))) (q (q (w 0x15e431a845304de 0xf3c34587b50ba2 0x34c14c82b684df 0x11c02681328637) (w 0x1eec05e84c2808f 0x1361fc807300f2 0x33c071876310cd 0xbec1e78212817b)) (q (w 0xd547088ae68427 0x149c0e78b68863f 0x72e30d8a670396 0x73410c82a70375) (w 0xc40fd8281012a 0x17c20ddc2fb031a 0xc20e6c933169a 0xa9e16d82e107b2)))) (q (q (q (w 0xc211dc4c50475 0x244a16dc18d044e 0x212a014c02b0052 0x7ea015c18d05d2) (w 0x29c0fb41fb854e 0x3c44742a785ba 0xc86444890d0b96 0x1da193c00f0a09)) (q (w 0x4e00980170032 0x204200bc0331031 0x66414808b0066 0x1662085c10b03e9) (w 0x7fa0abc60f02ae 0x271a116c22d0466 0xafa119c29f0da6 0x36bc206429f865e))) (q (q (w 0xd040878202857f 0x2e2195c2c7000a 0x13e446d432f9c0a 0xcae0be832a8667) (w 0x2bc042809105e9 0x22bc195405380a6 0x24608284c6810b 0x14da00cc01910e5)) (q (w 0xafc1b840af88c2 0x271c1a2833b059e 0x301c56f80af0e66 0x38415742bf8a5a) (w 0x1b643e58704859f 0xbd6562810d055e 0x38141068c0701c2 0xcd609b813101c6)))))))) (q (q (q (q (q (q (w 0x73c0fa433b81c6 0x1425f8130867b 0x61415f4341858e 0xa441e28c78830b) (w 0x22ac19542bf8aea 0xd1e43e832a868b 0x29e16b80a703e9 0x2334057852d0639)) (q (w 0xa2c63342d782fe 0xd8e07082d686b3 0xda60bf8adf026e 0xdb6145807b03fd) (w 0xa54573834b1825 0xdc60678c128697 0x1660bf8ccb00b1 0x4c219cc18b0671))) (q (q (w 0x1c1217ac13705ea 0x13cc44043758682 0x1cc03c876486ef 0x362404f836e86ff) (w 0x118c2068733038a 0x119c0ca82c7000a 0xe1619588148703 0x7c09a80d305a1)) (q (w 0x304c615810f13a6 0x20e200fc29502fe 0x387c23642d18656 0xc8c1bd81c68713) (w 0xa7424c8672838f 0x2ebc1978c1a853b 0x8ca197c195052a 0x8ce7028131020e)))) (q (q (q (w 0x9944318303065d 0x70c0ff432f832a 0xe120e1c07905ee 0x19c0fa43859116) (w 0x46e087811a871b 0xe46455832b106d 0xb2a193c3270a49 0xe4e2f585e71a22)) (q (w 0x82e1a9820b0d6d 0x9721a9c2cb04b9 0x9846ad43958726 0xa4c06589c884c3) (w 0xad472482b68197 0x4c2bd80c0872f 0x3ec60e8c5f0136 0x332060c4a10b1e))) (q (q (w 0x3ee2bc85cf0c02 0x3020a0c1411111 0x2bac25d8c0f046a 0x30634784a109da) (w 0x29c40ed88bd108d 0x934247807b022a 0x2d044064399851a 0x93403b807903fe)) (q (w 0x1edc47d82d28737 0xe7627786b907ba 0xe8614989291391 0xb8a0f2c1e50061) (w 0xd6c04a8a390386 0xbec2bc83131b26 0x6ea0e1c68d031a 0x64c6e042e386fe))))) (q (q (q (q (w 0x188c04e86ac8627 0x6c42c286430c92 0xdfe23b8012813b 0x1da0cfc19f0ab9) (w 0x31621d1c07900e6 0x227a1d2cbcd0cfa 0xf9415a43a9801e 0x2ecc11284448757)) (q (w 0x25d415a802701a6 0x9e1638005052a 0x1ac2112c21f1a71 0x1e5a1d6c6210a6a) (w 0xece3d387a5041e 0xede13987130e61 0xadc0d7838d026d 0x36c68a8722871b))) (q (q (w 0x5560aa88308777 0x22bc688808b1065 0x17ac2f382cb1166 0x79e0f3882a877f) (w 0xae21e3cc071079 0x16c21e4c8e9083e 0xa5c155c5af0556 0xf2e13082b50cde)) (q (w 0xf36399871d0621 0xf220f3c1e71105 0x2fdc43a43c9844a 0x208a1e8c0cf01c6) (w 0xf221eac08b0066 0x2fdc43843c98c36 0x1aca1ecc0cf01c6 0x1a141bc42118422)))) (q (q (q (w 0x4540fb83250632 0x4560c68227051a 0x208218cc6e300ed 0x20c41043259896) (w 0xe42c183aa8107 0xa5423c834316e2 0x14321bcc0d301be 0x2ebc05c43db8612)) (q (w 0xf4444940b9852a 0xc2410e816e87bb 0x4841548d6e82df 0xa0c431421d8d1e) (w 0x1ed440b428392ea 0x1e121efc8191026 0xf863c087870f6a 0xf7c1ac81b504d5))) (q (q (w 0x15440bf86e70766 0x27346ad41b5866e 0x6d414a82830666 0x2ab430c8aab07c2) (w 0x307c13986490c8a 0x1c2431e84d516f6 0x1c04387870b0352 0x26820dac7050de2)) (q (w 0x6d608081b508ca 0x9ae26a83890c91 0x1aac1c4c4290441 0x9ac200849f0ce6) (w 0x9cc25a84151316 0x53c00180010052 0x244c1a081b7030e 0xa541418d5b01b6)))))) (q (q (q (q (q (w 0x1c3c38581a90e8e 0xe38286f10e02 0x53e44380331139 0x53c1078141114d) (w 0x3d20c3c3df0766 0x9cc050809f13ca 0x1c1426a86430c8a 0x7ba04fc7010e1e)) (q (w 0x1e5c21c86bd033a 0x28641088151026 0x3d645381410f4d 0x108c050814f0386) (w 0x18f40c38619013e 0x22220a0c1b50006 0x53c10788a70066 0x9cc1c4418787be))) (q (q (w 0x321c09b82af00d6 0x61c30c809f02ea 0x1c3c001814101b6 0xe0da87010e0a) (w 0x18640a0c34f16a9 0x6d40018c4b030e 0x6a629c89ee8007 0x6de00181b58c46)) (q (w 0x41c0868ce1026d 0x36c15b8175190e 0x284015814e820f 0x18e450c840f020e) (w 0x19ac62581870c6e 0xc11e81b705aa 0x3cc4c540038c7a 0x32dc556864881e7)))) (q (q (q (w 0x61e2bf8672820f 0x6de14b83070569 0x1c2c3848b7b12b1 0x36c0c58339036e) (w 0x8f6086813083df 0xae40d9883f02fe 0x404135c1ef1ab6 0x12405242838006)) (q (w 0x345c03483130862 0x2ab408382730326 0x1c04387870b123a 0x13f4020816c814b) (w 0x5fc4cd810d026a 0x1c2436980a50a56 0x37c0698101014b 0x41e00186210506))) (q (q (w 0x43615a829704d5 0x345c139857f0c89 0x2dc1c387110ce6 0xacc358852b16f6) (w 0x184405282970d2a 0x43406980df01c6 0x882052c1ef04c2 0x158c1d68c1f05e2)) (q (w 0x41c052853508c2 0x14fc65b40a58006 0x2de51687431392 0x28b2083c187056d) (w 0x5d40f58ccf0cde 0x9ae06d81b70e0a 0x6cc14b8d5b0571 0x2740994283945a))))) (q (q (q (w 0x161c15784250262 0x14fc382891d196e 0xad415c866f1392 0xbc614186211ab6) (w 0x6342bb82810719 0x41418e84230142 0x12d439a43078262 0x19240038585020e)) (q (w 0x4cc236827300da 0x5ec38886df0e7e 0x1d443838717063a 0xadc1418733081a) (w 0x21dc17d8aba800f 0x2840c6805d0066 0xa0c18380070846 0x1a5435a853f056a))) (q (q (w 0x9ac30c82f1052e 0xca42c340078c42 0x12ca02ec91d196e 0x140c23682ef013a) (w 0x5ec139805d0802 0xae411e813302be 0x1d1c3aa870f055e 0x1c043828d5b0d9a)) (q (w 0x19c414b82990e16 0x1abc35583970cde 0x18841358283000e 0x5ac0208134800f) (w 0x9d855e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2152194793878096603299919458937786179690864684),(2,1491011),(3,95037580808971387508499479569741514427756027477657457609612296212),(4,76473450434696401502257238),(5,139103723774005),(6,16980287575),(7,16175112405),(9,14631420108),(10,15101255893),(11,9335088452919339302966),(12,123709285892160),(13,123708011634800),(15,459420492735373365),(19,2576145826152975159098152583602222),(20,37936842579973),(21,127008962560183),(23,1135034661728469097),(24,127555161342088),(25,139103321989303),(26,117108995416116),(27,9445872500154503004286),(28,34088551882759),(29,138552827977780),(30,959372835784204340),(35,4764893191),(37,32039928803547739469381652),(38,574471886044267682214939123808),(41,4868318109604165922084120947654791),(42,8892375605650248097928),(43,1031442526463115316),(44,477438191860432983),(46,1260136400722567396642603128565701950648467500),(48,477417848747499549),(49,55531041890309),(50,16107708528),(55,314470925970268385673990357028),(57,1122439),(58,1013427578130890780),(59,9798992004),(60,1122437),(61,1187977),(62,1013427576855461974),(63,44531429889935437517165440723790659588),(64,76170886965419913675849862),(65,1135034664949194806),(66,16911966263),(67,1080982120351064196),(68,1135024214086041652),(69,139103321989175),(70,609131789255338256202973634643),(71,69825297080375),(72,10134134813),(73,574474001664461021613124935812),(74,12953460911),(75,16980295806),(76,30226281675577079130800132),(77,15369691349),(78,119988322846210446078304260),(79,1260141845572805982780586939838649395300384812),(80,61662338063266454308306972),(81,1769950940997263366),(82,17630779751449367374232939300923979673055682478124),(83,7047507517102942773384),(84,1035953271506542656),(85,16107044928),(86,139095066730549),(87,62128917176352),(88,1040432127760121943),(89,15100207189),(90,16979255381),(91,1416251145018555495385474414298507895048929285),(92,17614360195767043808338083796194877444),(94,8449617710279448502293),(95,963886877013344311),(96,968391030155214901),(97,572014334193311791),(98,1139516820543406132),(99,1139543212245393460),(100,127008962437172),(101,64986515060297305875529779),(102,8707908163813706997813),(104,4685950429613403856925),(106,16913187028),(107,50583239565331),(108,8781519478279179124878),(112,46732801024005),(114,1139543209829204020),(115,1013427578131193942),(116,2150187976495581556580910224474151),(117,468430992672219143),(118,106115153920052),(119,14942277077604128309252),(120,117107988783156),(121,252559717577885209720439062532),(122,126450683084828),(123,117108525670452),(124,117107988668468),(125,9335137995816191041589),(127,8560302679978587766980),(128,8523620411),(129,1071984270166769830),(132,30240126795795),(133,7010587003509603074183),(134,1416251145350862541373424949164893600378880020),(136,103363288014900),(138,1085494518219284663),(139,1135023664799686749),(140,1085494519159070935),(141,3691225096),(142,876631),(143,125906363514932),(145,118210252169351),(146,9445872500154973216928),(147,15101280465),(149,139103321989277),(151,118209782268051),(156,1080987618579972151),(158,139101174423664),(159,4169459613798752862253),(160,8523726907),(161,1080990919531618510),(162,8781695141207990845655),(163,4685981958661636341798),(164,35738289143837),(165,262470492037476332792856158212),(167,1026926830194294880),(169,8523409194579947683904),(170,8302003212649144778806),(171,1139538264443338925),(172,3800484172986658881542),(173,4685941425715100115014),(174,16174760113),(176,14362787894),(179,139103523487844),(180,6375858196),(183,571992890495377453),(187,16175145189),(188,8265105201110352314453),(192,9335137994716412035158),(193,125906699345972),(194,4169441595550878670901),(195,4501496501875354517541),(198,15503646887),(199,30831298131830041766961156),(203,3800484189479333322759),(205,29140413759493),(207,2150175606767775981934046473355292),(208,8855400995527280353366),(210,35738289020960),(211,1108009217821393103),(212,69826371133487),(213,59380540940356),(214,7822239228153448603702),(218,69826572460079),(219,32439150026772),(220,1139543211977056444),(221,8523422688884007436341),(222,139102583947390),(223,123709353599109),(224,15369281588),(225,1080990919531438263),(226,15089819494550314680328),(227,72543998654944558195810356),(228,172882219891467664330893237083095238721542),(229,534855083486272505822936105063),(230,534855082268683806469490794558),(232,572013781216280623),(233,2576145826152643252826559937437740),(234,1324087980348203014),(235,1324114369164197927),(236,1324114368627269638),(237,12282355879),(238,11745419399),(239,15503581351),(240,12282290311),(241,963886880704430134),(242,1044962118955237511),(243,123709420126272),(244,450407795855368221),(245,1787965339506810884),(246,4685981958661636489263),(247,2576145826152753825188116450082845),(248,139103255052384),(249,4685968442364458082324),(250,96768164659336),(251,127555161342116),(252,1044931881714614408),(253,9076843019995104592008),(254,1044962122311188663),(255,127555161325704),(257,32038969482773467121319958),(261,572008833413980207),(262,46733606740021),(263,130857387729079),(264,2576138398512481304993860455464980),(265,8523368657785120546952),(266,6980034645),(267,9076667379610442629286),(268,12483674284),(270,968380035039068307),(272,2292184664061653044444680373518352),(274,508967238012215341),(275,16175145191),(276,972894628037574769),(278,130307698565256),(279,2150175606465360032561456713416748),(280,117112150016204),(281,2292174748450641597603655412924420),(282,1040449725718372535),(283,959372834509135924),(284,4706091023448653364388929567383605),(285,15033172055),(286,2147647495),(288,15436791910),(289,4685950429614880497685),(290,468430990793498671),(291,139104327958615),(292,35738087759892),(293,118761551667348),(294,1974505),(296,11074052148),(297,10804690952),(298,11611185204),(299,1107991623890296884),(301,132504104517768),(302,572015433302425665),(304,314470019349523999667450642460),(306,30240126795781),(308,1044958823038181559),(309,262474724126350168242038079517),(311,8855477612803086016658),(315,17614380564832148089224198570364862484),(316,16174686383),(317,9076667379610039926836),(318,103366039601204),(319,1085494518219137190),(320,12953460909),(322,4132561619849797025836),(323,21103725760616665366321801553984733228),(324,123709353599123),(325,12953460881),(326,16174817457),(327,16174686353),(328,56631627087879),(333,1139543211977195735),(334,549493036313665555),(335,139100503253044),(336,12282388532),(337,12550823988),(338,12013690932),(339,74357498046830842310082724),(341,2231327531125884027896671909560364),(342,968374536339898420),(343,218257487486980),(349,118209782014004),(350,103366039732276),(351,6612793470969416155978833913626656),(352,97867541938228),(353,846774597487591476),(354,103365100077108),(356,1153060609002528820),(357,7181353014),(358,139102583701558),(359,14647097636781151150089),(360,138551350870071),(361,76473450466227646342152368),(362,69827176570927),(363,279806488991766927854182768644),(364,9076622334260735811613),(365,1085494516071661704),(369,69823878667337789590192181),(372,15638257893),(373,33539064520742),(375,1567305453124878364),(377,138551351042135),(378,2150145887743429941189074902745092),(379,1908965),(380,10133872669),(381,1908967),(382,3837386691972967079983),(383,1139528367697559616),(390,8523276338),(394,9335092958718191763509),(395,572015431222042679),(396,972894628037574788),(397,3557064723),(398,32039854985043497655132164),(399,8523726903),(400,1035951073892573280),(401,106115556941876),(402,138550679953461),(403,138553901883497),(405,7114072119),(406,97926681156481205154250756),(407,262474421747321318592741810196),(408,139100905775156),(409,53882311630898),(410,3911092585332436369428),(413,477428294107963424),(414,96768030212135),(416,1787959292192882708),(418,131948912058423),(419,117653516066871),(421,2150190462954056196874644654227460),(422,138548129570849),(424,712789),(425,4685909891169510760502),(428,869299194304897169),(430,9076662876008936013876),(431,12819284141),(433,279806488991766927854182768649),(435,1080989267780247616),(436,34156065550752798139129876),(438,127556302176401),(440,10000015415),(441,8560320698225455177864),(442,262460819782265594581669380116),(443,1080989269256642646),(444,2576128494387962280992435463430165),(445,1080950232232017972),(446,1085498367583903910),(447,119860794851473),(448,2150175605558665681360733757341713),(450,123157516910657),(453,8560329705424642769032),(455,127008962699430),(456,131954281152567),(457,69826169716801),(458,572010484761903169),(459,262462633466142923903941705748),(460,9445872508949119819921),(461,8892344072203230396550),(462,9335137996365679485104),(464,9076622325468803874867),(465,1196169),(466,9445872508951737442468),(467,1459212463857246212),(468,132505446367332),(469,2398355985748044693527),(471,103366039478324),(474,1468287283748200454),(475,12064458881523320717328),(476,1153045214095081632),(477,382843355278876701),(479,15100371030),(480,131948576833584),(481,1468229559387799623),(482,1468220762757849094),(483,14227628085),(484,38387564205356124308086804),(485,1416247061962520352195349983229221725108666388),(486,17614096554156082120664081284722950172),(488,1013428122114498581),(490,139103321989246),(491,1139528366354497600),(492,8855450583501759750165),(493,69823350874157),(494,968343195560091669),(495,8781469890299732607030),(496,8781298753513892528144),(499,3911146639523953696797),(511,1567305453124837404),(515,4685909891720541642772),(517,76473819441645366543835308),(518,15053020595190753755202),(524,6752080350259691896919),(525,279805884492008677734298812444),(528,1139543210634780829),(531,262471399174598938578800623644),(534,35737685041181),(542,103366375276596),(545,46733271146501),(547,1139511321575858228),(551,1153045214095073300),(554,139100905914420),(555,1107986125392363572),(557,32040260876468462656159764),(558,124807187562548),(567,4362240008),(572,4685941425712012869679),(579,117572721907934708323794988),(587,1139516820878950452),(599,1139516820879081524),(604,11073994836),(611,5704491030),(613,1153060609606557748),(614,106115557081140),(616,959348643239321652),(617,1139543212245393596),(619,9445818460806795747517),(629,4058752127208774164559),(637,1130522268155822230),(642,138553902006377),(643,1153060607525888052),(644,135802303840308),(646,8523358268),(652,9335183005420361007156),(655,139101174472756),(658,138554573111401),(662,53332421550112),(669,1153060604506112052),(672,103364630306868),(674,139102516387892),(681,8523620407),(685,139098758209588),(689,572019281593229374),(690,1044961022799028276),(710,1135033561142566982),(717,117110606028852),(758,105007723020320),(759,1139514613868953628),(777,1080994217999302828),(794,1080995317578129614),(811,572017630178107414),(867,1751936540138848260),(869,1769950938648330244),(870,1787965337157812228),(872,1751958533056086060),(873,1823994134176776196),(875,1153060608197116061),(876,2435051291319650533380),(878,3318025),(880,3318029),(881,118761551274131),(882,15089787958355189424134),(883,572010485097168925),(885,3318043),(893,3252519),(895,3350823),(896,1769972931565568044),(897,69826370822199),(898,1783483730447679532),(900,1819512527466643500),(901,1842030525603495980),(906,14499618272979467206722),(912,2679109),(914,3318085),(918,6632662411320140293001569326694466),(919,3318087),(921,14942340130748496445506),(923,14610298737421724516418),(924,3318097),(925,3318109),(926,98531513050719486512644174),(942,32946918338680239438708780),(945,125908511531156),(947,21441953300487),(957,56631627399206),(964,69826370871355),(973,1777731),(984,139105000063037),(986,130857387729111),(991,69826371133505),(994,572019281996062790),(995,59380540940324),(998,1824004582758588422),(1018,54429382639636),(1038,18279035134983241956673669065528148034),(1050,53332153114679),(1057,123314344747336099095494722),(1065,118211794436118),(1073,32989040254996),(1079,968374535333118078),(1112,131956832239721),(1114,103912372183072),(1118,106115691372716),(1119,1080990366620786742),(1125,46733271162933),(1126,46732801212438),(1128,1071984270166614182),(1130,3837386693624248025165),(1134,8523595831),(1136,55313042229327946379411543),(1140,29140346839060),(1149,119861197504711),(1150,8338793068526037368886),(1152,1040450275608510614),(1157,572024229194113079),(1158,1035953273654026336),(1161,30240126828564),(1166,262470492037476332793191841836),(1170,572019281996005467),(1171,118210855846020),(1182,4362526773),(1186,572019281996062765),(1190,72846562326919316090921136),(1192,70126220825214540153864254),(1193,67623522172948),(1196,1010193228122421062063626649629),(1201,1044961022799683748),(1202,1139543212245655740),(1204,69825498456112),(1211,32040223973969267557703684),(1212,38387453542906633537437732),(1216,69825498578976),(1218,571992890495336480),(1219,3837386691972967055367),(1221,34088551882790),(1222,139100905914525),(1223,69825498619933),(1226,571992890495377446),(1229,8523620444),(1232,8523620432),(1239,46732935602212),(1242,3691249684),(1246,46732801359908),(1247,1139548160853401788),(1248,572010484829003831),(1249,53332018651189),(1257,3691397158),(1258,1040437078246555702),(1260,9999482902),(1263,30240126844950),(1264,14362091615),(1271,69826371108911),(1275,67625669918740),(1281,819740899793092629),(1282,954848893044170884),(1289,972895730301067411),(1293,314470321470415540720478142508),(1294,1040435979809603719),(1298,1153060609606516845),(1302,454892702778163205),(1304,16913186911),(1313,8855473099851636269140),(1314,127008694296791),(1324,69823350874141),(1328,495453140528439334),(1332,572019282331623472),(1333,1107986125593821247),(1339,8892371098751481725064),(1344,508942496181780497),(1348,131956697186409),(1349,1080989267109158966),(1350,138554573095017),(1355,9224480048822248685746),(1361,382843355748802580),(1365,69825498669118),(1366,123314603042287727034376258),(1372,4161200147),(1375,53332421550148),(1377,572010485097603104),(1378,5704515603),(1380,140754468757692),(1381,32038784983802034472189980),(1384,572019282063188035),(1387,69822679752751),(1389,7674638256169058181253),(1391,508960089911697440),(1392,8523595835),(1393,8523538497),(1395,4161200178),(1397,14430150804),(1400,1071984270166999255),(1403,69825296998447),(1408,127008492937429),(1413,1139543212245655728),(1414,1135025315879510148),(1419,3837386691975785865248),(1427,752158319288533062),(1429,8523702366),(1435,468430992873545735),(1436,1022376496021151780),(1439,572024229395554336),(1442,127008023158934),(1449,35737349513248),(1452,1044953874094424145),(1456,972895731106373767),(1466,16912228447),(1469,122408425186410819356295234),(1470,119688342092277903713206338),(1471,9076883579334148350118),(1476,3984965149814424215629),(1489,3837386693622905561120),(1491,549493036985049138),(1497,17614360195764928077450771906454241284),(1498,468430992672694351),(1504,436900846606229533),(1505,100616454529047),(1510,1153060609606951141),(1521,9076770979996407218326),(1525,69826572460049),(1531,123709488275604),(1534,9445818463007429894320),(1539,5704802357),(1540,69825498677277),(1541,972894631594532997),(1543,118761551708293),(1545,6510010388),(1548,53329870954518),(1551,62128917299217),(1552,712771),(1553,118761551274117),(1555,1085491219550183581),(1556,131948576833616),(1558,571992890495377430),(1561,572004985794388021),(1562,42540184500304883287636205883685912752),(1569,7181320242),(1570,1130525566757953671),(1573,8523276341),(1579,53330676531248),(1580,9335137996365948010660),(1583,14430150861),(1590,1040435979809603750),(1596,88859885128367218314625030),(1610,8523538487),(1614,468430992873914404),(1624,32040076413534073967386652),(1637,53332622811168),(1639,3837377684773577949189),(1641,1035953270835454006),(1647,572019281996062758),(1649,32038674285319895036256262),(1651,9445872508952140120269),(1652,122106193763037305243082784),(1671,46732801130504),(1672,572024230267854903),(1675,62128917282833),(1678,1459226208289464324),(1679,139104060465340),(1683,8523358256),(1685,69826572509271),(1687,468429893160902701),(1688,2150165702038351384813783734198278),(1690,15089914069593136472110),(1697,53330676514864),(1698,436884902143975441),(1703,572024229798355023),(1708,6752310062980900307046),(1709,32038895677780574146494492),(1710,454899300049461268),(1716,2150175606465360032561454028734468),(1718,1157564208629399648),(1719,9076667379610442629270),(1723,9334903781686459678748),(1729,1157564208629153856),(1737,74357793388417197140197542),(1749,14905446628856040955950),(1763,5838905373),(1766,88859885128368867582066694),(1770,1842018981268070406),(1772,572024230469156911),(1774,69825632911422),(1776,141303419248704),(1777,4685981960860726591535),(1781,88255274419400942188396548),(1785,1008892084881104917),(1794,292763115857379348),(1795,126459139047529),(1797,9261310487120478986302),(1806,2435145868011806728196),(1808,30830043577577798159638532),(1810,31435797993673398306627605),(1815,1112516666678870180),(1822,88255274473445787856699396),(1823,2150173129678587115110931150110740),(1825,572019281996005441),(1827,32038895677780574146437148),(1840,574473094822490829554969542788),(1843,2150185501824502583400235148558340),(1853,1080989269927731296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716364 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc0b28ddd00b9 0x274096817b00a2 0x1c14135813b055e 0x37c38486d30dd6) (w 0x176380870f01a6 0x174349853f0d69 0xb7417d88d080bb 0x286050818d0d1a)) (q (w 0x3892083c1870565 0x1404083415f8cde 0x9cc236816d0c92 0x10609a80690082) (w 0x104096816300a1 0x108c48e83a702be 0xcdc35786ab0142 0xf0c0eb82af00ba))) (q (q (w 0x1d1c36986f90e1e 0x1c146ad87270e62 0x186438587090e02 0x1c07180d301be) (w 0x312c310826b01ea 0x21da020c0a50006 0x514433405183ce 0x2b8429382fb1602)) (q (w 0x3d400380e30082 0xc625861904d6 0x1ac2003c0a500a2 0xad433586b302d2) (w 0x219a020c26b04c2 0x38c575805d8032 0x1440038041019e 0xad2003c003014a)))) (q (q (q (w 0x1ccc335871d0622 0x81c2b18dd91556 0x17dc5c486428083 0x151c0a583cc8143) (w 0x29600182b5145a 0x36c02e8b0101e9 0x149c05080a501c6 0x19ac33386930d6e)) (q (w 0x6d416a835700a2 0xc00382070c46 0x22141c7889e8007 0x7c4114007831a) (w 0x1e4548007003f 0x634442812f05c5 0x221457588748143 0x22ec1ea8892814b))) (q (q (w 0x4dc13286d8820f 0x1e0038106825b 0x1c2be80a1003d 0xe00181071152) (w 0x186447e826110c5 0x20ac41887b50af2 0x186413040079076 0x312c4ea810d0206)) (q (w 0xf3c17d8007105e 0x20ec0f7882b1062 0x38c5758828800f 0x1e4158007019e) (w 0x137c1fd84a90745 0x13bc522812702a6 0x4361e782fb0d16 0x43441681b5000d))))) (q (q (q (q (w 0xc418882b1076 0xd0c07489948007 0x2914093838a800f 0x21e4443814b85f6) (w 0xaba0a9c3df041e 0x19c0a98349016e 0x18407a8131026e 0x2de31086190492)) (q (w 0x54e0a9807b07c1 0x254a05bc17d016d 0xd2415786b30042 0x2dc0be8131026e) (w 0x9741248705000e 0x3ce1a180f2816f 0x1a409a804900fd 0x14fc09d404984e2))) (q (q (w 0x1c140378069813a 0x14341a483030562 0x1bac369804902a6 0x97407a8ce90dc2) (w 0x37c06980f300c2 0x1ada024c17d016e 0x18643c4834900d2 0x1c1437586d302fa)) (q (w 0x12430c87890e12 0x18405b80df01a6 0x1a612483748093 0x1a41b280e91315) (w 0x7e2034c24910c6 0x98c44f82e90972 0xa4c172833718ae 0x8c15b87f50b16)))) (q (q (q (w 0x19c0c282330042 0x4c409b823d020a 0x208c346818d032a 0xba42bc8d9280df) (w 0x54c44f82e504be 0xadc3fa858b0526 0x8cc010806b0046 0x4c409b823d020a)) (q (w 0x208c346818d0c7a 0x5f4454832b00de 0x38c05240218092 0x1240108023819e) (w 0x99c0be8b528043 0x2062001c0030042 0x229c418813d1896 0x20ac09e88128043))) (q (q (w 0x4140bf88528093 0x312c024806f968a 0x204203fc0030042 0x219441481151896) (w 0xc01080ab00fe 0x149c46e882080ff 0x21cc41c8b01022a 0x84055807f1106)) (q (w 0xb3c382407f8006 0x5fc0808131026e 0x3846b4409d81c6 0x6a409b823d0c52) (w 0x2740bf899b158a 0x206203fc07f01c6 0x2764538831027a 0x2de41681151029)))))) (q (q (q (q (q (w 0x4641468de11869 0x13bc00a848b021a 0x27411383cf016e 0x2ac03f80511896) (w 0x7c083407f8006 0x22a4442883b022a 0x7e00180ab00fe 0x1fe5a2810510a5)) (q (w 0x49c1c5806708dd 0x223c17d83d9148a 0x1ae409240d39102 0xa3c3c687810f06) (w 0x4a448981af03ee 0x149c1b781730322 0xc0c003820b15ae 0x265461683ab039e))) (q (q (w 0x26fa003c2950686 0x20540c6837d1c16 0xd241318301073a 0x3a61138d270a1a) (w 0x1540c680730101 0x3a44488821002a 0x2632074c0d3044e 0x1ae40dc8ce70c5e)) (q (w 0xc044df866281e7 0x1a64693850d04c6 0x1ae45bf80f30026 0x21dc0c6868d0916) (w 0x3a444187a11026 0x3d40698227000e 0x7c001806104ba 0xcfc6a286d8800f)))) (q (q (q (w 0x4dc034823d0212 0x99403f887501c6 0x26fa03fc19500d3 0x19f43d780d3931a) (w 0x7f416c827f06fa 0xf3c03f8823031a 0x221445482270d16 0xdc033825280ff)) (q (w 0x35b444983dd00aa 0x89c03f88851176 0x1c45488bb1172 0x21c2001c003003e) (w 0x66c7104007802a 0x41414e89df1a1e 0x149c58084e910da 0x1a2c33984930d62))) (q (q (w 0x21f44598295079e 0x179c2f488a10596 0xe00185eb0412 0x301c1d182131079) (w 0x1e6c42083cf1426 0x74a00fc005109a 0x12cc25a85170aaa 0x63c0148265157e)) (q (w 0x38c1b4403781c6 0x7c04d886b00ab 0x5e045801680ff 0x222431e807f1161) (w 0xc0108831002e 0x3d2010c8a7003e 0x7c010806104ba 0x1fe01588108043))))) (q (q (q (q (w 0xb9c4cd81a9045d 0x186440884410432 0xac31a815703be 0xf3c2bc838f0f6a) (w 0x6ec09783a28213 0x4241b38a8b031a 0x171400f806f1896 0x2c0443941098c7a)) (q (w 0x18d44108459006e 0x2a341e787b50056 0x7c31e85cd0212 0x20a409e8810806f) (w 0x6a433583968213 0x14e430c86b10d6e 0x1aec6bb8ac915e2 0x34a08cc0ab027a))) (q (q (w 0x23f4081827f0cfa 0x38c08c879913aa 0x1bc6258109131e 0xc92069c3cf0156) (w 0x2ac0698839022a 0x7c00185c5006e 0x1fc43440378042 0x7c12e803680ff)) (q (w 0x83403182f4806f 0x4560be80d381c6 0x205473d8a1304dd 0x4961e7801509da) (w 0x4a61b3814f1515 0x23f440a86bd089d 0x15e43da86350056 0x49402e80e30252)))) (q (q (q (w 0xf3c31e85cd1896 0xb4c146810c8253 0x4a40558c4b016e 0x240205bc3cf0b8a) (w 0x19c2498d0f020a 0x38c1cf838b0966 0x291402e80ff024e 0x2dc44884ef002a)) (q (w 0x254205bc3cf0b8a 0x265411c81cf0a4e 0x121c1b740ff8686 0x26471e82710dde) (w 0x1b7402180e100da 0x38c6748131026e 0x1fc036c17d041a 0x3fc31e85cd024a))) (q (q (w 0x132092c5c5079e 0x542768815046a 0x1361e785c5168a 0xf64094c17d0669) (w 0x4a09dc871111e 0x3ce522826901e6 0x54e433879f1022 0x221c40b80f30f49)) (q (w 0x4ec0a980fb022a 0x20c02685c5003e 0x2dc03080ff024a 0x17140108037079e) (w 0x3872010c01f0006 0x343c4ef819b0326 0x13a414e8105119a 0x310c580849310da))))))) (q (q (q (q (q (q (w 0xa541e785271116 0xb2c59583bf0d16 0x842f585e91142 0x270c43a4021803e) (w 0x84454806f006f 0x208c01580a0809b 0x22a41e7883b009a 0x7c034404d8042)) (q (w 0x1a60ca88b31152 0x2d142768c0f10dd 0x21d40ca80d280df 0x7f444f868300de) (w 0x13403488230056 0x22cc00f80030b8a 0x13601088a9079e 0x1ec3c78191026d))) (q (q (w 0x20ec093838b00ce 0x224c1ea83d1148a 0x8445488bb009a 0x8600f80030b8a) (w 0x18f42e681c310f1 0x154c41588130092 0x220c43d801f0006 0x21f400f825d0042)) (q (w 0x29dc1bb404d8042 0x1dc1d183d306e6 0x171427881bf0512 0x604036888080d3) (w 0x21e2036c87d0afa 0x1a4432806d022a 0x21f400f80610f42 0x134028887710f6)))) (q (q (q (w 0x84441801f0006 0x2c2001c021110a 0x90464a81611462 0x2b4010c8bb098a) (w 0x88c43140038006 0x2bac435404d9226 0x303a034c0cf01c6 0xb5a036c4a109da)) (q (w 0x1b4435817f15be 0x48c10e8077003a 0x27400b88bd1112 0x2064453801f1062) (w 0x350c07a401d898a 0x23a400e8309085a 0x81410d8069009a 0x38c62580a4803b))) (q (q (w 0xc262804d019e 0x84c0bf881480d3 0x54098813300ce 0x1be5a2810509da) (w 0x13b403780cf0979 0x53c417406f8942 0x2a8c1cf8315102e 0x6bc0d8807f131e)) (q (w 0x462041c30f0572 0xbec405881106c6 0x14e40bf8ccb026e 0x18641cb86b6813b) (w 0x2740c681030196 0x5fc29c8131020a 0x20c17d82050402 0x131400f801d079e))))) (q (q (q (q (w 0x67409383b8803f 0x202c3cb8a450d7a 0x434416409d902a 0x6340fe8685042e) (w 0x86c041801f013a 0x741e782fb0d16 0x6c459c81fc803f 0x1fc40885cd0bf2)) (q (w 0xbec00f80e30212 0x1bc1ed801d079e 0x7e0348003003a 0x13b4109807910dd) (w 0x38c702406f968a 0x20ec0be806f10ea 0x7c411802b0142 0x7426283cf00d2))) (q (q (w 0x312c45d401f8006 0x20e43df80e880d3 0x15cc30c8217027e 0xbc081889d0d0a) (w 0x20840c6802b03fa 0x22ec17d83cf00d2 0x131400e868b003e 0x221200ec0030436)) (q (w 0x74120800b1896 0xaa41d181ba803f 0x12410b863d0386 0x204c346818d1056) (w 0x2214005821b07b6 0x904001800b003e 0x844414003803a 0xdfa001c01d0006)))) (q (q (q (w 0x4f4417400b8906 0x7bc130401d902e 0x186c3818027044a 0x29200fc29508f2) (w 0x14255801f06e2 0xeda010c5cb058e 0x30a41e0873d08d6 0x81410485e70bd2)) (q (w 0x18f42e580210812 0x6c417e834a8043 0x994148857502b2 0x312c703817f0752) (w 0x9e16380050b42 0x6cc1d387210e79 0x225c3e381ab0b92 0x102420185e70bd2))) (q (q (w 0x2ac00780270bca 0x7ba010c4ab0042 0x172c06d83c9036a 0xae0608796804f) (w 0x33c1e481b50795 0x172c30d8027097a 0x8416584ed0942 0x146c39b402f8006)) (q (w 0x62c373899b03d6 0xb2c0c58b17199e 0x3c00e85750b92 0x2d644d040698156) (w 0x1b8c61183a3124e 0x2ac12680690056 0xc01084ed005e 0x4f42e58ad0805f)))))) (q (q (q (q (q (w 0xc0178005104a 0x1a60a680c0805f 0x2d8403482290f5d 0xbc41d8823027a) (w 0xc25084ed0042 0x11ac2ab812c8043 0x30a414e898701c6 0x17ac2f48b2b10da)) (q (w 0xf1c31e85cb003e 0x312c01b402f852a 0xf241e540378042 0xf12037c61b0b96) (w 0x1043968245008e 0x1bc0f6846508c2 0xb2c01385cb0792 0x2bc49284268083))) (q (q (w 0x5fc4cd85391342 0x9c02080e300f3 0x1fe1658003078e 0x233458b85170639) (w 0x18c0bf899b0a5a 0x134c00e8cd30aea 0x2ac2d0813d1aee 0x38c3d882b48107)) (q (w 0x110a04ec0cd0cfa 0x14444bb86a70602 0x353c25984b10856 0x19f404e866b0ce2) (w 0x2ac00e8601019a 0x1cac15f409d81c6 0x145c42187150dfe 0xb2c5618b1708b6)))) (q (q (q (w 0xb2c04e80a18aea 0xc0468f409d81c6 0x26430082b5019a 0x10c04e85c90152) (w 0x5fc466813701c2 0x934071898f0106 0x168403f80ab0212 0xb2c0018021078e)) (q (w 0x15409e4083806e 0x20c41d882310ea 0x841e380370596 0xde2a988848043) (w 0x2104024802700f1 0xc01b84ab10fa 0xde01088850042 0x12202ac9c310c9))) (q (q (w 0x6f407180550082 0x84420803710ca 0x106408440218006 0x6f42988c9502c2) (w 0x842628351001a 0x47416540218006 0xdac18180b8806f 0xe4c1a18c2d02de)) (q (w 0xcba024c2c7000a 0x1402488b30046 0x13140ca82c704ca 0xac61183188047) (w 0x143cd806916c2 0x8c01b84a104ba 0x972015c0030042 0xdc0158055878e))))) (q (q (q (q (w 0xae00180210046 0x13b46058b610631 0xcec43a40698942 0x208c03087af00d2) (w 0x8c01b802b10c2 0x8e01081950006 0x6544e082650091 0x126420825c8057)) (q (w 0x8c0108055001a 0x84001802b006e 0xae08e887c8043 0x860118021012d) (w 0x1a40e582f90f45 0xc846258815027a 0x168400a84ed105a 0xa406b8bb28047))) (q (q (w 0xa541a083bb02a2 0x38c0db87051196 0x2646f589bc80ab 0xd5c0ea406981c6) (w 0x18942a38a610d6e 0x1bf43958069057e 0x2b1436986cb0de6 0x38c09b823d01c2)) (q (w 0x27c212822080f3 0x20e071861b0792 0x1a4c5da84250eb9 0xb540f68de30cce) (w 0x38c1e480830186 0x1e60ba80788107 0x8c02e8c4b098a 0x33433e8bcc8133)))) (q (q (q (w 0x746c1809d8c02 0x17142e485cb0156 0x3bc05d832c813f 0x1bbc37986c70e4a) (w 0x391a034c0e300d2 0x286c0ad844913de 0x6c41998cb10d2a 0xad425988d50ce6)) (q (w 0xa6405d831b01ae 0x7ca052c57501c6 0xafc31283ff0a8e 0x1b2c37e874f0e56) (w 0x1a405286d30d9a 0x4c409b823d01c2 0x93404e40a581c6 0x76055801d1b06))) (q (q (w 0x81c16a808313ed 0x27c071801d00de 0x11c0cb877a803b 0x123c3c1408381c6) (w 0xb9c0ae839d0cc6 0x34bc13082770c32 0x2ac6c1824d1cce 0x84204ec57500de)) (q (w 0x20c04e862706ae 0x2940bd801d00c6 0x1314625809f0132 0x76011805d01c6) (w 0x74031c3bf1115 0x3400c401d898a 0x1460f880510166 0x8c00e8c0700b9)))))))) (q (q (q (q (q (q (q (w 0x41c41d401d80a2 0x242a00ec01d0047 0x10cc2068693174e 0xa5431285a908e2) (w 0x199c275405d932a 0xe4c68882870d6e 0x64413240998686 0x26430d828500ba)) (q (w 0xa4516802505de 0x34d436987390e76 0x2ae401c82491b56 0xde4489886308f2) (w 0xe4c14a834302de 0x9d2012c01d098a 0x1ac1a48d27028e 0x18941e24029826e))) (q (q (w 0xa201cc2ab18f2 0x1c3c0008ce302fa 0x61c982490e02 0x11c07587670b65) (w 0x38f433782990da6 0x1c2436886ef0002 0x349a000c2490726 0xe2000c00111d2)) (q (w 0x1c0437c87090e5e 0x296401280008053 0x221a01cc01d098a 0xc24143405d817a) (w 0x21c45218e430a8e 0xd24286830112ca 0x33c02e8bf710d2 0x13141c985a10072)))) (q (q (q (w 0x1143bd4039803a 0xa459b80470266 0x13141c982491aba 0x1622022c575003a) (w 0xac43928c9d1a3a 0x37c28685751b56 0x941c98039008a 0x8400e84c514b2)) (q (w 0x30c69340258006 0x1166ae80288073 0x24f400085750106 0xe401280e3041a) (w 0x8400e84c50726 0x240d040258006 0x30cc0b788650132 0xbdc1b94009858e))) (q (q (w 0x924022404789e2 0xed46e640458aea 0x92c37c872b0462 0x11406780a3097a) (w 0x1dc01f804710f2 0x13c437181bf0746 0xac52c88650f42 0x2b8c00e81f10012)) (q (w 0x2600e8039003a 0xe400080830089 0x2cc000c0e3127a 0x9401581f10012) (w 0x260018021003a 0xc2c431803700c1 0x960018021003a 0x9201bc32110cd))))) (q (q (q (q (w 0x9e436b402581b6 0x1e7c434839d0073 0x1c35c8025002a 0x171401085a1006e) (w 0xc00485cb0b92 0x3840218068800f 0x960718131026e 0x74003803782fa)) (q (w 0xc00485c90042 0x1160c08880800f 0x1d435c80391615 0x11400681e9048e) (w 0x172c00381f102ce 0x8400e80090b92 0x5441e40078006 0x308460388451082))) (q (q (w 0x21d2003c021000e 0x2604b8893002a 0x2407188b30251 0xc0108007003a) (w 0x33c00f8040800f 0x3c3b180ab0a4a 0x1314457885d0b42 0xef459381fa8013)) (q (w 0x22dc2728067049a 0x62c0138105026e 0x22bc42e80db1832 0x2c341d0401d8d1e) (w 0x266c0cf83331846 0x1eb40bf8b1716ea 0x154c410868f003a 0x24282889d0aea)))) (q (q (q (w 0xc457885d0b42 0x1c43984ed0942 0x22bc42e825c8013 0x162004c0070012) (w 0x244418531115e 0x1fa004c003000e 0x12ac0018351005e 0xd3409b401d8012)) (q (w 0x73c0fc806700f6 0x7441cb81af1316 0x263c0718295135e 0xa3445780090006) (w 0x7445b824d1072 0x1724050401d800e 0x38c00e817f004a 0x2174004800306a2))) (q (q (w 0x22bc42e825d000e 0x371c4414009800e 0x2aa00ec891002a 0x743d68c271a56) (w 0x224400a88831072 0x224400a888315c6 0x1c004800310e6 0x1340e88054803b)) (q (w 0x1e200fc0e3052a 0x7c410801b0b96 0x22441a888af10ba 0xd5c20d86b6803f) (w 0x23403784b10186 0x1a3c00d85cb0c36 0x20e400f8c4b1042 0x13bc07188af10ba)))))) (q (q (q (q (q (w 0x6e44884ab01aa 0x6c00085c9006d 0x741a888af10ba 0x22ec00380030012) (w 0x1c40294001800e 0x20aa001cadb00ee 0x2532003c87700fa 0x4344154009851a)) (q (w 0x54408401b9062 0x39c415401d9026 0xe0058002803f 0x50c13784a9034d) (w 0x20e2005c4ef0d16 0x3444104021801a 0x13b407b8b610f5a 0x22ec457876300ae))) (q (q (w 0x9600088830942 0xc9c00788e1116d 0x27040b080c90482 0x401284c50a62) (w 0x54441400f9176 0x2f0a007c00f1122 0x2241b5813103c2 0x60c08f8301019e)) (q (w 0x1314042816102fa 0x220a007c001001e 0x131401d40158136 0x40078839002a) (w 0x195c08281cc801f 0xcaa00ac61b0686 0x22cc19540258726 0xbe04a8218804f)))) (q (q (q (w 0x1172015c02b0655 0x258c01583d70a3e 0x26c0e084ab05ee 0xa9a015c001001e) (w 0x7041d882f71c5e 0xde00081830542 0xe61b58bc30261 0x60c22a81db006d)) (q (w 0x3c04d802b02c2 0x5dc1d2400f8002 0xae00081c10d72 0x46a01bc45d0b31) (w 0x411b404180ce 0x25419e89d2808b 0xb1416084cd0526 0x46c4da8067019e))) (q (q (w 0xd2023c00102ea 0x8b401b40358002 0x40e081ff0456 0x31641988d1e806f) (w 0x40bb81c10c02 0x20d44e08874809b 0x208c121840680a7 0x14e02988111036)) (q (w 0x156007855310e9 0x764035861b04e9 0x1bec3668711038a 0x2cfc5be8b7b1086) (w 0xbb4047870305d6 0x410f85171596 0x2ab4388827480af 0x12c1c08dd50f9a))))) (q (q (q (q (w 0x15c2ae85610a6a 0xf9c56b821f0226 0x2b0c101836b1572 0x6541a18393130a) (w 0x972025c055004e 0x12c41180559036 0x12e007800500a6 0x400780c710e5)) (q (w 0x22ea029c00f1052 0x22cc1f387af009a 0x12c00280530aa6 0x1504088807680a7) (w 0x208202bc0010646 0x14c40580c700a6 0x22ea029c0010096 0xdc416240598aa6))) (q (q (w 0x7042a9883b0a3e 0x16602580590002 0xa8c0ff8037005d 0xc8c0e382bd00e6) (w 0xbe00082f70382 0x11ac01781ad0ac1 0xbdc1b687790326 0x202c029881f0382)) (q (w 0x400780590096 0x7fc0398056806f 0x40bb81c1051a 0x14e00080c68097) (w 0xb0202bc0010579 0x413e40598002 0x18600082c280bb 0x3da034c0010589)))) (q (q (q (w 0x4078406b8002 0x1c600080f880df 0xa8203ac0010549 0x415140798002) (w 0x1fe000851e80fb 0x111a041c0010879 0x426640858002 0x23600081108113)) (q (w 0x115a047c00108a9 0x422e40978002 0x26e00084968133 0x2b2a04ec001095d) (w 0x41d7409f8002 0x28e00084ca8143 0x141a052c00109a1 0x428440a98002))) (q (q (w 0x2de0008518815b 0x156a05cc0010bdd 0x42b240bb8002 0x306000853a817b) (w 0x1512061c0010591 0x42cd40c78002 0x32e000835c8193 0xab2066c00104f5)) (q (w 0x407240d18002 0xee000803a81a7 0xf206bc00101d9 0x4191403d8002) (w 0x37e000837a81b7 0x312070c0010381 0x412840c58002 0x396000825481c7))))))) (q (q (q (q (q (q (w 0x47a073c0010305 0x414f40e98002 0x3b600082ba81d7 0x522000c00104ad) (w 0x31643d1867d0f62 0x18040708177009a 0x13601b88930686 0xdc02680531059)) (q (w 0x13601b888f1122 0x14e007802b10e5 0xac45d84c50049 0x2d402940ef809a) (w 0x3bc00780d50302 0x1043d64053809a 0x20e4146804b03fe 0xac029817701c2))) (q (q (w 0xd841c88041809a 0x12c09c88368097 0x2082020c041009a 0xdc40a881f0056) (w 0x36c02e402b8082 0x12e01b83848083 0xbc17b80bd01f9 0x15c03a863d001e)) (q (w 0xbe03f809900d2 0xac070804b105a 0x12e01b8891006e 0x26d200ac5cb0029) (w 0x3d443580dd0312 0xc7a00ac4ef002a 0x14e015804d8c36 0x14c4188017114d)))) (q (q (q (w 0xac01b800f002a 0x2c02540158096 0x5600a802b0c7a 0x7a00bc00f017d) (w 0x5c059887d062e 0x540258005001e 0x22cc1958022802b 0xa1a00ac015006e)) (q (w 0xd242a3826d04ce 0x5e30d8e431a4e 0x54015802f1041 0x5c405401f81c2) (w 0x2c40c88bf003e 0x208c40d802b0c7a 0x5401b8815098a 0x5401b800f03c6))) (q (q (w 0x560ed82a68017 0x5dc62c808f0cee 0x1e4007887110e6 0x7e00580e701c2) (w 0x560bb8015011d 0x4c408285ed05bd 0x33c073830100f2 0x8e005817d01d2)) (q (w 0x8a015c00b0d1e 0x3540bb8c590cee 0x7c1a8802b1102 0x20e2011c0e1001e) (w 0x1e40008837002a 0x8c00580e701c2 0x35404e882a802b 0x3c1a880150d1e))))) (q (q (q (q (w 0x7c01180e10016 0x7e01680a6802b 0x35404781db0071 0x33c0738301001e) (w 0xac005817d01d2 0xb7400f80868047 0x1a3c03c81db012e 0x7c0478838803f)) (q (w 0x3a4070868f0002 0x5431e800b01ce 0x27417f40158046 0x8c070800b001e) (w 0x3c00a80d5002a 0x4045e0809e8017 0x2b8c432400f8a72 0x7e0de80d4802b))) (q (q (w 0x152011c5531041 0x202a015c0050aa6 0x154c408402d8aa6 0xae015802c805f) (w 0xae01583851059 0xde06480a100ed 0x12f201cc2c706a5 0xe43cd80ed014a)) (q (w 0x20f412e40398942 0xe616382cb0072 0x12e03880e300b1 0xb2c02480390055) (w 0x32a01cc02b058e 0x12c03b806f0242 0x126347807901da 0xac01c886710ee)))) (q (q (q (w 0x20a4024882a8073 0x21da015c02b0072 0x141ca403984ba 0xb44164053870a) (w 0x87c007402d80a6 0x14e44b4850d15ee 0xb401582c70596 0x2ec0428076801f)) (q (w 0x156076889100a7 0x6942ba83050051 0x2434444836b1746 0x34416f818d066e) (w 0x4c409b81050086 0x1e402a87a31be6 0x5f416382cb0d1e 0xb4007800b110e))) (q (q (w 0x14c41c400f8056 0x263c3cc402981da 0xac007882d0052 0x21f401c400f805a) (w 0x3e007882b1082 0x28c35386bb0c25 0x394014c00b00fe 0x249c5f184fb015a)) (q (w 0xae036807f0192 0x153410c845901b1 0xa434c869b188a 0xa0407281f4805b) (w 0xe402d802c8073 0x1b403b802b00be 0xb603f80c90746 0x1fc14686bb0705)))))) (q (q (q (q (q (w 0x15607180688087 0x77412d405780ee 0x401b405980e6 0xde03c868f01da) (w 0x307c4ac824f0dc9 0x14e40b886b70ac6 0x154c40d879702fe 0x17c19b825b00ca)) (q (w 0xac016803f020a 0x13b462f83a300ee 0x31c01b800500da 0xdc011807f0192) (w 0x1f1458b81c88047 0x1c402a402b8aea 0x8c007402d80ee 0x35bc0298a048047))) (q (q (w 0x3b404d80eb0142 0x14e03f80790d1e 0xba02ac0df00ad 0x3c011887300a6) (w 0xbe06480568047 0x394071821d00ed 0x33c062405781da 0xc34098829300b7)) (q (w 0x31c3d1810f02ea 0x10201bc037102a 0x324016404180d6 0x219c01b8890805b) (w 0x37a011c00f0046 0x15c06b80690c7a 0xde06d882101da 0x12ac01b81171335)))) (q (q (q (w 0x38c23a8e60806f 0x2a40ff88fb0026 0xa3435d824d0842 0x4e00580bb0746) (w 0x206414582fb03c9 0x332c5f5802b0ef2 0x207c02a8a8b007e 0x1fc16583a30026)) (q (w 0x14e40298817000a 0x1572002c00b0176 0x5fc29c8005035a 0x154c255803700a6) (w 0x38fa002c00f0046 0x151c29f889100b6 0x237426382930ce2 0x2114087835515ce))) (q (q (w 0x3c00280231116 0x15c04e88908047 0x3c0028023102a 0x142a98876800b) (w 0x1194289881c8047 0x186c4c08c0908c2 0x21ec45888810aea 0xb445e8a1d0086)) (q (w 0x62c441807f01d6 0x21f4420803d0f42 0xae005807910f2 0x21dc011881301aa) (w 0x1e02016c005001e 0x220403f835917d6 0xde07588bd0086 0xb401b89e102f1))))) (q (q (q (q (w 0x8c409802b10ca 0x16007800510ee 0x39403e80590431 0x11406d8041005e) (w 0x964060400f80d6 0x93403d835f0062 0x10c35d828d0732 0xae00682f28047)) (q (w 0x131401580151051 0x68a00ac00506a2 0x3c01d80d30046 0x540328005098a) (w 0x35464a8108801f 0x541b084c506a2 0x12007c00f000a 0x1401080159382))) (q (q (w 0x8c00a88288047 0x227200ac00506a2 0x902011c00b02ce 0xae26284190162) (w 0x540b0800f0a62 0xea00ac005098a 0x5400284c5001a 0x325401582cc802b)) (q (w 0x1426280d50a62 0x12007c015001e 0x852002c00f0476 0x225c195400f8b9a) (w 0x14045882f002b 0x30c0ae402b8016 0x98c693402d873a 0x14126839d005f)))) (q (q (q (w 0x53c417800b10f2 0x142a8802b102e 0xae005889b113a 0x8e01584c50045) (w 0x26245824d0011 0x1632015c29b05a1 0x284c0978093077a 0x3b41cd80110952)) (q (w 0x122c277839d1042 0x140178011849a 0x2dc0c68a96805f 0x1dc2548121025e) (w 0x1a3c07680eb0142 0xba018c00b00f2 0xb2017c023004a 0x24015402d8d72))) (q (q (w 0xc7c46e86190a4e 0x142a88063000a 0xb414688388013 0x25a008c24d0022) (w 0xc404780b90122 0xae41c880b0d1e 0x2401780110009 0x20ac1a380098046)) (q (w 0xd8400340118012 0x142a88011000f 0x6bc4bc40118012 0x198c04185f50c32) (w 0x1434131830117fa 0x122c35c83491a4e 0x220c409824d000a 0x31b426b86a4805b))))))))) (q (q (q (q (q (w 0x904075818d0816 0x122c01685c50b92 0x220c35c881300f2 0x8c0048011000a) (w 0xb6a008c0091056 0x4d41b7806704c6 0xcdc170810502fa 0x1e4346818d05ba)) (q (w 0x2400380108047 0x2aa003c0050aa2 0xc2004c007068a 0x207c008c17d116a) (w 0x22dc05588810012 0x265718007800e 0x64028803b0041 0x8605984c50aa2))) (q (q (w 0x1e00380050012 0x2c40b800b0029 0x1c2e680168013 0x1ec5408778802b) (w 0x49c1c5817d0692 0x5440c8a4505f6 0x18c0128007000a 0x2600285510012)) (q (w 0x560c682fb0101 0x2e8c4a287890555 0x5e003861b0aea 0x2a3400b8015114d) (w 0x3b40248011113a 0x5f400383610c7a 0x2400582c70596 0x2401288128013)))) (q (q (q (w 0xc044ec805c8023 0xb8419b810506d6 0x21ec346818d18da 0x21e400385cd002e) (w 0x1e4163800910fa 0x26005801102fa 0x20bc0a7808b102d 0x460058551113a)) (q (w 0x29a200ac04d000d 0xb5411f8691144a 0x1fc35e814119c6 0x13c00a880b1042) (w 0x25143e28a6100c6 0x442e3861b0aa2 0x5600380050012 0x5e00280090035))) (q (q (w 0x186429382fb0289 0x22c453831f11ba 0x540f38017000a 0x52a00bc0050012) (w 0x74501813700ce 0x2084095879702ea 0x5400b880b1032 0x56002800903ce)) (q (w 0x4066808d0071 0x21c02580190056 0x1c31e800501a2 0x63478079058e) (w 0x229a003ccdf000d 0x63400381550066 0x541638001039e 0x2400281e70022))))) (q (q (q (q (w 0x1457180208003 0x9c41140018002 0x444240058002 0x3400088ba800f) (w 0x141b08049000e 0xdac0ed8a6a800f 0x1e40188301011e 0x221445d868f02fa)) (q (w 0x1c43a8e07042a 0x2c00080050b42 0x2600088a8800f 0x38c067830100d1) (w 0x2214437813106d6 0x36000810502fa 0x12e4067830100c1 0x3410a813106d6))) (q (q (w 0xcdc082817d1512 0x6346ac802318da 0x14003800900f2 0x1eba002c00b0002) (w 0x20ec25c8045008e 0x208c43a8001000a 0x4c45d40078002 0x12ac002883b003e)) (q (w 0x22cc1f387af0002 0x208c00088b910c2 0x2bc69840098002 0x144428b8c1302fe) (w 0x22ec05d8055007e 0x1ebc06d80090c7a 0x218441188b307ce 0x3600080051076)))) (q (q (q (w 0xd7c20986990051 0xa2c0cc83590006 0x2ec0068d170f1e 0xf9c3d780db1176) (w 0x20ec43088231166 0x4004863d000a 0x1441d8107000e 0xd6c08540038002)) (q (w 0x1dc04481e1012a 0x12e40258083006a 0x1e4002883b10ea 0x22ea003c0010006) (w 0x3c4428057013a 0x20ec0038003113e 0x35c0058001000a 0x400180051076))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h20 h28 h44 h58 h59 h60 h62 h64 h76 h79 h81 h92 h100 h110 h122 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4044,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1044 21),(R u37 Z1875 37),Z2790⟩,⟨⟨Z284,Z4129,Z284,Z284⟩,Z1219,(R u100 Z2049 100),(R u121 Z2941 121)⟩,⟨(R Z509 u76 76),Z1500,(R u37 Z2294 37),Z3517⟩,⟨(R u15 Z785 15),(R Z1653 u92 92),Z2551,Z3908⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4063 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),Z2814⟩,⟨⟨Z373,Z4148,Z373,Z373⟩,(R u121 Z1265 121),(R u121 Z2093 121),(R (R Z3205 u110 110) u122 122)⟩,⟨Z554,Z1537,(R Z2353 u62 62),Z3632⟩,⟨(R (R Z824 u76 76) u79 79),Z1729,Z2594,Z3951⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1131 21),Z1958,Z2869⟩,⟨(R u65 Z440 65),(R (R Z1338 u92 92) u122 122),(R (R Z2168 u110 110) u122 122),(R (R Z3311 u124 124) u127 127)⟩,⟨Z654,(R u15 Z1559 15),Z2399,Z3690⟩,⟨Z924,Z1785,Z2645,Z3999⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4101 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,Z2019,Z2909⟩,⟨(R u12 Z474 12),(R Z1391 u92 92),Z2218,Z3378⟩,⟨(R u15 Z731 15),Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z970,(R u100 Z1847 100),(R u100 Z2692 100),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4049 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1052 21),(R u37 Z1880 37),Z2794⟩,⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1224,Z2053,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u12 Z515 12),Z1511,(R u101 Z2317 101),Z3524⟩,⟨(R u12 Z789 12),(R Z1657 u92 92),(R (R Z2563 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R u37 Z1908 37),Z2826⟩,⟨⟨Z400,(R Z4153 u127 127),Z400,Z400⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u12 Z566 12),Z1541,Z2383,Z3642⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1735 u36 36),Z2607,Z3956⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4087,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z447 65),Z1352,Z2188,Z3318⟩,⟨(R Z669 u69 69),(R u15 Z1563 15),Z2409,Z3703⟩,⟨(R Z930 u81 81),(R u100 Z1796 100),(R u60 Z2649 60),Z4006⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4116,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1192,Z2027,(R u57 Z2924 57)⟩,⟨Z479,(R u21 Z1449 21),Z2222,Z3446⟩,⟨(R u15 Z743 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2483 u110 110),Z3854⟩,⟨Z981,(R u100 Z1854 100),(R u37 (R u21 Z2719 21) 37),(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u101 Z1890 101),Z2799⟩,⟨⟨Z333,(R Z4139 u62 62),Z333,Z333⟩,Z1231,Z2057,Z3105⟩,⟨(R u15 (R u12 Z519 12) 15),(R Z1524 u62 62),Z2330,Z3550⟩,⟨(R u12 Z794 12),(R u37 (R u1 Z1672 1) 37),Z2574,Z3941⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u37 Z1914 37),Z2842⟩,⟨⟨Z405,(R Z4159 u62 62),Z405,Z405⟩,Z1305,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1545,Z2388,Z3651⟩,⟨Z901,(R u100 Z1752 100),(R (R Z2616 u59 59) u179 179),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4091,(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z1154 u151 151),(R u101 Z1986 101),Z2890⟩,⟨(R u12 Z460 12),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323⟩,⟨Z687,(R u15 Z1570 15),Z2435,Z3746⟩,⟨Z954,(R u100 Z1800 100),(R u100 Z2676 100),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4120,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1202,(R Z2036 u36 36),(R u57 Z2928 57)⟩,⟨Z495,(R u21 Z1462 21),(R u100 Z2260 100),Z3491⟩,⟨(R (R u15 Z749 15) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2487 u110 110),Z3896⟩,⟨Z1016,(R u100 Z1859 100),(R u101 (R u85 Z2745 85) 101),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1895 101),Z2806⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨Z528,Z1530,Z2342,Z3598⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3946⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4077 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u101 Z1937 101),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z415 1),(R Z4164 u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2158,Z3304⟩,⟨Z618,Z1554,(R u15 Z2392 15),Z3666⟩,⟨Z920,Z1758,Z2641,Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4095,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z2903⟩,⟨(R u12 Z470 12),Z1387,Z2213,Z3351⟩,⟨(R Z720 u110 110),Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨(R Z959 u20 20),Z1811,(R u100 Z2683 100),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4125,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1215,Z2045,(R u121 Z2937 121)⟩,⟨Z505,(R u85 Z1482 85),(R u37 Z2281 37),Z3500⟩,⟨(R u15 Z781 15),Z1641,(R u121 Z2516 121),Z3902⟩,⟨Z1038,(R u100 Z1868 100),Z2766,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4045,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1045 21),(R u37 Z1876 37),Z2791⟩,⟨⟨Z287,(R Z4131 u62 62),Z287,Z287⟩,Z1221,(R u100 Z2050 100),(R u121 Z2942 121)⟩,⟨(R Z511 u76 76),Z1501,(R Z2299 u173 173),Z3519⟩,⟨(R u15 Z786 15),(R Z1654 u92 92),Z2557,Z3909⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4064 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),Z1905,Z2815⟩,⟨⟨(R Z374 u136 136),Z4149,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R Z3206 u122 122)⟩,⟨Z558,Z1538,(R Z2354 u62 62),Z3635⟩,⟨(R (R Z825 u76 76) u79 79),Z1730,Z2600,Z3952⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u65 Z441 65),(R Z1339 u122 122),(R (R Z2169 u110 110) u122 122),(R (R Z3312 u124 124) u127 127)⟩,⟨(R (R Z665 u69 69) u79 79),Z1560,(R u15 Z2400 15),Z3691⟩,⟨Z925,(R Z1786 u36 36),Z2646,Z4001⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4102 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2020,Z2910⟩,⟨(R u12 Z475 12),(R Z1392 u92 92),Z2219,Z3384⟩,⟨(R u15 Z732 15),Z1608,Z2468,Z3821⟩,⟨Z971,(R u100 Z1848 100),Z2700,(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4050,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1053 21),(R u37 Z1882 37),Z2795⟩,⟨⟨(R Z298 u69 69),Z4135,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1225,(R u100 Z2054 100),(R u121 Z3039 121)⟩,⟨(R u12 Z516 12),Z1512,(R u101 Z2320 101),Z3525⟩,⟨(R u12 Z790 12),(R Z1658 u92 92),(R (R Z2565 u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u37 Z1910 37),Z2829⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,(R u121 Z1280 121),Z2117,Z3226⟩,⟨(R u12 Z567 12),Z1542,Z2385,Z3644⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1749 100),Z2610,Z3957⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R u37 Z1970 37),Z2886⟩,⟨(R u65 Z449 65),Z1358,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1565 15),Z2413,Z3706⟩,⟨(R Z932 u81 81),(R u100 Z1797 100),(R u60 Z2652 60),Z4009⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4117,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1196,Z2031,(R u57 Z2925 57)⟩,⟨Z484,(R u21 Z1452 21),Z2250,Z3447⟩,⟨(R (R u15 Z745 15) u143 143),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2484 u110 110),Z3866⟩,⟨Z982,(R u100 Z1855 100),(R u37 (R u21 Z2720 21) 37),(R (R Z4032 u20 20) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u101 Z1891 101),Z2802⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z4140 u127 127),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1235,Z2064,(R u57 Z3117 57)⟩,⟨(R u12 Z520 12),(R Z1525 u62 62),Z2333,Z3551⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1677 1) 37),Z2580,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4073,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R Z1931 u166 166),Z2851⟩,⟨⟨Z406,(R Z4160 u127 127),Z406,Z406⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1546,(R u15 Z2389 15),Z3661⟩,⟨Z903,(R u100 Z1753 100),(R (R Z2618 u59 59) u179 179),Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1156 85),(R u101 Z1987 101),Z2894⟩,⟨(R u12 Z462 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2200,Z3325⟩,⟨Z698,Z1571,Z2437,Z3747⟩,⟨Z956,(R u100 Z1801 100),Z2677,(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4122 u62 62),(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1203 u20 20),(R u100 Z2042 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z502,(R u85 Z1475 85),(R (R Z2272 u76 76) u124 124),Z3495⟩,⟨Z777,Z1634,Z2488,Z3898⟩,⟨Z1019,(R u100 Z1865 100),(R u101 (R u85 Z2746 85) 101),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4059,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1076,(R u101 Z1896 101),Z2811⟩,⟨⟨Z359,Z4144,Z359,Z359⟩,(R u57 Z1248 57),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨(R u15 Z530 15),Z1532,Z2344,Z3602⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4078 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u101 Z1938 101),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z4167 u62 62) u127 127),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1331,(R (R Z2164 u110 110) u122 122),Z3305⟩,⟨(R Z643 u5 5),(R u15 Z1556 15),Z2394,Z3668⟩,⟨Z921,Z1763,Z2642,Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z2906⟩,⟨(R u12 Z471 12),(R Z1388 u92 92),Z2214,Z3352⟩,⟨(R Z721 u110 110),Z1584,(R (R Z2457 u44 44) u176 176),Z3810⟩,⟨Z967,Z1817,(R u100 Z2685 100),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4126,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1216,Z2046,(R u121 Z2938 121)⟩,⟨(R Z506 u76 76),(R u85 Z1487 85),(R u37 Z2284 37),Z3501⟩,⟨(R u15 (R u12 Z782 12) 15),Z1642,(R Z2537 u81 81),Z3904⟩,⟨(R Z1039 u92 92),(R u100 Z1869 100),(R Z2775 u62 62),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4046,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1048 21),(R u37 Z1878 37),Z2792⟩,⟨⟨Z288,(R Z4132 u127 127),Z288,Z288⟩,Z1222,Z2051,(R u121 Z2943 121)⟩,⟨Z512,Z1503,(R u101 Z2313 101),Z3521⟩,⟨(R u15 Z787 15),(R Z1655 u92 92),Z2560,Z3910⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4065,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),(R u37 Z1906 37),Z2823⟩,⟨⟨(R Z375 u136 136),Z4150,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R (R Z3207 u110 110) u122 122)⟩,⟨(R (R Z559 u76 76) u79 79),Z1539,(R Z2355 u62 62),Z3639⟩,⟨(R (R Z828 u76 76) u79 79),Z1732,Z2604,Z3953⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u65 Z443 65),(R (R Z1340 u92 92) u122 122),Z2170,(R (R Z3315 u124 124) u127 127)⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1561 15),(R u15 Z2401 15),Z3694⟩,⟨Z927,(R Z1787 u36 36),Z2647,Z4003⟩⟩,⟨⟨⟨Z139,Z4114,Z139,Z139⟩,Z1190,Z2025,Z2911⟩,⟨Z477,Z1393,Z2220,Z3390⟩,⟨(R u15 Z733 15),Z1609,Z2471,Z3823⟩,⟨Z972,(R u100 Z1850 100),(R u37 (R u21 Z2710 21) 37),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨(R u15 Z305 15),Z4136,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1226,(R u100 Z2055 100),(R u121 Z3040 121)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1514,(R u101 Z2322 101),Z3545⟩,⟨Z791,Z1659,(R (R Z2566 u58 58) u178 178),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u37 Z1911 37),Z2838⟩,⟨⟨Z403,Z4155,Z403,Z403⟩,Z1288,Z2135,Z3227⟩,⟨(R u12 Z576 12),Z1543,(R u15 Z2386 15),Z3645⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1750 100),Z2613,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4089,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u37 Z1972 37),Z2887⟩,⟨Z455,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321⟩,⟨Z671,Z1566,(R (R Z2432 u79 79) u127 127),Z3742⟩,⟨(R Z934 u81 81),(R u100 Z1798 100),(R u60 Z2658 60),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4118,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1197,(R Z2033 u36 36),(R u57 Z2926 57)⟩,⟨Z491,(R u21 Z1456 21),(R u100 Z2251 100),Z3449⟩,⟨(R (R u15 Z746 15) u143 143),(R (R Z1630 u64 64) u160 160),(R Z2485 u110 110),Z3868⟩,⟨(R Z983 u81 81),(R u100 Z1857 100),(R u101 (R u85 Z2736 85) 101),(R (R Z4033 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u101 Z1892 101),Z2803⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4141,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u57 Z1239 57),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨(R u12 Z521 12),Z1527,Z2336,Z3555⟩,⟨(R u12 Z796 12),(R u37 (R u1 Z1678 1) 37),Z2586,Z3944⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R u101 Z1932 101),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z408 1),(R Z4161 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1551,Z2390,Z3663⟩,⟨(R Z904 u20 20),(R u100 Z1754 100),(R (R Z2619 u59 59) u179 179),Z3985⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2896⟩,⟨(R u12 Z463 12),Z1379,Z2201,Z3327⟩,⟨Z700,(R u15 Z1572 15),Z2439,Z3749⟩,⟨(R Z957 u20 20),Z1808,(R u100 Z2679 100),(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4123 u127 127),Z179,Z179⟩,(R Z1205 u20 20),(R u100 Z2043 100),(R u121 Z2935 121)⟩,⟨Z503,(R u85 Z1478 85),Z2276,Z3496⟩,⟨(R u15 (R u12 Z778 12) 15),Z1635,(R u57 Z2490 57),(R Z3900 u20 20)⟩,⟨(R Z1036 u92 92),(R u100 Z1866 100),Z2753,Z4037⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u21 Z1077 21),(R u101 Z1898 101),Z2812⟩,⟨⟨Z370,(R Z4146 u62 62),Z370,Z370⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R Z3155 u127 127)⟩,⟨(R u15 Z531 15),Z1533,Z2347,Z3603⟩,⟨Z819,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3948⟩⟩,⟨⟨⟨Z87,Z4081,Z87,Z87⟩,Z1129,(R u101 Z1941 101),Z2859⟩,⟨(R u65 Z434 65),(R (R Z1336 u92 92) u122 122),(R (R Z2166 u110 110) u122 122),Z3306⟩,⟨Z650,Z1557,(R u15 Z2395 15),Z3670⟩,⟨Z922,Z1765,Z2643,Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4099 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),Z2009,Z2907⟩,⟨(R u12 Z472 12),(R Z1389 u92 92),Z2215,Z3357⟩,⟨(R Z723 u110 110),(R (R Z1603 u79 79) u127 127),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3816⟩,⟨Z968,(R u100 Z1845 100),Z2686,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4127,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1217,Z2047,(R u121 Z2939 121)⟩,⟨(R Z507 u76 76),(R u85 Z1488 85),(R u37 Z2285 37),Z3505⟩,⟨(R u15 (R u12 Z783 12) 15),Z1646,Z2541,Z3905⟩,⟨(R Z1040 u92 92),(R u100 Z1870 100),(R Z2777 u62 62),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4048 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),(R u37 Z1879 37),Z2793⟩,⟨⟨Z290,Z4133,Z290,Z290⟩,Z1223,Z2052,(R u121 Z2944 121)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1506,(R u101 Z2316 101),Z3522⟩,⟨(R u12 Z788 12),Z1656,(R (R Z2562 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u37 Z1907 37),Z2824⟩,⟨⟨(R Z378 u136 136),(R Z4152 u62 62),(R Z378 u136 136),(R Z378 u136 136)⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R (R Z3209 u110 110) u122 122)⟩,⟨(R (R Z560 u76 76) u79 79),Z1540,Z2382,Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1734 u36 36),Z2606,Z3954⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z446 65),Z1341,Z2181,Z3317⟩,⟨(R (R Z668 u69 69) u79 79),Z1562,(R u15 Z2402 15),Z3696⟩,⟨Z929,(R Z1788 u36 36),Z2648,Z4005⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,Z1191,Z2026,(R u57 Z2923 57)⟩,⟨Z478,Z1447,Z2221,Z3417⟩,⟨(R u15 Z734 15),Z1620,(R Z2482 u110 110),Z3824⟩,⟨Z980,(R u100 Z1853 100),(R u37 (R u21 Z2716 21) 37),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2797⟩,⟨⟨(R Z323 u5 5),Z4137,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1227,(R u100 Z2056 100),(R u121 Z3041 121)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1517,(R Z2325 u110 110),Z3546⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u37 Z1913 37),Z2839⟩,⟨⟨Z404,(R Z4158 u62 62),Z404,Z404⟩,Z1296,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1544,Z2387,Z3649⟩,⟨Z883,(R u100 Z1751 100),(R (R Z2615 u59 59) u179 179),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1145 21),(R u101 Z1985 101),Z2889⟩,⟨Z459,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322⟩,⟨Z684,(R u15 Z1569 15),(R (R Z2434 u79 79) u127 127),Z3745⟩,⟨Z936,(R u100 Z1799 100),Z2674,(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z173,Z4119,Z173,Z173⟩,Z1198,(R Z2034 u36 36),(R u57 Z2927 57)⟩,⟨Z492,(R u21 Z1458 21),(R u100 Z2254 100),Z3488⟩,⟨(R (R u15 Z747 15) u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3870⟩,⟨(R Z985 u81 81),(R u100 Z1858 100),(R u101 (R u85 Z2742 85) 101),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4057,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u101 Z1894 101),Z2804⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4142,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u57 Z1242 57),(R u57 Z2070 57),(R Z3129 u62 62)⟩,⟨(R u12 Z522 12),Z1529,Z2340,Z3557⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3945⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4075,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u101 Z1934 101),(R Z2854 u127 127)⟩,⟨⟨(R u1 Z414 1),(R Z4163 u62 62),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2152,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1553,(R u15 Z2391 15),Z3665⟩,⟨(R Z906 u20 20),Z1755,Z2632,Z3987⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z2900⟩,⟨Z469,Z1384,Z2203,Z3328⟩,⟨(R Z719 u110 110),(R u15 Z1573 15),Z2444,Z3756⟩,⟨(R Z958 u20 20),Z1810,Z2680,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4124,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1213,(R u100 Z2044 100),(R u121 Z2936 121)⟩,⟨Z504,(R u85 Z1481 85),(R u37 Z2278 37),Z3498⟩,⟨(R u15 Z780 15),Z1640,Z2511,Z3901⟩,⟨(R Z1037 u92 92),(R u100 Z1867 100),Z2765,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4061,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1078 21),(R u101 Z1901 101),Z2813⟩,⟨⟨Z372,(R Z4147 u127 127),Z372,Z372⟩,Z1256,Z2086,Z3199⟩,⟨Z532,Z1536,(R Z2352 u62 62),Z3613⟩,⟨Z823,Z1712,(R Z2593 u122 122),Z3950⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u21 Z1130 21),(R Z1957 u110 110),Z2862⟩,⟨(R u65 Z437 65),(R (R Z1337 u92 92) u122 122),(R Z2167 u122 122),Z3310⟩,⟨Z651,Z1558,(R u15 Z2398 15),Z3689⟩,⟨Z923,Z1782,Z2644,Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2011,Z2908⟩,⟨(R u12 Z473 12),(R Z1390 u92 92),Z2217,Z3359⟩,⟨(R u15 Z727 15),(R (R Z1605 u79 79) u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3817⟩,⟨Z969,(R u100 Z1846 100),(R u100 Z2689 100),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4128,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1218,(R u100 Z2048 100),(R u121 Z2940 121)⟩,⟨(R Z508 u76 76),Z1496,(R u37 Z2287 37),Z3506⟩,⟨(R u15 (R u12 Z784 12) 15),Z1648,Z2548,Z3907⟩,⟨(R Z1041 u92 92),(R u37 Z1873 37),(R Z2778 u62 62),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
