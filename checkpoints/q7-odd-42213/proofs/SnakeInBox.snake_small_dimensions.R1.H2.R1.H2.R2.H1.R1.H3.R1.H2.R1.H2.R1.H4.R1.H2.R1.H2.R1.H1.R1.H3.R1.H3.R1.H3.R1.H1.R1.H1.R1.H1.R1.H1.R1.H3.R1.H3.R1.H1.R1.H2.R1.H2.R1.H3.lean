import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2695955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469859356) (lf 57349) (lf 57349)) (lf 12953329821) (lf 5704818693) (lf 679987)) (node (node (lf 756683911430455428) (lf 117660629778496) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053944579064430754) (lf 6375989319) (lf 3326211)) (node (lf 117108525670547) (lf 29140480991253) (lf 14564384921) (lf 3375425)) (node (lf 14698127515) (lf 139100906021021) (lf 1153043565163249824) (lf 3359091))) (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (lf 10773132750418740527108) (lf 5839118407) (lf 141303956299993)) (node (node (lf 13892722831) (lf 2031811) (lf 13892722831) (lf 13892722831)) (lf 15906349229) (lf 14027432081) (lf 3211543)) (node (lf 1237015) (lf 1396149973036711974) (lf 68725718605853) (lf 3260747)) (node (lf 103914654638229) (lf 4362592315) (lf 128108474179749) (lf 3383707))) (node (node (node (lf 1105927) (lf 1597608) (lf 1105927) (lf 1105927)) (lf 10846928735012479320070) (lf 745549) (lf 1135045110511911098)) (node (node (lf 1543675923) (lf 16644866148) (lf 1543675923) (lf 1543675923)) (lf 12819226767) (lf 1531274456545771588) (lf 3227941)) (node (lf 118207768879239) (lf 4228358203) (lf 16980353237) (lf 3539287)) (node (lf 12819030159) (lf 35738356260913) (lf 893035) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 15772057652) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 6241755205) (lf 25636585566)) (node (lf 15944596496389) (lf 864788446912544936) (lf 1540282755446358086) (lf 3391797)) (node (lf 1261025489527668744) (lf 35738221977645) (lf 14967070935) (lf 3359079)) (node (lf 1297071879269613584) (lf 9445602264933595480224) (lf 139104127590605) (lf 125354526933016)))) (node (node (node (node (lf 1204357) (lf 1376291) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 97926681115943859833552900) (lf 2023635)) (node (node (lf 9887797121271134814221) (lf 16644571200) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7315267629) (lf 14966989007) (lf 3449251)) (node (lf 117108525703317) (lf 1387137825643986964) (lf 136903762026649) (lf 3506497)) (node (lf 981886983818403986) (lf 106115557073053) (lf 1859683) (lf 3252619))) (node (node (node (lf 78582687194285503361908741) (lf 15302156388) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692598437) (lf 117661570228418) (lf 140754200477912)) (node (node (lf 26939175854089) (lf 125358553464916) (lf 26939175854089) (lf 26939175854089)) (lf 3288719399) (lf 6107603027) (lf 3473689)) (node (lf 47830433718279) (lf 11437260579116744491030) (lf 68725718491165) (lf 3457359)) (node (lf 121508719730837) (lf 4228341815) (lf 1044961022799544484) (lf 3506559))) (node (node (node (lf 1543626759) (lf 1376363) (lf 1543626759) (lf 1543626759)) (lf 783718705347707014) (lf 1794253) (lf 1711436586065690716)) (node (node (lf 10403094675) (lf 16912449643) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 1531274456545656852) (lf 3227943)) (node (lf 118209782145171) (lf 12685107379) (lf 16980353181) (lf 3342685)) (node (lf 855771900466610318) (lf 1441187619047702576) (lf 1958123) (lf 138548129792016))) (node (node (node (lf 1677795335) (lf 12214362166) (lf 1677795335) (lf 1677795335)) (lf 385069) (lf 14832771277) (lf 210014908956734)) (node (lf 46730922074117) (lf 3557187603) (lf 12617996332616565440534) (lf 3522869)) (node (lf 119307280490633) (lf 68723839311917) (lf 14967054545) (lf 3506535)) (node (lf 1319069) (lf 565315) (lf 1135037413930401964) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 811043) (lf 1026932878448541828) (lf 2056371)) (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 13893165199) (lf 3547567)) (node (lf 99516339626117) (lf 103366241173668) (lf 6376104027) (lf 3375433)) (node (lf 51131384569877) (lf 139100905971885) (lf 59930162520101) (lf 3375485))) (node (node (node (lf 13221568645) (lf 2031651) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 5436399625) (lf 1024123)) (node (node (lf 114908697043081) (lf 138552693194836) (lf 114908697043081) (lf 114908697043081)) (lf 4228243471) (lf 14698586323) (lf 3326235)) (node (lf 10256632912558071889926) (lf 135802505322663) (lf 12839492372788972978204) (lf 3473749)) (node (lf 8117414157133615939732) (lf 12953575611) (lf 24025776166) (lf 10939924496))) (node (node (node (lf 9597689991) (lf 100067638165556) (lf 9597689991) (lf 9597689991)) (lf 128104984289447) (lf 1925327) (lf 1711436585126035516)) (node (lf 14161207443) (lf 11215908654132681342992) (lf 990910679573217428) (lf 3244331)) (node (lf 118209782145159) (lf 16845889723) (lf 6376087639) (lf 3342687)) (node (lf 999903581619536014) (lf 1441187618913386528) (lf 8389501029) (lf 11275534360))) (node (node (node (lf 9739988966106397196292) (lf 125356540198966) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417379) (lf 13758931085) (lf 17249018049)) (node (lf 46732801122309) (lf 12550840499) (lf 9076798002144061571222) (lf 3473719)) (node (lf 972861642219094152) (lf 68723570745373) (lf 17248788697) (lf 3285391)) (node (lf 12953329809) (lf 1614019) (lf 24696946736) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 1597475) (lf 873787397950718084) (lf 873787397950718084)) (lf 1859747) (lf 647239) (lf 1126035161941164210)) (node (node (lf 918828892453707908) (lf 1925187) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 663629) (lf 3358995)) (node (lf 6641530511650192507012) (lf 103366241058964) (lf 9224371956933029675162) (lf 3490121)) (node (lf 86322065875085) (lf 9298023808194401632412) (lf 1603336999258325028) (lf 3473789))) (node (node (node (lf 11074183301) (lf 12080971828) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 180324605132808) (lf 1007675)) (node (node (lf 7674638247921714299016) (lf 16644751446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 14698569875) (lf 3244321)) (node (lf 10268893319) (lf 1107986125593821334) (lf 14832853149) (lf 3408215)) (node (lf 10403111055) (lf 12819325111) (lf 136904835899561) (lf 105562780467216))) (node (node (node (lf 10134610055) (lf 116560312827956) (lf 10134610055) (lf 10134610055)) (lf 128104447385737) (lf 1679437) (lf 1153060609606910140)) (node (lf 29138736029715) (lf 106114751766697) (lf 1761367) (lf 3457327)) (node (lf 13745439023113) (lf 35738222026781) (lf 1827035) (lf 3424613)) (node (lf 35736342732825) (lf 141300197728433) (lf 8389500973) (lf 10201096216))) (node (node (node (lf 84122371432581) (lf 138550679928886) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 8707854109071898083468) (lf 3195139)) (node (lf 86321931657363) (lf 12550824083) (lf 14564384981) (lf 3178813)) (node (lf 1270064574820999186) (lf 106115557187741) (lf 17248755921) (lf 3457393)) (node (lf 106113677893785) (lf 1613893) (lf 1007699) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 15771861020) (lf 155655) (lf 155655)) (lf 10805780625) (lf 6778560517) (lf 1666398938913718322)) (node (node (lf 756688309476966532) (lf 125357211287616) (lf 756688309476966532) (lf 756688309476966532)) (lf 1417261) (lf 5302181903) (lf 3350935)) (node (lf 117110136283283) (lf 33538661720085) (lf 136903762043033) (lf 3408193)) (node (lf 120407060603027) (lf 106115557138605) (lf 1153043565163184288) (lf 3391859))) (node (node (node (lf 2483134469) (lf 14362001443) (lf 2483134469) (lf 2483134469)) (lf 10773348923200854310916) (lf 47834057990151) (lf 141303956185305)) (node (node (lf 11745222791) (lf 16912449603) (lf 11745222791) (lf 11745222791)) (lf 15906218125) (lf 114912791199888) (lf 3375385)) (node (lf 30238247673875) (lf 1396149973036711958) (lf 68725718556749) (lf 3293515)) (node (lf 121508719763613) (lf 35738356211759) (lf 130307497435301) (lf 3408255))) (node (node (node (lf 1543577607) (lf 14228455508) (lf 1543577607) (lf 1543577607)) (lf 100617059377319) (lf 12175328519692063703106) (lf 2072701)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 1531274456545771540) (lf 3309861)) (node (lf 118209782161559) (lf 4228341787) (lf 14832803997) (lf 3178845)) (node (lf 14966513807) (lf 35738356260897) (lf 876643) (lf 125353990062096))) (node (node (node (lf 13356032135) (lf 16644472884) (lf 13356032135) (lf 13356032135)) (lf 1044928033423917192) (lf 7315497029) (lf 25636585534)) (node (lf 29139004497941) (lf 1466419) (lf 1540282755446358038) (lf 3424565)) (node (lf 119307280507029) (lf 35738221977629) (lf 14967038159) (lf 3408231)) (node (lf 10805813401) (lf 1153027620231053472) (lf 139104127590573) (lf 10201423896)))) (node (node (node (node (lf 1335429) (lf 1376419) (lf 1335429) (lf 1335429)) (lf 303139) (lf 125908377247941) (lf 2023603)) (node (node (lf 86321394720901) (lf 138551351017536) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 16040730831) (lf 3482023)) (node (lf 99516071190661) (lf 11363464594523139899412) (lf 16711884953) (lf 3522881)) (node (lf 1286173) (lf 139101174472877) (lf 827491) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1925155) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 113263053914246) (lf 136905708339416)) (node (node (lf 26940249612297) (lf 14227955796) (lf 26940249612297) (lf 26940249612297)) (lf 4228259887) (lf 5704933395) (lf 3490073)) (node (lf 47832447000599) (lf 105015642841239) (lf 12839492372788973043788) (lf 3375445)) (node (lf 121508719730829) (lf 4228309039) (lf 1062975421309026468) (lf 3539327))) (node (node (node (lf 2617434119) (lf 1925288) (lf 2617434119) (lf 2617434119)) (lf 819750800901554310) (lf 1925325) (lf 1711436586065690684)) (node (node (lf 12013707411) (lf 16913358972) (lf 12013707411) (lf 12013707411)) (lf 4362477615) (lf 119311307530389) (lf 3309863)) (node (lf 12282159239) (lf 16845873339) (lf 139103053717661) (lf 3211615)) (node (lf 999887088542466190) (lf 1441187619047702560) (lf 1925347) (lf 85772107743256))) (node (node (node (lf 13745036271621) (lf 13087719478) (lf 13745036271621) (lf 13745036271621)) (lf 483373) (lf 15906513101) (lf 17249050873)) (node (lf 46732801155093) (lf 3959873587) (lf 118211661586583) (lf 3359031)) (node (lf 720660063086346376) (lf 68723839311901) (lf 17248805081) (lf 3539303)) (node (lf 10805780625) (lf 581699) (lf 16040935598) (lf 10469269532)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 1351843) (lf 1026937276495052932) (lf 1859795)) (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 8781650092566125265038) (lf 3383707)) (node (lf 117108525670533) (lf 103366241173652) (lf 6376087635) (lf 3408201)) (node (lf 85837127663781805736280084) (lf 139100905971869) (lf 59930162274341) (lf 3391869))) (node (node (node (lf 10000375941) (lf 2031779) (lf 10000375941) (lf 10000375941)) (lf 125906229502117) (lf 5436383241) (lf 8389615707)) (node (node (lf 114910844559501) (lf 125358687682646) (lf 114910844559501) (lf 114910844559501)) (lf 11142112670088899641358) (lf 14295916691) (lf 3440925)) (node (lf 10268893331) (lf 855784546461073558) (lf 12839492372788570325020) (lf 3490133)) (node (lf 8117414157133615939724) (lf 106115691372719) (lf 196819158614054) (lf 11275468816))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 128104447402121) (lf 1794243) (lf 139105067180253)) (node (lf 7748434236364146507923) (lf 106114751783081) (lf 972894631594852500) (lf 3260715)) (node (lf 7896026202252887867526) (lf 9224227824150620029082) (lf 6376054863) (lf 3514795)) (node (lf 999903581216882830) (lf 141300197744829) (lf 7315693645) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 12214689846) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 15906611405) (lf 141304157634752)) (node (lf 83417800140907063963435012) (lf 12148170899) (lf 9076770979996205891734) (lf 3506487)) (node (lf 972865490711134344) (lf 95507501207548606221221916) (lf 14832836769) (lf 3375473)) (node (lf 1319057) (lf 1630403) (lf 24696717360) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 712775) (lf 16712130775)) (node (node (lf 9731956871) (lf 1597547) (lf 9731956871) (lf 9731956871)) (lf 11611185293) (lf 5436448785) (lf 3522835)) (node (lf 7822122132367603810436) (lf 1499191) (lf 1810525) (lf 3162443)) (node (lf 103914386186389) (lf 9298010295745849426076) (lf 1603340847750348836) (lf 3506557))) (node (node (node (lf 13221666949) (lf 12215189558) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 180325276237832) (lf 16980599003)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 8043744303020015894674) (lf 3293473)) (node (lf 12282175639) (lf 1107989974220062870) (lf 121510733455517) (lf 3424599)) (node (lf 12819062935) (lf 12819292335) (lf 16644907236) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 128104984289417) (lf 5436448837) (lf 1153060609606779068)) (node (lf 46730922074131) (lf 97318390276241) (lf 52232641470535) (lf 3178801)) (node (lf 1261025489527685140) (lf 68723839311931) (lf 14967038159) (lf 3457381)) (node (lf 35736342732817) (lf 869299194305052832) (lf 68726792429645) (lf 13087473688))) (node (node (node (lf 92918464454789) (lf 12885450816) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 1695823) (lf 3227907)) (node (lf 99516071190675) (lf 6863008549520194945170) (lf 136903762043093) (lf 3277117)) (node (lf 1270064576834273307) (lf 139101174472891) (lf 17248755873) (lf 3482023)) (node (lf 10805813401) (lf 5704884293) (lf 1007667) (lf 116558702215196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644276252) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953329817) (lf 55531042086981) (lf 2056439)) (node (node (lf 1155085) (lf 12885778496) (lf 1155085) (lf 1155085)) (lf 3288703013) (lf 12322848423588720590862) (lf 3375365)) (node (lf 86321931657349) (lf 1387141674136125476) (lf 16711885013) (lf 3440961)) (node (lf 12550627475) (lf 106115557138589) (lf 1153043564894748832) (lf 3424627))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (lf 88255274414894044026257412) (lf 5839052807) (lf 1153058410315186392)) (node (node (lf 13892706439) (lf 16913031292) (lf 13892706439) (lf 13892706439)) (lf 8707709976289488437388) (lf 1728595) (lf 3408153)) (node (lf 47830433718291) (lf 1396146124410372118) (lf 51132995575837) (lf 3342667)) (node (lf 103914386137229) (lf 4362592311) (lf 1062977070778040516) (lf 3441023))) (node (node (node (lf 2617319431) (lf 14362673238) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 1695949) (lf 68727732019293)) (node (node (lf 82814444134824463330082835) (lf 2031723) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715618958) (lf 1531270608053633044) (lf 3326245)) (node (lf 12282159251) (lf 94905178124558541550665754) (lf 16980353229) (lf 3277149)) (node (lf 14966841495) (lf 35738356162593) (lf 1007723) (lf 15771762704))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915957384) (lf 7315628109) (lf 210014908956734)) (node (lf 46731190542357) (lf 3691421747) (lf 1540278906820018198) (lf 3473717)) (node (lf 119307280507017) (lf 68723839311925) (lf 14967087321) (lf 3424615)) (node (lf 10805813393) (lf 1153027620096835744) (lf 139104127393965) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 319523) (lf 125908377182341) (lf 2056419)) (node (node (lf 95117487743109) (lf 14227767363) (lf 95117487743109) (lf 95117487743109)) (lf 3020201997) (lf 14027448463) (lf 3514795)) (node (lf 117108257235077) (lf 1387141674136010772) (lf 1117012018962530456) (lf 3547567)) (node (lf 51129505521685) (lf 139101174472861) (lf 1053967672365564066) (lf 3187075))) (node (node (node (lf 10000343173) (lf 1335403) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 5436399685) (lf 140754200363224)) (node (node (lf 114908697059469) (lf 15772319828) (lf 114908697059469) (lf 114908697059469)) (lf 4228243495) (lf 5839151123) (lf 3522841)) (node (lf 47832446984211) (lf 100617327796375) (lf 12839352759550854397980) (lf 3391829)) (node (lf 6936696433977169445004) (lf 11732417495893935570990) (lf 1062977070777794724) (lf 83572547584016))) (node (node (node (lf 4764917767) (lf 2031784) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 1695939) (lf 1711436586065559612)) (node (node (lf 14161191059) (lf 16913465468) (lf 14161191059) (lf 14161191059)) (lf 4362477613) (lf 121510330671253) (lf 3162411)) (node (lf 14429642887) (lf 12819325107) (lf 139103053652125) (lf 3277151)) (node (lf 999903581619568790) (lf 11806208975238779502624) (lf 2056427) (lf 10200834072))) (node (node (node (lf 1677795333) (lf 116560447045686) (lf 1677795333) (lf 1677795333)) (lf 10994736881380318609442) (lf 14832738501) (lf 141304224751809)) (node (lf 46731190509573) (lf 3691405331) (lf 9076798002144061571270) (lf 3408183)) (node (lf 7969714099905612644488) (lf 68723570810925) (lf 17248805025) (lf 3309933)) (node (lf 12953329817) (lf 680003) (lf 7315529777) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 1630279) (lf 1859763)) (node (node (lf 112710479093893) (lf 15301640259) (lf 112710479093893) (lf 112710479093893)) (lf 12685025453) (lf 1712209) (lf 3178761)) (node (lf 117110136348821) (lf 99517749035156) (lf 8255168603) (lf 3424585)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 1603340847750594628) (lf 3416479))) (node (node (node (lf 11074117765) (lf 16912449571) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 180325276237892) (lf 8389615675)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 14698602707) (lf 3490077)) (node (lf 100615582834835) (lf 1107989974220161190) (lf 14832853205) (lf 3539285)) (node (lf 8117414157133615890572) (lf 12953575607) (lf 24025546790) (lf 98965710602256))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 97318121808009) (lf 1925339) (lf 141304224522429)) (node (lf 1220629) (lf 97318524493969) (lf 990909030104334484) (lf 3309867)) (node (lf 1253401) (lf 1548349) (lf 1576312102422495310) (lf 3375461)) (node (lf 1318945) (lf 141300197744817) (lf 7315693613) (lf 100065759117336))) (node (node (node (lf 92918464454791) (lf 15772074038) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 14832738445) (lf 3162371)) (node (lf 83418980732527781374738436) (lf 12550856883) (lf 9076798002144061472918) (lf 3522871)) (node (lf 972865490711117960) (lf 95509714830349899919622172) (lf 17248788689) (lf 3408241)) (node (lf 1581217) (lf 1728707) (lf 202317387923504) (lf 105563585773596)))) (node (node (node (node (lf 1409359877) (lf 1597603) (lf 1409359877) (lf 1409359877)) (lf 55528894341157) (lf 5839052807) (lf 16712130743)) (node (node (lf 113809185431687) (lf 1925315) (lf 113809185431687) (lf 113809185431687)) (lf 15906218149) (lf 663569) (lf 3178773)) (node (lf 7822230218758660702340) (lf 34638307680295) (lf 68725718605909) (lf 3195211)) (node (lf 103914386186381) (lf 1564735) (lf 130307766132933) (lf 3539325))) (node (node (node (lf 13221798021) (lf 12886278208) (lf 13221798021) (lf 13221798021)) (lf 3691372583) (lf 180325276221448) (lf 16980598971)) (node (node (lf 7674638256168252850312) (lf 15301697636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 1744981) (lf 3326241)) (node (lf 14429659287) (lf 9076653868811560468630) (lf 139103053766813) (lf 3473751)) (node (lf 12819062927) (lf 864796144299327662) (lf 15638233256) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 792726454291169416) (lf 6241787981) (lf 1139548160517701820)) (node (lf 46731190509587) (lf 106114751766673) (lf 52232641470487) (lf 3211569)) (node (lf 1261021641035644936) (lf 68723570860085) (lf 1827031) (lf 3506533)) (node (lf 35736342700049) (lf 1153027620231151792) (lf 68726792429613) (lf 116558433779736))) (node (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 1532067) (lf 5436465223) (lf 3252619)) (node (lf 117108257235091) (lf 1482805) (lf 119311441764505) (lf 3211583)) (node (lf 10537361555) (lf 103916399665309) (lf 1153043565163249872) (lf 3506545)) (node (lf 106113677893777) (lf 6778626117) (lf 811091) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (lf 12953329809) (lf 55531042021381) (lf 2023651)) (node (node (lf 42333143965709) (lf 15772155968) (lf 42333143965709) (lf 42333143965709)) (lf 4094042157) (lf 14027448519) (lf 3416479)) (node (lf 99516339658901) (lf 1387141674136125460) (lf 14564368537) (lf 3473729)) (node (lf 14698373275) (lf 139101174472885) (lf 1153042465383121056) (lf 3539315))) (node (node (node (lf 4630814725) (lf 15301640227) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 118211393151111) (lf 140754200477928)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 5839167571) (lf 3424537)) (node (lf 30238247673863) (lf 1396149973036613654) (lf 68725718556701) (lf 3359055)) (node (lf 121506572181645) (lf 4362592303) (lf 1062977070778040484) (lf 3473791))) (node (node (node (lf 4764803079) (lf 15302197348) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 1679555) (lf 68726792364093)) (node (node (lf 10134659219) (lf 2031851) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 12544200348022960848916) (lf 3211559)) (node (lf 14429642899) (lf 12819341499) (lf 14832738461) (lf 3293533)) (node (lf 14966841487) (lf 35738221944865) (lf 1941739) (lf 16644177936))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 14027432133) (lf 25636356158)) (node (lf 29138736029701) (lf 3959857203) (lf 1540282755446259734) (lf 3506485)) (node (lf 119307817394325) (lf 35738221912093) (lf 17248805085) (lf 3457383)) (node (lf 12953329821) (lf 1597507) (lf 1067481769849749676) (lf 16644243480)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (lf 417827) (lf 954875284410613892) (lf 2056403)) (node (node (lf 95118293082253) (lf 14228676692) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 14966972615) (lf 3522821)) (node (lf 117110136316053) (lf 103915996881045) (lf 1794139) (lf 3227973)) (node (lf 51131384602653) (lf 103915996946589) (lf 1876069) (lf 3219847))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 4765294601) (lf 2056315)) (node (node (lf 114908697059465) (lf 16644735060) (lf 114908697059465) (lf 114908697059465)) (lf 3154436111) (lf 14430150867) (lf 3293467)) (node (lf 47832446984199) (lf 105015642742935) (lf 12839492372788973043740) (lf 3424597)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 24025776198) (lf 85771570872336))) (node (node (node (lf 4765048839) (lf 16912810108) (lf 4765048839) (lf 4765048839)) (lf 128104447402149) (lf 1794255) (lf 14020088513050138345532)) (node (lf 10403111059) (lf 4362477585) (lf 990910679573217476) (lf 3195179)) (node (lf 14429905047) (lf 12819325083) (lf 1826911) (lf 3318163)) (node (lf 999903581619568782) (lf 1441187619047604256) (lf 1941613) (lf 10939990040))) (node (node (node (lf 1677860873) (lf 117659958689846) (lf 1677860873) (lf 1677860873)) (lf 1433773) (lf 15906480325) (lf 17249050817)) (node (lf 46732801187861) (lf 12282405043) (lf 8191327264458147414166) (lf 3424567)) (node (lf 972865490711134356) (lf 68723570810909) (lf 14832836817) (lf 3342701)) (node (lf 1319065) (lf 811075) (lf 24696946768) (lf 11275567132)))) (node (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (lf 1466531) (lf 5839118407) (lf 1728691)) (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 663631) (lf 3293453)) (node (lf 117110136283269) (lf 846776247694688404) (lf 14967087323) (lf 3457353)) (node (lf 88521223397525) (lf 7084401006900703232156) (lf 1603340847750594596) (lf 3441021))) (node (node (node (lf 13221601413) (lf 16912769148) (lf 13221601413) (lf 13221601413)) (lf 6641602578041397330052) (lf 1477224662940811272) (lf 1007707)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 14430134419) (lf 3522845)) (node (lf 118207768879251) (lf 1107989974220161174) (lf 16980353243) (lf 3359063)) (node (lf 12819112087) (lf 12953575599) (lf 196819158614054) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 128104984289445) (lf 1053962173398220994) (lf 1153060609606910172)) (node (lf 15944596496403) (lf 106114751783057) (lf 990910679573102740) (lf 3326251)) (node (lf 18143619768341) (lf 35738222026805) (lf 14967070935) (lf 3391845)) (node (lf 18143888220177) (lf 106115557105825) (lf 8389501005) (lf 105563317338136))) (node (node (node (lf 92919001325703) (lf 16644489270) (lf 92919001325703) (lf 92919001325703)) (lf 1433763) (lf 15906480269) (lf 3187075)) (node (lf 83418980840616371454885892) (lf 12282388627) (lf 9076798001593970114710) (lf 3391803)) (node (lf 1269787) (lf 106115557187765) (lf 17248788641) (lf 3441009)) (node (lf 88521223381137) (lf 1859779) (lf 1007715) (lf 10469531676)))) (node (node (node (node (lf 2483101701) (lf 14227767331) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 581639) (lf 16577650871)) (node (node (lf 11745239183) (lf 2031683) (lf 11745239183) (lf 11745239183)) (lf 12684992653) (lf 14027448465) (lf 3277077)) (node (lf 7822230220957683957892) (lf 34638307581975) (lf 51133398294557) (lf 3244363)) (node (lf 88521223348365) (lf 35738356244535) (lf 130307766132901) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 1376323) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3691307015) (lf 647245) (lf 16846119099)) (node (node (lf 7674638256168252833928) (lf 15772450916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 51132995624981) (lf 3178789)) (node (lf 100615582834823) (lf 1531963) (lf 14832804045) (lf 3490135)) (node (lf 14966841499) (lf 1581121) (lf 1925227) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 12080472116) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957412) (lf 7315529805) (lf 1153060608667254972)) (node (lf 46732801122323) (lf 106114751733905) (lf 52232641372183) (lf 3375413)) (node (lf 1261025489527685128) (lf 68723570860061) (lf 1827023) (lf 3539301)) (node (lf 1297054836503805968) (lf 1153027620231151776) (lf 110016824868412175078228012) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 116561118134336) (lf 92919001391241) (lf 92919001391241)) (lf 1925307) (lf 6376005711) (lf 3293443)) (node (lf 99516339626131) (lf 33538661834789) (lf 16711885015) (lf 3350935)) (node (lf 12550643867) (lf 139100906021045) (lf 999920078052524192) (lf 3539313)) (node (lf 10805813393) (lf 6778691653) (lf 811059) (lf 125354795368476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2012467c41b09c1 0xd541b1865d0a96 0xccc305833a91a3 0x8c41c783188667) (w 0xbbc19b42318222 0x44411583188677 0x2356318866491a7 0x6b246bc4a709c5)) (q (w 0x130246cc2990536 0x1cc446dc6490bf2 0x1d6c344868b0f2e 0x17441ff859b0eb2) (w 0x23762fc86648d17 0x157c0e880610925 0x1d5a15dc2b70576 0x237e3ba87578f2a))) (q (q (w 0xb94470c0eb060d 0x23961c2831291c7 0x1c44473c7a10e6d 0x23ae3d086ea91d3) (w 0xb940ad83230d46 0x23be3ca879291db 0x19d433b86bf0445 0x4ac0ad48f1800a)) (q (w 0x23d647386a291e7 0x199447bc5fb0645 0x1a2434687a50de6 0x115a47cc73b0e7e) (w 0x138a47dc55f0ab2 0x183c26848fd8c02 0x129c26148ff8cae 0x240e3d0879e9203)))) (q (q (q (w 0x4e400c49058f22 0x182427a49078266 0x23bc3ba44ef89de 0x24262f7864909eb) (w 0xd8c485c0e3060d 0x19c4445490d8c02 0x181432b490f8cd6 0x244e0fa888a9223)) (q (w 0xa0248ac1ef02e5 0x5ca1d8c3b1076e 0x162c2d7491783da 0x246e08784d09233) (w 0x247639b87a10e55 0x180a48fc1f51111 0x1cac3c0c6930f02 0x248e3ca87029243))) (q (q (w 0x131238ec78f0e39 0x1e2c3714925923a 0x24a63b985f2924f 0x24ae3b3877b0e79) (w 0x1cb2496c8eb0dbd 0x16e4441492f8f2a 0x1b82498c83d1112 0x18c433049339246)) (q (w 0x24de3c5872e926b 0x1ace0ca84c70d66 0x1ccc34686e70611 0x24ee2ae84f09273) (w 0x24f627085f90cc1 0xa0249fc6310cc5 0x84c113822d117e 0x250e1d286649283))))) (q (q (q (q (w 0x1e8438049458c62 0x1a4c38083ce928f 0x1e843c849498f3e 0x4c635081309297) (w 0xf3c19088eb0e01 0x253611382808d43 0x253e3f8810f0ff5 0xa024a8c60b0625)) (q (w 0xabc190495385b2 0x78c0e542af8562 0x255623b865c8563 0x1dca4abc2e50611) (w 0x256e3b089598f42 0x2576431810f115d 0x1dd235ac68d0d69 0x1d3c391495f8f2a))) (q (q (w 0x258613684430daa 0xce24b1c61b0c51 0x18743144965848e 0x25a6179831292cf) (w 0x120c49e496b8206 0x25b611383188907 0x196a4b7c3870cb5 0x1b5a4b8c51b06aa)) (q (w 0x134236bc26d0d06 0x91c1994973895e 0x1924bbc3b512eb 0xe4c32d4979848e) (w 0x25f631e828092f7 0x253c083810910b1 0x25fe2a584d0929f 0xa024c0c2ef0625)))) (q (q (q (w 0x1e5437049838526 0x20cc4508018930b 0x1ccc3a986e69143 0xb9449c84c4930f) (w 0x1d6c3bd87309273 0x16644c5c4c51313 0x263e0be80d2931b 0xe4c189499185ee)) (q (w 0x265612183329327 0x1cca4a3c9470f3d 0xed419b49978ea6 0x266e10288529333) (w 0x22024cec20510fd 0x185c279499f840a 0x84c10a82629343 0x26962e7865e9347))) (q (q (w 0x13ba4d3c1fb02d9 0x48448a49a98aba 0x26b63d087609357 0x185c19c49af8eaa) (w 0x18ec28c49b18c12 0x26d617183389367 0x9b24dbc6010989 0x25643cf46d58daa)) (q (w 0x25ea4dcc66312b3 0x60c28c49bb8a92 0x252433141838972 0x26f6302865a9293) (w 0x241a46ec8dd09c5 0x26fe09e88251126 0x241e4478821120d 0x204c4e0c61f0671)))))) (q (q (q (q (q (w 0x264a4e1c215042e 0x1bac192499385de 0x249c3cb46eb8d26 0x27163c58796924f) (w 0xc344e3c9270c99 0x272e49983069393 0x1e4a4e6c3a50641 0x273e1e589239246)) (q (w 0x17a24e8c10502e9 0x180418349d388de 0x275e3c5873a93ab 0x276e27089d98f4a) (w 0x1bba4eec78b0e29 0x277e3d286ef8f16 0x19ea4f0c6650642 0x1436889e38f12))) (q (q (w 0x16a414e85e893cb 0xe4414049e78b4a 0x278c38f437f86fe 0x19324f1c443000a) (w 0xc524f4c6870f26 0x1e2438f494d929a 0x27b62fb859693d7 0x1c4a4f7c2ef0629)) (q (w 0x14624f8c72d0f2a 0xf3a29ec1810a7a 0x17842d349f3874a 0x27de2ff832093eb) (w 0xa024fcc2e50641 0xef21c0c381072a 0x27ee0e881cb069e 0x274a340c6830d01)))) (q (q (q (w 0x169c13385a9052e 0x17f42ca4683845a 0xee414c828093a7 0xbbc19d83150626) (w 0x44407f801893fb 0x1f4c3e582ef0626 0x27fe1aa836506d6 0x1cec34487a50cc1)) (q (w 0x28063a9873e8e77 0x3fc4b44a038de6 0x281617a828092d3 0x27e2503c1111325) (w 0x18c43264a09874a 0x28361ff88829417 0x21c2507c35507c1 0x129c2704a118ba2))) (q (q (w 0x273e4e7864c9427 0x285618389330795 0xf4450bc9230c95 0x280c1924a1986ca) (w 0x28762ec864a9437 0x1ab250fc7530e31 0xe241d846ad8d22 0x28860f383e507c6)) (q (w 0x1302511c3ff0991 0x3943f84a2587fe 0x28a649b8796944f 0x173c1fc86490992) (w 0x130a515c5a70b52 0x1e5c399864d0bf2 0x1b8c37386890d1a 0x19f433d80048d1b))))) (q (q (q (q (w 0x1a2439784c28cf7 0x193418387970c02 0x5fc0e6467d8d1a 0x1b8e1ff885c8d13) (w 0x1cbe07583650cf9 0x1922399c3ff10e1 0xbbc1884a2d88c6 0x28c61a88618945f)) (q (w 0xc8437ac6910de9 0x28d62e8885c9467 0x255a51bc17f0365 0x1a44374495781d6) (w 0x27964f2826c8d23 0x16a251cc233145d 0x1a341834a3b87f2 0x3ac51ec5fb0d1b))) (q (q (w 0x20e4397c72f06ca 0x1b441364a3f907a 0x290651484c28da3 0x17dc2ca4a438c92) (w 0x1c7e38f8442948b 0xa02523c3770501 0x1fd4524c38f06fa 0x248c3284a4b910e)) (q (w 0x18441a5894c949b 0x1dec3bc494d8b9a 0x293e1ff84348ef3 0x1a92528c1810a31) (w 0x1c4a529c6e10f2a 0xe41894a558eae 0x2966017808294af 0xc2252dc2990625)))) (q (q (q (w 0xe943504a5d81d6 0x1c5e3bd87168d43 0x3ac5134a5f8d52 0x29864f884c4944f) (w 0xd4a531c705079d 0x1bc3d94a6582fe 0x29a62f185a694cf 0x29ae2d483f90989)) (q (w 0x1a92536c5fb0cc9 0x19d40024a6f925e 0x1cb426146758cee 0x239c36f46778d0e) (w 0x23cc47a84e494e3 0x139247ac4a70256 0x29bc0ad4a1b9436 0x83c52e4a738986))) (q (q (w 0x1cdc2724a758416 0x1a4e261872b0d26 0x1c14353c78b0d4d 0x198253cc15b14ef) (w 0x1b40b04a7b8bf6 0x35428d84d094fb 0x2a06336883c94ff 0x273a541c60109c9)) (q (w 0x5824e7c631074a 0x13ec3154a8581ce 0x2a260be81b0950f 0x1932545c08f0175) (w 0x1e4c546c3070bf6 0xcda343c6870dc2 0x103426b46e185c6 0x263e080898e951f))))))) (q (q (q (q (q (q (w 0x2a363cd86e71519 0x18aa548c5090c55 0x123c0e84a938a06 0xdbc077868c952b) (w 0x2a5e03e88448d1b 0x192254cc0c90395 0x12bc2784a9b8ba2 0x17641b6864a953b)) (q (w 0x110c38e874a953f 0x2a860be81ca8e3b 0x2a8e1948a0309c9 0xe62523c383148d) (w 0x34425d4aa58532 0x19844ac85f0954f 0x2aae285862c9553 0x169a556c92d060d))) (q (q (w 0x18aa557c5a908de 0x121c2bf4ab18a16 0x2ad62e785f09567 0x2ade07281d911e9) (w 0xffc3288a290981 0x29e653c83d09573 0xf4255dc4af09a5 0x1a3255ec36b03b2)) (q (w 0x1e843aa468d8a4e 0x2b060ea83ca957f 0x19f2561c13b066d 0x165a562c36f0a4e) (w 0x1ba43ac83090bfe 0x1e743cb870d0f16 0x2404514864c8dd3 0xdbc0778527158f)))) (q (q (q (w 0x26e64dc85f09593 0x19a62d785f70cd1 0x172c44e8aa70c31 0x16ba44ec5cd08aa) (w 0x291a553c4e50bfa 0x2b2e1f183df05ae 0x2402566c0e50fe5 0x2b460728acf8a4e)) (q (w 0x15043148609099d 0x167c1884ad38a0a 0x18143058ad58cb2 0x258a56bc62d0c52) (w 0xa4c1884ad989fe 0xa4e14b86590c22 0x130a56dc49d0875 0x2afc3cf4add8a4e))) (q (q (w 0x2b7e4ac85f28f3f 0x1e2c3d24ae18cc2 0x2b96282862895c7 0xa541ef4ae78ce2) (w 0x27c421e4ae987c6 0x2bb63388ad895d7 0x192c4e2c9c50eb1 0xbbc52b8a2e95df)) (q (w 0x12d42ab84ec94af 0x52425b84f295e3 0x5244504af38c3e 0x235c48e84c295eb) (w 0xe1c4658a4695ef 0x2bee3a9876895f3 0xe261bc83890501 0x131257ec3f90b55))))) (q (q (q (q (w 0x252c3b04aff941a 0x162c2e885b10c96 0x149c520864c8ec3 0x1392520c6311297) (w 0x1c62580c5b51256 0x394520471995f6 0xbc411c831095f7 0x1e543b14b0384e6)) (q (w 0x2c1e10d8318960b 0x16ca584ca550871 0x23a421c4b0b8bfa 0x2c363c5877691d3) (w 0x922587c7650be2 0x185c4d88337057a 0x2c3e58785b09623 0x1d82589c05502e5))) (q (q (w 0x106c34947618c62 0x17445874693894e 0xbc18a4b158b16 0x17c258bc10b02ea) (w 0x1da42d94b1991be 0x1cfe39f85ff0ea6 0xf8c1f283b30711 0x2c7609086929637)) (q (w 0x2a8a58fc5f70b5d 0x62239fc4e50e7e 0x28a43274b218ab2 0x2c8e20285db098e) (w 0x17ca3acc78b0eb1 0x26242ca44318862 0x2c9e2e78658964b 0x1612571cae30ec9)))) (q (q (q (w 0x18c45704b298a9e 0x215c43088fa95c3 0x1d9e3bd876691f7 0x1cb2595c5270d25) (w 0x1b8c262472d960a 0x50c4e14b05894e 0x155c29c8580965b 0x2cc62e8864a965f)) (q (w 0x1d6a599c91d0981 0xb40b7475b8ef6 0xd1c5524b3582e6 0xc62552c3150626) (w 0x2c3438a4b37820e 0xec415a83e28e2b 0xec2586c383148e 0x2ce61ef83e505ba))) (q (q (w 0xec416b809f0589 0x2ce41c18a47161a 0xe740908336961b 0x2cf630883129677) (w 0x131428d80d50cb6 0x2c9c2cd4b3f8982 0xc64189821b0c22 0x2c2e58584e4964f)) (q (w 0x2a725a0c3af0501 0xbc18c4b4389f2 0x3545834b45805a 0x2d1e32c88ca960f) (w 0x13942cc8abf0e6d 0x1cde2c5841b07fe 0x20124c1c2b71305 0x2afe06a810715ba)))))) (q (q (q (q (q (w 0xc4c18c82f11305 0x43c269498387ca 0x192427a85f49693 0x2d3630a83109697) (w 0xc525a7c49d0879 0x11ac2c34b518c2a 0x2d5623b809896a7 0x2d2a340c6810009)) (q (w 0xe741ef4b4b8c62 0x1d8c2d84b5786aa 0x2d6e20d85b496b3 0x19325aec09f03a1) (w 0x9e41cc4b5f8a4e 0x2d8e11a831496c3 0xce25b2c4950b09 0x2d9e177833b057a))) (q (q (w 0x2da6302863d0502 0x12742f987150875 0x2db62c585b096d7 0x10e252dca5b0629) (w 0xe741994a6194c2 0x17c25b8c23b16df 0x5d23c9c79312be 0x1c3438545778aee)) (q (w 0xccc15f81d08e17 0x2dce0f7895f8776 0x17d25bac2b50665 0x162c2d94b77893a) (w 0x18bc32e4b798836 0x27f65b389fc96f7 0x259a580c41b1601 0x129c57d4b7d8ce2)))) (q (q (q (w 0x2e06066861896ff 0x2e0e0fa83b107c5 0x2e1620d84a70e7d 0x199a5c3c05f0669) (w 0x106c2da8b8995c6 0x1d963c587649717 0x13425c6c49d0f59 0xdec1404b8f8a82)) (q (w 0x3bc56e4b918716 0xecc5ba83e29727 0x2bde2538af696eb 0x5d45cac03109a5) (w 0xcca5cbc609021a 0x27ac3874b99876a 0x18342d549eb8886 0x18442e386589737))) (q (q (w 0xe1c1ef83131306 0x2e761ff88c29307 0x84c01a829b0471 0xa6e10b82fa806b) (w 0x17aa17dc5cd0c81 0xfcc21445c98b92 0x10ae1f9842a8853 0x12ea2c6c3f70b19)) (q (w 0xfc420744bb87ea 0x10461f88410881f 0x92a209c3f10825 0x854124424b842a) (w 0x179e2e385e68493 0x8e22f4c5c70bd1 0x84c11b42398426 0x17ae30e833a846f))))) (q (q (q (q (w 0x2a1a320c61d0c4d 0x41c4724a878c36 0x177e2e085de91cb 0x1022120c20d0481) (w 0x82c110440987d2 0x88e10582228443 0x25da112c20b0449 0x205c52549778296)) (q (w 0x2b0e30e8ac29497 0xa4a569c66b15a5 0x3bc56242938722 0x2c0e13e8b02958b) (w 0x2c4259cc1f11671 0x148c5914b118c12 0x120e2a984829647 0xaea586c1f11619))) (q (q (w 0x1f6c4ff42bb8572 0x23c610588f093ff 0x1233fc67f0009 0x1a1401440058cf2) (w 0xa634780288cf3 0x312342c6990189 0x1b3413640c58d36 0x1a66367826c8d1f)) (q (w 0xaca136c6d304d9 0x1bdc1a242b38db2 0x1a6e38d8442868b 0x110a366c7210885) (w 0x1c9422146cf8e46 0x1b4e39384848887 0x180a242c7290909 0x1e1430146d98f06)))) (q (q (q (w 0x180e3c386028def 0x1b4a342c7a10d09 0x1e541a246d38f42 0x1b663ca86d8868b) (w 0x1212159c77b0565 0x1e2c37b44858ef6 0x1aae3a986aa8def 0xa235bc70d0d6d)) (q (w 0x1c3406240298e1a 0x1a3e3c6868e818b 0x1234dc78d0d35 0x1e3c34c40058f1e) (w 0x1b063c486c08d33 0x1c3a364c7890d91 0x1dc4136470d8f12 0x1b363b886cc84db))) (q (q (w 0x1aba34bc74f0d2d 0x1d3c35d46af8e9e 0x1c3e3a787468d77 0x1b3a33fc74f0cfd) (w 0x1bfc36246cf8e9e 0x1ac637f86b08d8b 0x6235ec6ff0d79 0xfd400c444d889a)) (q (w 0xfc61f8801887eb 0x6237fc8190031 0xf9c00c471b9136 0xfce1f9801887cf) (w 0x621fbc3f70031 0x114c00c4447888e 0x1c86420801888a7 0x62391c8970031)))))))) (q (q (q (q (q (q (q (w 0x21f400c4725911e 0x1ca645280188e4f 0x623a3c8930031 0x1f6c00c474f90d6) (w 0x1dc642b80188ea7 0x623bdc7bd0031 0x5c22b40198ff2 0x1e0e40e8456802f)) (q (w 0x115a006c00d08ad 0x20bc3c140138026 0x163610c858c88af 0x1c6a37fc2090dfd) (w 0x206c1f3471b905a 0xfde10c83f687cf 0x1c8a390c80b0e41 0x208439247239052))) (q (q (w 0x1c9e40b87268e4b 0x1d1a394c8370e51 0x204c3a74747904a 0x1d4e3e787528e9f) (w 0x1dea3b8c80f0ee1 0x1fb400c477b8f62 0x1a0e2dc86828033 0x1c9a3c1c7cf13fd)) (q (w 0x201a3c2c13f026a 0x27923c3c36306ca 0x8e23c4c2e905ce 0x1e2e18a8a5b005e) (w 0x3400980171141 0x1bd4191478d918e 0xcd23cac7ab0f1f 0xa8432d47a1954a)))) (q (q (q (w 0x11bc30787b18bce 0x150447f84d109ae 0x1f6e17983148f7b 0x17445bb47f9845a) (w 0x8ac18a4819859e 0x1fc2417c2ef103b 0x195a420c36506d6 0x12cc1f847b18f62)) (q (w 0x21ae47c88d690af 0x21f609f81350ee1 0xf7c16b82dd1681 0xecc1f1488f87ca) (w 0x223c5c882d71127 0x225e24a80be911f 0xbc444dc0390621 0xa4c15b82811606))) (q (q (w 0x22964c183e507be 0x23bc2cb85f70c91 0x12a44f149e58eae 0x39426449ff8956) (w 0x58453784c89607 0xc6410d85989683 0x132426080d50bfa 0x2e7e14e85e696ef)) (q (w 0x2dde497875716ed 0x196c1888473173d 0x11ce302860b0cb2 0x261449789b7060d) (w 0x196c14b897c936f 0x28f433e42978cbe 0x186c27d86288cfb 0x22961c388a492fb))))) (q (q (q (q (w 0xc4c01c829d0471 0x197c32d86110622 0xb7416b8280947b 0x2e7e091867a85bb) (w 0x46a061c0c302f1 0x17042f841798076 0x158425a853c9743 0x1ab43bf453d8c76)) (q (w 0x12dc0a380d29747 0x2e9607f817d05e6 0x20cc46382dd0f8d 0x1b3c3b685de974f) (w 0xbb617683228edb 0x53c4cc4ba98246 0x2eae43b861f05de 0x13425d6c0d50989))) (q (q (w 0x1c5421e4baf822a 0x2ece08b84d09763 0x2ed62b185610f19 0x1c9a06bc0d70cfd) (w 0x2ede0068013002e 0x17ba5dcc5fb0641 0x23c05a4bbb8b9e 0x209a5dfc09b177b)) (q (w 0x2f0610582110b2e 0x1a8a5cfc127173d 0x17442ca4bc39206 0xfbc44a88a3178b) (w 0x192c4644bc787d2 0x2cc25e4c5c10b8a 0x1be41b94bcb8c62 0x11c401b841086e7)))) (q (q (q (w 0xde08a81b509aa 0x193237cc5c50c91 0x2f3e1af8bcd8c6a 0x2f460a3814d1141) (w 0x198a57ac15115e9 0xfa42604bd38556 0x2ee45e94bd587da 0x165a5dcc2ab0552)) (q (w 0xaa41934bd78b86 0x170437c4bd98556 0x2f361ad8bcc8df3 0x16ca5edca450c91) (w 0xaa45b6404d809a 0xe1c1c2880697bb 0x2f861c3898097bf 0x1652026c04b0099))) (q (q (w 0xe1c5174be38b16 0x1184232859a97cb 0xc5c308865a97cf 0x2fae25784d497d3) (w 0x2f5a5f6c5cf0cad 0x29143254bd78b82 0x5c0098722948b 0x20dc57c4bef801a)) (q (w 0xe743324af9870e 0x2fce0a7833c97e3 0x2eda5fac54f09dd 0x10545fa4bb7910e) (w 0x17042e1859497eb 0x2fe631c866297ef 0x5c00680130e8d 0xd545054bfb916e)))))) (q (q (q (q (q (w 0x187c57a84f097fb 0x300625484c097ff 0x300e35387050795 0x13ba53bca7702c1) (w 0x10e25dacbd1176a 0x27142ca44038806 0x176c22d8649180b 0x301e1d586d488b7)) (q (w 0x1042604c41509dd 0x302e26884d308da 0x8e2606c0090206 0x1daa607ca2f14ae) (w 0x304e1908c118dea 0x134250bca170795 0x199a60ac4af09f6 0x1d5c5fb4c178f56))) (q (q (w 0x2b2c1618a469833 0x2b2e0f88b39161a 0x2c3610b82130621 0x306e08a81170031) (w 0x165260ec3850631 0xe145864c1f8eae 0x2b2c3e14c218fda 0x23ac1914acb917e)) (q (w 0x40c1f94c238e02 0x176452683d0984b 0x40c60d4c2786d2 0x298e3538a629837) (w 0x2c422c6c5cb0b19 0x13ae18d84eb1386 0x198a44dc89b0625 0x18c44a44c299206)))) (q (q (q (w 0x30ae04f80ba9293 0x30b61fe85db0b29 0x1042617cbd51119 0xfa421a4c3188de) (w 0x8f41904c3387d6 0x8fc19243218746 0x1b54368867f173e 0x30de23e85ae986b)) (q (w 0x30e603a807b0e4d 0xae05e802b0175 0xcd261dc4670f19 0xa3c1104c3d8486) (w 0x31061b2864a987f 0x12ea621c35105f5 0x140c3144c4581a2 0x4841994c478c36))) (q (q (w 0x312e08383129893 0x1e8a626c6311211 0x18c45544c4f8db2 0x314633586289553) (w 0x314e3d188ef1661 0x26e62e886311371 0x1c8262ac4bb0c31 0x18746284c5780aa)) (q (w 0x135a62dc50b18b3 0x3c0404c5d8a82 0x1ea43334c5f823e 0x1d644e984c698c3) (w 0x318e3288797126e 0x2ec624e8bb11031 0x193a632c5d11489 0x265c3cc84c70bf2))))) (q (q (q (q (w 0x193e2ca875d0eb6 0x24ea633c41b16d5 0x16b2634c501027a 0x50c2784c6b8b9e) (w 0x18c44f487a298db 0x31be03c817493d3 0x235a638c66d0c51 0x26c42794c7391ce)) (q (w 0x315c0b94c758286 0x123c2154c57966a 0x12dc2798c7789e2 0x4e40b94c798c36) (w 0x16ba63dc07303d6 0x3ec3904c7d8832 0x32060a0817298ff 0x5d2641c0530e41))) (q (q (w 0x5ba642c16f00a6 0x296c11c4c87827a 0xafc1244239862a 0x322e1c687ee9913) (w 0x233a646c4b109a9 0x4143904b339666 0x28046304c8f81f2 0xeec5614c61919e)) (q (w 0x5140a587209923 0x325625784f29927 0x17aa64bc0ff0e41 0x2e1e177861d170e) (w 0x922581c3ff1605 0xb745104c9980be 0x17c3904c9b86f2 0x327619b8335018e)))) (q (q (q (w 0x239c20b84830da5 0x24ac2d744839206 0x2f1264fc4e70da7 0x24ac2d94ca18b16) (w 0x25664ac85ee9947 0x326c59c4ca58cc2 0x162c1ff898c9673 0x5de0bb81929937)) (q (w 0x25ca653c06f18cd 0x1bc5a74ca989f2 0x239c4d68aa69957 0x31ce63986a2954f) (w 0x10ea656c2b50491 0x32c65538caf8e22 0x198a659c5410cbd 0x2c942624cb595c6))) (q (q (w 0x223a65cc3ff196f 0xe3c51c4207840e 0x223e2538b00871f 0x131265dc11116c5) (w 0x162c2cb4cbd93a6 0x325e0888c96997f 0x144e28885130985 0xc1a660c12b09c9)) (q (w 0x19c42c04cc385ca 0x133c01d84d0998b 0x149c0ec89ce998f 0x332e1028cc49993) (w 0x13da666c07d13a1 0x39447a4ccf8856 0x1b643d1866299a3 0x18c41f783ed05ca))))))) (q (q (q (q (q (q (w 0xe946304cd3874a 0xfb41f58cc098c3 0x2f562938bd499ab 0x332a66bc66d12dd) (w 0x261c1834ccb8a16 0x336e283891a99b3 0xc6266ec1f30afd 0x156c5594cdf845a)) (q (w 0xfb41f584e49567 0x5c00683e699c3 0x338e137809887cf 0xc1a672c0670871) (w 0x168c26a4ce781de 0x33ae2a5865c99d3 0x26ea676c78f0e81 0x127c2c249bb8cd6))) (q (q (w 0x33c60fa83de99df 0xf7a679c6910ebd 0x123c2794cf583da 0x8140b7448f89e2) (w 0x13ec2784cf78a16 0x307c39c4cf98c36 0x33ee3cf8594983f 0x5aa67ec4ff1275)) (q (w 0x7ae0f58cff80fe 0x134a680c505171d 0xf2a681c4d108da 0x7e40b74d059846) (w 0x342633886289a0f 0x16bc3b48a1f1865 0x342e338862c9867 0x2b8c2d74d0d8a16)))) (q (q (q (w 0xe941f783eb0cc6 0x4ac3698ce09a1f 0xfbc1f58ad91122 0xfac09584e899c3) (w 0x15744484d1187da 0x16e441f4d139a22 0x345e56c88909a2b 0x186276806109e1)) (q (w 0x34660a6842709dd 0x18268dc61b0c4d 0x347630d84af09f6 0x18aa549c61b1525) (w 0x13fc3154d1f8c36 0x27d420785a89a43 0x348e0fd858093eb 0x34962ca88df0bdd))) (q (q (w 0x1312693c1e90b01 0x34a61f483ed01d6 0x228c43d86311a1d 0x34ae3358d0f8ce2) (w 0x34b61f783eb0b5d 0x1f6466a873d0ece 0x16743124d2f8a16 0x23fe47f8c5d0c12)) (q (w 0x13da62ec06f02bd 0xec41ed4d31884e 0x34d61b783069a67 0x18215dc2bb0179) (w 0x197a69bc6050c1e 0xb9436c4b5396a6 0x34ee0ec83ca9a73 0x1fda69ec13902d5))))) (q (q (q (q (w 0x12cc2684d3f83d2 0x226400983e69a83 0x350e337896e87cf 0xc1a6a2ccd90989) (w 0x183c32b4d4794e2 0x3526233846b099e 0x352e69581ef0b09 0x2244270891d17a9)) (q (w 0x223445187f715b2 0x14fc2a285470ace 0x352c2a783ed07d6 0x352e0f7858697ab) (w 0x352c3358bd51a1e 0x14fc6174bd597aa 0x334469f4c2f8a36 0x18a2687c1d507d6))) (q (q (w 0x56c06a8d030c12 0x161c0ea8d0f111a 0x1ce4356892f185e 0x1f64688812b0e82) (w 0x30be2a78d1717aa 0x25143d289d71a25 0x19ac33888a310f6 0x2f543ec854f185e)) (q (w 0x28761b48a1c985f 0x340e2a381e90afd 0xf2c687cc290e01 0xdac689c1d91a23) (w 0xe943188d030fee 0x19ac33888a310f6 0x227c6178bd50fb2 0x335468b4d3f90d2)))) (q (q (q (w 0x394263872b11ce 0x14fc2a3888d0fee 0x30bc69f857d0a36 0xfa41f68bd50fb2) (w 0x34b25eac89f10d2 0xe941914c2f935a 0x4ac68bc2e519ab 0xb3c24e85f29a7f)) (q (w 0x8143dd887b1a9b 0x157c1f347bb8406 0x1eec2c285870a2e 0x227c4348ce10fb2) (w 0xf9e617877317aa 0xf9a3ddc2a10bd1 0xf9e44f88691a56 0x30ca5eac5370f61))) (q (q (w 0x1254617c3ef07d6 0x277438243e787ce 0x13fc69788909867 0xf9e44f83e710d2) (w 0x305a434c3650609 0x41c0b74c178dea 0x29bc0ae4ce18fee 0x34be10d82669a57)) (q (w 0x25ca6a7c42b09d9 0x13c24b9c10f09fa 0x13c26a8c4b50ac2 0x18743154d53896a) (w 0x355e1f3889f1aab 0x355a6acc1fb02dd 0x160a68ac89f1a2a 0x142c44f4d57892a)))))) (q (q (q (q (q (w 0x14243144d159a2a 0x165428d8bec9ab7 0x357e18086d89abb 0x4ec0f78ce110a9) (w 0x1e64598836506d6 0x21ec3188bc70eb6 0x345444a86290ce2 0x316c451850b0c3a)) (q (w 0x133a5e3c89f07ce 0x43c18a4ce18a82 0x35860f7816e9a2b 0x187c02a805718e9) (w 0x2a7630f8a9c98eb 0x358e11680fb0629 0xd4a6b2c1fb02d5 0x8b44f74185830a))) (q (q (w 0x35a607588f29acf 0x4c00680170e49 0x42c3924d6b915a 0x4143924d6d81f6) (w 0xbc41884d6f81f2 0xb4c4a94d71845a 0x1194288844292a7 0xea41d589609ae7)) (q (w 0x35de28286249aeb 0x126432484610869 0x3c43404d798bae 0x5c3a94d7b81be) (w 0x35f63f2800d0026 0x62254cc0c71531 0x23f41914189869e 0xd3e47388eb0256)))) (q (q (q (w 0x35ca6bfc3470501 0xc1c32580250d02 0xcca6c0c3050c9a 0xb412e4d838276) (w 0x1e241834d858072 0x6260c481ca8f13 0x361e0a1850109dd 0x207c50084a71981)) (q (w 0x142c28286f30f9a 0x83c10689cd0836 0x82c10788689b13 0x1bfc03e880890d3) (w 0x233a6c5c0530266 0x16e44044d8d91ce 0x35826c8c8271b1f 0x5d26c9c0d50a16))) (q (q (w 0x362c2858d9583de 0x20226c5c0d51b26 0x129c39b4d939ace 0xc4c06386fe8e6f) (w 0xcd4121837f14ae 0x20ac10485eb170e 0x2d8a6cbc61d05de 0x52c37f4d998216)) (q (w 0x295c1778313018e 0x20ac1dd837f1b37 0xd445c04d9d8412 0x91c14086ff0b1a) (w 0xbbc4158209044e 0xce44048b818c3a 0xc4c52b861d1b3a 0x20ac1dd837f0622))))) (q (q (q (q (w 0x20226cec2ef0412 0xdfc1888d9d045a 0xbbc41582090776 0x36746cb88089b3b) (w 0x52c08886fe9b2f 0x31c0ec87eb1b3b 0x36760638d9c9b3f 0x484601cc0302b5)) (q (w 0x1fac1b58d9f01aa 0xe746cb88351b3a 0xa5412e4d9f970e 0x368e14a8d849b43) (w 0x82c2dc868b104d 0x1a4c27f88229b4b 0x18746d2862b0242 0x45c40f852701aa))) (q (q (w 0x20d40638d9f0dfe 0x20246ce87eb1b2e 0x2cc44e28bc09b3b 0x18c46c988270ba2) (w 0xc4c1aa8d97106a 0x30f26c9cd9d05de 0x366c5238d9d8766 0x8246c988151012)) (q (w 0x364e30e82ef1056 0x18ac27f8b7f1045 0x40c40f85271b4a 0x2a943f58355106a) (w 0x20ac52385eb1492 0x364c6cb820916ce 0x36926cdc61d05de 0xb440f82670a4e)))) (q (q (q (w 0x91c6cd86ff022e 0x2a943f58339106a 0x365c52382ef1492 0xd1c1408299052a) (w 0x364c5b382090bd6 0x826404882b0c3a 0x2e2415c22d1701 0x202205cc0bd033e)) (q (w 0x295c18983111056 0x17ac5b383390412 0x67e30e82ef1b26 0x844106841b0b65) (w 0x198c1ce8ac28413 0x8342d887670f4e 0x1f3417786310422 0x67e6cb8835033e))) (q (q (w 0x2402415c5091691 0x2d2440f4b8181aa 0x82c2cc83f907fe 0xffc2cc4d938422) (w 0x207608b881c9b2f 0x365a4b2c15112c9 0x1bfa6cdc2110416 0xcca37fc0fb0216)) (q (w 0x20c26cfc2430776 0x19ac623419f833e 0x209a6d3c8311b4b 0x1d5c40485b91b26) (w 0x18b430482090ec6 0x369c411866b18a2 0x369e30b83149b27 0x1dc0f786ff02dd))))))))) (q (q (q (q (q (q (q (q (w 0x20c237fc1211356 0x179c32c49ab9b26 0x142c4184d938a8a 0x20c24d5c9ab1b53) (w 0x106c5514dab8cd6 0x207c1ef84a7073a 0x208c28285730256 0x181430d862d12de)) (q (w 0x83c10683870c4e 0x26ac3e6819f1022 0x208a551c8311b56 0x205456c862d1b12) (w 0x36ac0cf88111546 0x4ac1924aa39062 0x207c1fc8ad29b5b 0x280466084a70b32))) (q (q (w 0x106c3b187690eae 0x2b64413882316f2 0x20c455188090b72 0x8344d587cd1b56) (w 0x67c40882110416 0x2a8e4d685b09357 0x16c2569c7670411 0x277c3314b899712)) (q (w 0x18c44e683a51b57 0x67c408820f041a 0x103a6d7c9ab106a 0x153c3304db188de) (w 0x36bc57688149b67 0x36d64d682089b5f 0x17446da87550b2d 0x36e6108820b1b6f)))) (q (q (q (w 0x1414095888f103d 0x834686862d0f9a 0x36bc4118d8f0ce2 0x209a6c7c19f1022) (w 0x26ac41a8d8f1b72 0x20226c7cdaf1046 0x142c1d283290dfe 0x67c408820f041a)) (q (w 0x1f32194cd8f102a 0x83c10683291b5a 0x36bc411819f1022 0x1bfe1d286628653) (w 0x1bd43d58daf8c62 0x20446c788150652 0x67e4d58835033e 0x20242dc8db7104d))) (q (q (w 0x36b2194c2110416 0x1e024d5c20f041a 0x182c68a4d8f8c62 0x2b4c3784dad9522) (w 0x8342d84ad3864a 0x17445e04db78422 0x7b46994db9904e 0x36ee1bb8d709a67)) (q (w 0x1faa0cfc19f1061 0x354084830b06de 0x67c406820b041e 0x4fc03b816a9b7b) (w 0x341c0908ad29b7f 0x20c4107820d0a12 0x14245be4ad3902a 0x1fac56988111062))))) (q (q (q (q (w 0x21a4182881506de 0x261440f820b1b7a 0x21a6107819f101a 0x1fac282854309a1) (w 0x82c18480d501c6 0x203436c84a5130a 0x2b4e1078211033e 0x20c2683c5b91b71)) (q (w 0x21a43e6881f15a6 0x1d8c10448698c62 0x834504486990d2 0x2052569c19f101a) (w 0x366a569cad31a1a 0xca45694db9935e 0x362c1844ad39062 0x2034105820f1b7b))) (q (q (w 0x2b4c3768985033e 0xca43154ad39062 0x2044418861d1b52 0x24b44d5432995a6) (w 0x67c406820b12ae 0x203436f8a74925b 0x8441078d8f033e 0x21a419487cd094e)) (q (w 0x11dc15185e68653 0xc2c6da86de90d3 0xd541c687eb01de 0x67c406820b041e) (w 0x16e43ad8bc095a7 0x3ac26188090e62 0x1f326c7c19f101a 0x146c2e78d8f18b6)))) (q (q (q (w 0x2b4c253865b0cb2 0x36da569c61d0c4e 0x83c31786d90ec6 0x129c5698d8f8422) (w 0x2b4e19488351062 0x3bc32d838d0fd5 0x265c51284c50a36 0x20346cd83ff0eba)) (q (w 0x20c46c78d91033e 0x2aac1948835094e 0x204449687cd1062 0x36e4104492d95a6) (w 0x18b2104c5b9104e 0x20c440482091b12 0x189a496c92d102a 0x2044404861d0412))) (q (q (w 0x1f32104c831125a 0x83c53a83091b16 0x24b60cf880d0416 0x20d4418866b0411) (w 0x152432d42098652 0x205468687cc94eb 0x1b7c4758a091356 0x20441aa80d5061a)) (q (w 0x182430e865b09a2 0x14142a08d770c0a 0x2034105820d0cd6 0x20d4104881f033e) (w 0x183c26a48118652 0xfe43f5854b19d6 0x35407183550b9e 0xc241828bc10b32)))))) (q (q (q (q (q (w 0x1dac3b186910eae 0x8342dc882716f2 0x2034108820b041e 0x20d4104881f033e) (w 0x36f2104c8110652 0x1f345bc876b0d22 0x8342dc8209104e 0x67c406820b041e)) (q (w 0x161a0cfc8091022 0x67c41842098912 0x67c5438822833f 0x20d41fc8ce0841f) (w 0x1d8c3ab8d070b32 0x83c2dc88270b62 0x844105820d1012 0x67c41184fb095e))) (q (q (w 0x83455186de833f 0x24b440f420b8422 0x5d20cfc20b033e 0x67c418420b80fa) (w 0x83601e840e833f 0x2e3a107c54516a5 0x1982108c4af09f2 0x2f1c3ec432995c6)) (q (w 0x1f662578cf88f9b 0x35b23f5cd290f99 0x11a46a44809821e 0x204630d8cfc901b) (w 0x35ca40ac61f12c9 0x3c63c481f8b82 0x1db62e0876c9047 0x2b2a22dc45d08b5)))) (q (q (q (w 0x19bc10348279052 0x20c61668c26840f 0x358a241c5530905 0x12cc606483585e6) (w 0x120e24b8482925b 0x35e0cf80e101ad 0x197c5f4860f19d1 0x4541c9854b0cb6)) (q (w 0x135401e8c3081c3 0x25ec5f4865f0c1e 0x25962a581150726 0x6d24bdcd5f0989) (w 0x1cec46b49ab90d2 0x301a551c12d0e77 0x192446a82910682 0x280447787a90df2))) (q (q (w 0x19fc467819f0e72 0x67c18d83e7025e 0x10042538aa30e76 0x129c6c687910c9a) (w 0xc2237cc4a71666 0x2bac260473b843e 0x6d2551c4a707fe 0x1fd201ac03503d2)) (q (w 0x163430c4acb8a92 0x2bae3968b7895a7 0x1392599c46f0cbd 0x106c256c4ad024a) (w 0xc24679859896a7 0x2f1e28685809783 0x1e12603cc7302b5 0x16e412f47858216))))) (q (q (q (q (w 0x309e0958692981b 0x18043268a2915b9 0x27dc2d84c738bf6 0x16ba155c2ab13ef) (w 0x33a62c58c798836 0x16d25f7c8bf17dd 0x1a0420e84e50096 0x239c2fe84830886)) (q (w 0x902679c19f135a 0x10844f14cf9808a 0x67c46b84e1024a 0x33f620d84e493c7) (w 0x17f41fe85d30b29 0x309608b8c249a0f 0x24bc2918a2d0981 0x1a740794d2991de))) (q (q (w 0x31ba079c19f0cea 0x3ec0b74c6f8216 0x8140ba4d49826e 0x27b45984d638a0e) (w 0x3400b877a93db 0x16023e2c7c50026 0x152432e42098412 0x35ce27c8ce09adb)) (q (w 0x17bc2f982890ed9 0x362e1b4864c9b13 0xe941728c230791 0xb0414f8d7e9847) (w 0x73415881af0362 0x40c3fc892c8563 0x17c03184ee8583 0x14c02b84ee8ff3)))) (q (q (q (w 0x2b7e56f86669aff 0x165c23185d512c1 0x19826c7c19f0b32 0x72a6c8c6370aa2) (w 0x154c4b04d9b83e6 0x23826d4c19f0aa2 0x127c00648e185ce 0x178c32b4db58942)) (q (w 0x67c33a4db78f62 0x160cf80048ceb 0x1a024ffc19f13fd 0x67c33d4681833e) (w 0x19fe0cf867e8cf7 0x1b5a36ac19f0da9 0x67c36846d7833e 0x1a3e0cf868e8da3))) (q (q (w 0x9b234cc19f0d31 0x67c4b0426d833e 0x2e7e0cf8b9e92c3 0x35d261ac19f1869) (w 0x67c3c44d75833e 0x36060cf8d808f13 0x35520cfc19f1af5 0x13f445c4d7b8b72)) (q (w 0x14243ef4db98fce 0x22826dccdb909f6 0xff42ca4dbd81f2 0x4144504dc192c2) (w 0x1b343a24dc381f2 0x371e33f86d49b8b 0x13433f86cb0481 0x3ac50a404d8182))))))) (q (q (q (q (q (q (w 0x372e03f825c9b93 0x2db26e6c23b04b9 0x1c2c1e54dcf8476 0x19fc3614dd18f56) (w 0x375603f81729ba7 0x375e36886c90481 0x31426ecc5530ccd 0x1dc0b94ddb89fe)) (q (w 0x377e0958c069bbb 0x1a042214de181ca 0xeac6d589f89bc7 0x52427849f9847a) (w 0x2cca6d5c4b70c3e 0x184432b446d88da 0x3ac07187fa9667 0x2b242fd868c9bcb))) (q (q (w 0xa8c15081b49bcf 0x2c2658485949bd3 0x14b254ec1431539 0x13ba6f5c69b0e86) (w 0x944784ded8856 0x4c26f7c305060e 0x90c5024131800a 0x281630e8333066e)) (q (w 0x378a673c36319cd 0x45c26a4df187f6 0xb9409583229be7 0x37d41da88749beb) (w 0x37de1ce87350dea 0x112c2d2820d0b4d 0x10d2106c5cb0b8e 0x173432c4d579aae)))) (q (q (q (w 0x319c45b4df98b8e 0x5cc06381749bf7 0x149c2e8864e9bfb 0x1ab40ae464f86de) (w 0x3806543820c9bff 0x186c68e84af1a9d 0x302660485b49c07 0x31e2702c5d912c1)) (q (w 0x19b46fc4e078bfe 0xcd464c83369c13 0x382e58a88ca9933 0x9ec4658af91bf1) (w 0x383e0868d629c1b 0xc1a708c5411159 0x13c33d4a7b94f6 0x385608681749c27))) (q (q (w 0x17342e385410cad 0x96c58e81729c2f 0x22b40778d0d0a16 0x171c32b851b07ae) (w 0x200c70688610b9a 0x311c45b8e09071a 0x212c46588c70cda 0x232c463866d1c2e)) (q (w 0x24044f8843a87af 0x22b456c88b70836 0x25f46fd4b1d8a36 0x38c24e806f163a) (w 0x21841eb8d7d1006 0x382432b8e0d071a 0xb1c46588c70cda 0xb7c3e285c70b9a))))) (q (q (q (q (w 0x212c225845508a2 0xd04288896087af 0xab432485970516 0x17446168b3118fa) (w 0x22642df858b162a 0x106c21a4b158c62 0x38041fc88b7163b 0x172c2e385b90b4a)) (q (w 0x37ec58a8bee9bf7 0x26b448189dd0cc6 0x1dcc3bb875711de 0x127457085f30eea) (w 0x18c422a84510896 0xb7c3e282c7118e 0xf5c225845508a2 0x33ac40143d79096))) (q (q (w 0x1804660444b9196 0x173432b4451864a 0x4140b54b158b8e 0x1e3e090878e9bf7) (w 0xd5457c863116bd 0x2c4e02f8b1295f3 0x1174288847f1bc5 0x138427284350182)) (q (w 0x129c1ff84c50982 0x1c7a700c8990b7e 0x19ec079851f0a4a 0x22fc4a085a681e7) (w 0x172c2e3827f04f6 0x35ce2578d729283 0x1504704c4af198d 0x38664d884f09c2f)))) (q (q (q (w 0x112a70dc5f718f1 0x17341aa836306ca 0xe9c331444b8b8e 0xa2c14885969c3b) (w 0x6fe0df81b09c3f 0x1874177889d0671 0x38864db8762913b 0x232c1ff891906ca)) (q (w 0x1904106866b117e 0x3ac45683d7110e 0x22b4463889d10c2 0x198a44ec8b70836) (w 0x1bd43d483230bf6 0x4ac66087411402 0x106c44e8875074a 0x22b43f288b7094e))) (q (q (w 0x221c282850b09fe 0xcca44ec8c707ae 0xd8436b4e23829e 0xe746c14e2586ae) (w 0x6cc01981b09c4f 0x24ce49983c89c53 0x138c1ad823d1b51 0x275c1e48327143a)) (q (w 0x34a438586f511de 0x18c43d587a30f4a 0x4ac33588cb127e 0x18ac30d88b7094e) (w 0xb1c44c85bf0c5a 0x232a271c3d7110e 0x2042715c66b1372 0x48409588b7095e)))))) (q (q (q (q (q (w 0xb1c430844b1846 0x38b61eb888710ea 0x38b44a08e2b0c59 0x21d41d284e3115a) (w 0x227444382c71aaa 0xe62271c3d7118e 0x5d418986550346 0x36b4087891b04aa)) (q (w 0x18b41eb827f04ea 0x68e548860b0c12 0x18c44a285531b01 0x195617288990b7e) (w 0x23bc32a866b1195 0x4b40978903130a 0xf2461187010e06 0xe940d188610896))) (q (q (w 0x2a1c6aa88b710ea 0x18b41eb8887058e 0x231c335862c8347 0x343c1e4444b913a) (w 0xd9432ac631074a 0x221c163844b1196 0x231c44e8d5510ea 0x41c1cc444b87ae)) (q (w 0x9d4687c311062a 0x31cc4904d8184fe 0x24861b58add0a4e 0x36b606a81071006) (w 0x5d418981e30731 0x18c46c082551b5a 0x221c13f82751196 0x162c33584a707ae)))) (q (q (q (w 0x22dc22588611282 0x22b4315860b0c36 0x138c3f2862d0346 0x2c2a0d1c8c7113a) (w 0x212a12ac425025e 0x41c40141a38346 0x88436086d084eb 0x18cc28e86488897)) (q (w 0x26e46ed88ca89c7 0x212c2dc88bf058e 0x21d244ec61b0346 0x2c2e1ce83a51c46) (w 0x22761eb8887113a 0x150445684a71449 0x19ac58a851b1b03 0x1dcc2f885d11196))) (q (q (w 0x31e43b189ad125e 0x16e445f858b058e 0x13da0d1c1a31096 0x13ba58ac14f1362) (w 0x227445b4dad827a 0x182c18841a38346 0xd541b28b46913b 0x231a5a3c5c70b9a)) (q (w 0xe7462441a38346 0x94412685a69893 0x388e0d185cb0b8e 0x16b2716c0630855) (w 0x212a717c251049a 0x13fc25d4e319282 0x27bc30c84cb019a 0x92c30e8d5505de))))) (q (q (q (q (w 0x172c22a827b0b9a 0x68c12888c7049a 0x22b40958b84849b 0x22dc28585050fca) (w 0xe9411d8ad90c5a 0x91c43a8251118e 0xf5c44381a3049a 0x221c16383a51c56)) (q (w 0x9444a088c707ae 0x68c126824710ea 0x221c16389f2849b 0x23ac4e644bb87ae) (w 0x221c0d1823b0e02 0x93443082e507ae 0x14242818c548997 0x12ec0ea8b130c42))) (q (q (w 0x92c007829b0996 0x9fc13d85cd0636 0x68c46385cb08aa 0x142c463424b849a) (w 0x94412588751aaa 0x231c55588c70346 0x308a125c1a304a2 0x19045a388750256)) (q (w 0x221c12587e5058e 0x231c126886107ae 0x22da125c1a304a2 0x944463824b1a36) (w 0x19ac705424b8346 0x8ec1638e23117e 0x212c12581a3118e 0x172c2e385a68347)))) (q (q (q (w 0x1b7c4718e108497 0x22dc20d812b154e 0x218431383550c36 0x232c7068df90cae) (w 0x1652126c5c70b9a 0x162c1ff8aa70eaa 0x83445f841b0ba2 0x141445684ff116e)) (q (w 0x22dc09582518c5a 0x34343f2824d09fe 0x106c55b424d8c5a 0x173432b85491006) (w 0x221c55587e50b8e 0x22dc28288ad049a 0x232a126c62d09fe 0x22dc095824d04a2))) (q (q (w 0x18b455587e509fe 0x9343208874849b 0xc4a128c671049b 0x19ac126427b821e) (w 0x9fe10d825e849b 0xc1c19180c11bdd 0x2874598823f05ca 0x1bd431883651412)) (q (w 0x1e8c47787ab0d22 0x38c214dc3a5127e 0x9d418943d79662 0x2184305835506d6) (w 0x232c30e88750536 0x22641288887049a 0x23bc14d886107ae 0x21d41d2893f0f46)))))))) (q (q (q (q (q (q (q (w 0x94444388990c3a 0x18ac12688cb0c62 0x26bc2ca42758a16 0x17441ff858b19d2) (w 0x22b427f88b707af 0x18ac12688cb0a0a 0x26b467444559c62 0x22dc59887910977)) (q (w 0x232c1b2863109fe 0x132e1288887049a 0x22fc10685050c55 0x18ac22a88610996) (w 0x212c13f8596841b 0x1d5c0d1858b0ba2 0x9fe31886630f46 0x2184425822d0495))) (q (q (w 0x8ec13f829b117e 0x198c3d586f5064e 0x21d445b83a50256 0x18c4106861d0c36) (w 0x232c12888871132 0x83613a87e5049a 0x2c0a125c9ad0b5d 0x22b445b83e31bee)) (q (w 0x68c28284ff0ae6 0xe1c43088030a36 0xe34314850b0fca 0x17342e386571bf2) (w 0x86c18641a38cda 0x22fc2dc884a849b 0x68e10681a304a3 0xc1c37389971201)))) (q (q (q (w 0x146c2a088ad01de 0x195c1c683551006 0x186c45b85cd0b8e 0x68c30e887505ca) (w 0x19b46fc838710c2 0x9d63ad85948347 0x380213fc39d127d 0x1a44738a1f132e)) (q (w 0x2c243aa875d00da 0x162c20d85d10b2a 0x22dc28587e507fe 0x68c4658ad90c52) (w 0x11563388ae5115a 0x364414284971ae9 0x32fc2f785f1127e 0x1d5c3b987a7185a))) (q (q (w 0x33a43b189ad0ece 0x21d445b858b0ba2 0x16fc22a861d0c36 0x9440d188cb1132) (w 0x314c33141a3841a 0x24bc6c042518c62 0x115628d8ce90ec6 0x195c22a8ad9116d)) (q (w 0x16e445f85c70b9a 0xf043314455841a 0x1dcc3d38b310be2 0x1d8c4d6876711de) (w 0x26da265c6310ba2 0xffc67d45bf81d6 0x25f458588ad127e 0x33a45b688b70476))))) (q (q (q (q (w 0x115446585d10996 0x22fc2c581a3110e 0x31e222ac20d0b72 0x295421a45c792b6) (w 0x19ac22a45cb8b2a 0x10b42f744559096 0x1e9c3ab87790b2a 0x8ec585893f0f46)) (q (w 0x24646748b6d116e 0x115446585d10996 0x212c2dc88bf0b16 0x68e0d18887041a) (w 0x2582106c10902dd 0xf4222ac5d50ba6 0x23f43ca45cd94ee 0xe94095894511f2))) (q (q (w 0x1e565148a248c43 0x276c33047e58c92 0x212e26589189007 0x17f4430c76518f1) (w 0x106c33088030f4a 0x24fc4a383c890eb 0x17602e842a910f 0x3ac44cc3ff0989)) (q (w 0x22de1da83e2915b 0x22fe2cc8c3f0b29 0x232e07583ff136d 0x23e62ae84f90afd) (w 0x147460048fd8a86 0x263a4adc3ff1283 0x263e25982f7028a 0x26be09280db02b9)))) (q (q (q (w 0x24f24edc3a117f1 0x4a4340493d88fa 0xd743254a55824a 0xb341e446358c6a) (w 0xa242f74a7786d2 0x1142284ab78be6 0x17d2228c12b008e 0x120421a45f588ba)) (q (w 0x53c5a14b0b88fe 0xe8436a4b478c3e 0x2c7c3314b85874e 0x30062538d28963f) (w 0x16d2547c113151d 0x17dc2d84c3f8476 0x37ea67dc66118ab 0x4bc33d4d1b80fa))) (q (q (w 0x95611f82549b03 0x8326fbc2ad0b61 0x68c463420d83f2 0x11fe23f85f28347) (w 0x1392463c36b16bd 0x29543408df9884a 0x38065c28dd89bf7 0x1b3636687450a61)) (q (w 0x110a705c4a71131 0x256e20e868112b6 0x2f845f280390235 0x1394217815c97cb) (w 0x1a02217c4a7098a 0x1bea706c443083a 0x110a1bac37504da 0x300422146fb882e)))))) (q (q (q (q (q (w 0x38462a885530c62 0x1bee1f58a550df5 0x388e1b0821d0619 0x378a715c4a71159) (w 0xf92718c401082e 0x199a719c3870cde 0x2da25b8ccfb16e2 0x2fc419b4b698346)) (q (w 0xa025f8c6050c5e 0xce41d783b3042a 0x378a71ac1a3066e 0x38de076851f0a4a) (w 0x110a23ec47d0bdd 0x8147194e3987f6 0x1f4c5f087d49c77 0x1d0c20b869a9c7b))) (q (q (w 0x177a34dc4610a62 0x147438f45df88ca 0x38e426047438a46 0x38fe2a488009c73) (w 0x38c61fd841d1c61 0x144436684650be9 0xbfc3c0447f88fe 0x85c10a83348beb)) (q (w 0x390e28885309c83 0x16c6444be797ce 0x391606e8e369913 0xa02176c12d05d9) (w 0x68c1d842818346 0x27f60d189fc8763 0x1a0a510c1a31441 0x68c1c046838346)))) (q (q (q (w 0x29260d18a488703 0x291a4f3c1a313cd 0x68c1c44a478346 0x2c6e0d18b1a8713) (w 0x2e425c1c1a31705 0x68c1bf4b918346 0x360d1800c86ff 0xa5a452c1a31149)) (q (w 0x68c16e42978346 0x4e0d1801285bb 0x2ce200bc1a3002d 0x68c1034b398346) (w 0x254e0d18952840f 0xac26dac1a31b69 0x68c69942b18346 0x68e0d18a049a67))) (q (q (w 0x3063e680c10261 0x5bc098c1330e51 0x391e16383da940b 0x742724c00d0ee1) (w 0x4ec1da83331912 0x392e0a583329913 0xdca726c3a30da9 0xe141ef43738d1e)) (q (w 0x394600b87289c9f 0x33f23a6c26d0e99 0x90c523491d923a 0x5c0098e489ca7) (w 0x39564a983da9c93 0x5c3904e578762 0x118c2f74e59801a 0x36ec31e8d929cb7))))) (q (q (q (q (w 0xb4c1498953052e 0x254a6c9c3871c66 0x39761f283df075e 0xdec5c889531125) (w 0x8bc13148939cba 0x6240e84e5f8476 0x398609c80a50313 0x398e42880eb0fa9)) (q (w 0x194201fc08b007d 0x11c2724e6586ca 0x39a62fd83049ccf 0x394600680131ca1) (w 0xc146f782850791 0xd5c1b086d49cd7 0x39be1b587ee9cdb 0x39c6260858f0dc5))) (q (q (w 0xc52739c12f1bf1 0x166273ac2170426 0x3bc3e94e778b16 0x1f82513ca270f96) (w 0x179a73cc85d01d6 0x6d432e808f0122 0x39ee03f81748bcf 0x1fba73ec72d19d1)) (q (w 0x17442cd4e7f83c6 0xe0416a80b49d03 0x22c0d781b50372 0x3a1604f80b49d07) (w 0x88a4bac13f12e9 0x5fc1404e87859a 0x6d40d8808f1d13 0x7ec3fa4e8b8702)))) (q (q (q (w 0x8b45174e8d840a 0x25441138e349d1f 0xee41404e918632 0x5fc72a43b98776) (w 0x184411685e69cab 0x3a4e1c983130632 0x179c32e8477012d 0x6d418c8611044e)) (q (w 0x41c4698c4b19be 0x38c427044778726 0x3c406045e7898a 0x312e1138a2e8183) (w 0x38c612280a300c9 0xac2566cacd0fa9 0x4443a942b182fa 0x396274ac7cb01fe))) (q (q (w 0xd844784e598026 0xebc1404e97804e 0x3a662038de2875f 0x10e26c6cd8d0ea9) (w 0x38f43f44e9b8802 0x18444aa4e3d8fae 0xc4c7498227012e 0x25564698319036a)) (q (w 0x1a02749ce550361 0x3a7606d80e91ce6 0x1660e780590399 0x16272bc17f1cad) (w 0x6c202cce570762 0xb7c04b4e9f9cae 0x3a7c0d683db08ea 0x364a23ace570762))))))) (q (q (q (q (q (q (w 0x24bc44c4d938cde 0x392e1238e4a9caf 0x3a7e1c38b3d12dd 0x2652750c3530501) (w 0x3a961bf8ea38772 0x7d44494ea78722 0x4ec71a4ea98cde 0xbbc18c8951044e)) (q (w 0x39143408e389d57 0x34f603b8d3c9c73 0x38e2158c1330561 0xec271cc0ed01ba) (w 0x33d41f28ead85b2 0x3abe4a98b8299eb 0x33d4758c38b06f6 0xeba75ac66f1d67))) (q (q (w 0x1dc12e43af8766 0x10046f84eb7848a 0x36c07486809be3 0x1d4a75dc4c51d73) (w 0xee47258995028a 0x20bc4c08a5b06fe 0x3af617787cf0fd2 0x37c275fcdf10989)) (q (w 0x3b0e2628ec187d2 0xac2762c45d0869 0x10c21c4ec7802a 0x3b261dc8d828087) (w 0x3b2e1bf82b704b9 0x5aa75ac1ef1d69 0xc12766c0d503de 0x2e143314ecf851e)))) (q (q (q (w 0xa02768c631153e 0x3952344c3b90d12 0x2f4c1e44e558712 0x3b565c883de9da7) (w 0x37c078867b0e85 0x3b6626284c11daf 0x3b6e20d88e909c1 0xeb634c86fd0759)) (q (w 0x1d3a37dc6fb09c1 0xa2c11146fd9bba 0x3b762a98df09bbb 0x3b7e2e1823b0b61) (w 0x2c6c770c2d30711 0x29244c04e5d9cba 0x257c0b7850b10c6 0x5d2771c1fb0276))) (q (q (w 0x1e544604ee584b2 0x149c1b58d671416 0x3b9e285880510c6 0x1e82774c13b1ac1) (w 0x3b9c77447a185de 0x84c4f7880e9dd7 0x3bb47718eea9ddb 0x3bbe09d89fc9dc7)) (q (w 0x296c52483b91879 0x3bc6177861d0626 0x3bce0a581451141 0x89c4a883b90675) (w 0x3bcc4af8a490632 0x39c277ac82f1de2 0x30343cb885d126e 0x146c1aa82951416))))) (q (q (q (q (w 0x236404981af035a 0x187419a83b90376 0x23660a581450ee2 0x39c667e892b16f1) (w 0x8ec5804ef790ba 0x129c09088d91df3 0x3bee43181e91dda 0x37c421c8e110e25)) (q (w 0x566094815914aa 0x1544253841b1602 0x3a406d88550aa6 0x3bec19c8efd8476) (w 0x18742538ee30fa6 0x153c0f48ef510c6 0x10e277fc0d51dda 0x1a42dc822f1476))) (q (q (w 0x1c5c2c5868110ba 0x1ce439e86d91c22 0x18c4253841b19fa 0x52c3b8885510c6) (w 0x1ea43314a3b8242 0x3c0e67e8a011e03 0x3c0a782c7130871 0xccc1ce841b02b2)) (q (w 0x154c2a884a71476 0x3a406d88550c62 0xb8c30a82f71dfa 0x7a477a87d31dfe) (w 0x3542a78ee31dda 0x3943f34159894e 0x39c43914a3b900a 0x4840a581450476)))) (q (q (q (w 0x27bc4fe87a10456 0x289c6b38a3b0c3a 0x190c1df8eed02b2 0x129c06a854f1dc6) (w 0x10d438c891882b3 0x125420d885d0dc6 0x152432085830b72 0x3bd443188650cd6)) (q (w 0xdfa38cceed03d2 0x233451d8ef316e6 0x1e8617780d50626 0x3af40a280e50031) (w 0x392c3d08ac30bd6 0x296c18a83b90456 0x21923d0c0d505de 0x2dce4318a2718b6))) (q (q (w 0x1c6406a8eed0f42 0x5662a780d502b2 0x1c6648c892b19f9 0x307c67e47a18836) (w 0x5ba60fc5d10b16 0x3bf60fd8ee38a16 0x3bd277fc5b90c55 0x29240df4f0783d2)) (q (w 0x29220dfcb670676 0x6fc4a88a5b1d46 0x157c2ac878d0a8e 0x7a44178f071de6) (w 0x3540dfc2ef1dda 0x2fc45f688cc9d47 0x3b9c2bd85730b2a 0x5ac0b887570f52)))))) (q (q (q (q (q (w 0x138403387391402 0xbbc20d83ff1db6 0x2304253813b0b16 0x5647518a3b1ace) (w 0x3bb47784bed81aa 0x62751c0d517e3 0x149c773cb87028a 0x8ac3218a0b154a)) (q (w 0xbbc189835513de 0xefc30e8eed13fa 0x4d462d87289de3 0x2e742cc4f07827e) (w 0x11245ea4f099186 0x19ac2c68619188a 0x12f431785f71e12 0x3b9a5eac61d05de))) (q (q (w 0x199475e839d01ca 0x13647788f0717aa 0x27bc115821b1ace 0x28043d48ea311de) (w 0x48446b87390eae 0x35430e8eed13fa 0x24d25eac15917da 0x48446b8a010f52)) (q (w 0x2c04094867e97db 0xccc141823b0daa 0xe741d383a10346 0x275c4674ea390aa) (w 0x3a475188d50f4a 0x2fb477e87d301b6 0x56406a8eed094e 0x24625f6cbd510c6)))) (q (q (q (w 0x106c42e84e11256 0x219433586410b72 0x218c0ac84a717da 0x3bac5b9415997aa) (w 0x56451380d5094e 0x3441fa415997aa 0x3aaa495c58d0c32 0xed451d8d831ca6)) (q (w 0x35448f88891dea 0xcd4729872696e7 0xbbc0a583b9028a 0x296c11589fd17ab) (w 0x2dcc30e89ef0626 0x2dce17780d50a9e 0x234c1138ef31c69 0xbbc1c2831912a2))) (q (q (w 0x28945148a9a97db 0x23346b388c11b07 0x2fb4402852717c2 0x22245f088cd0c62) (w 0x19925f6c0d5094e 0x235c1ce8a010f52 0x90c3188121066a 0xe14524888b13fa)) (q (w 0x264e17783131326 0xe743fa8e530669 0x18c432688d50a4e 0x1fd2729c35505de) (w 0x394c71e80e517be 0x280447787a90276 0x27f409088d70e72 0x2fb430e83131326))))) (q (q (q (q (w 0x3bb418d82ef16e6 0x19c472e499381aa 0x2f7e4298b7383ce 0x142c102820b10f9) (w 0x214c5ef8a2719ee 0x354776899310c6 0x2f7e6ce8a469327 0x1b320acc1591325)) (q (w 0x2924625499388c2 0xccc5f6c3bb0772 0x44445082471de6 0x6fe41981bf01fe) (w 0x3a92490c6311241 0x2484466831314b6 0x20cc1778ef30b16 0x129c4178d671182))) (q (q (w 0x368444e4921900a 0xc3c7654d9d844e 0xce46ce83b89b43 0x228403b8975048e) (w 0xbbc09d810b01f6 0xdac4a54d9d9066 0x21c359494b8c62 0x1f1a043c525080a)) (q (w 0x361416382d5194e 0x3bcc44d837f0486 0x36743f3883305de 0x1ace253894b119a) (w 0xee45b489951d41 0x28bc08d82270192 0x12f43598ea71136 0x23346ce883305de)))) (q (q (q (w 0x248425388051296 0x2ec20dfc159037e 0xcd2359c3ff00de 0xbbc524824317da) (w 0x16ac39149218c3a 0x192c1fc83ff0b9e 0x1ce449788ef098a 0x4431884a719fa)) (q (w 0xc3c49088370432 0x3fc09083550726 0x326c3914d9d8222 0x3a3c10d84a70296) (w 0x4446ce8e3d945e 0x6fc0ac8bf101fe 0xce410a8bec9b3b 0x18741778d9d0bd6))) (q (q (w 0x296c1dc4bed837e 0x25344954d9d85de 0x36745c383350486 0x359c4f783130456) (w 0x24ae0df861d05de 0x18a44a5866b1ca1 0x642298447089a 0x129c09f810b02c6)) (q (w 0xee24a6c0c70c3a 0x223a6cec32f1b46 0x367419a8da38476 0x31c4a6811b14ae) (w 0xbbc0ac84bd1256 0x4845f681bf0c3a 0x39d409d811a9257 0x12f449580150016)))))))))) (q (q (q (q (q (w 0x316c728492b97da 0x114c223844d1296 0x129c08580fb0032 0x24fc57185b4929b) (w 0x3afa728c41b15c7 0x16d43b1892f024a 0x394e09485510aa6 0x228c20d8b011716)) (q (w 0x2e2e72884a70fd2 0x16340668b690c31 0x28bc747811b044e 0x25345c5837f14ae) (w 0x8ec10a824713fa 0x17ac5b38339073a 0xbbc0ac84bd1256 0x6fe5f681bf0c3a))) (q (q (w 0x24ae00c8b2b0e51 0x31c003813f0235 0xc4c1bf8aa4929b 0xe144698ef29717) (w 0x39461778e9097db 0x2274748c227075d 0x228412383390666 0x234c5f68e5101fe)) (q (w 0xbbc4198889070a 0x3fc4908e3c97db 0x308440b49218222 0x28bc74887269c7b) (w 0x2d9c19c8a49048e 0x44471e89210bd6 0x2fb430e8bf101fe 0x6fc17781590316)))) (q (q (q (w 0x1e6c5fe89809243 0x23342938add132e 0x2a6c460498197c2 0x265c3cd8bfd1d1e) (w 0x2334318852715ba 0x2534450810b17ca 0x20144c084bd018e 0x26525f0c4a71112)) (q (w 0x2f961c18a47075e 0x91c1a980c91141 0x18144ca83330502 0x28bc1138e35075e) (w 0x26045f08be51136 0x129c4198889100a 0x8ac5ea435385de 0xbbc4f7831314b6))) (q (q (w 0x2cac44549818c3a 0x367419a824306fe 0x1e14063811b14ae 0xbbc25e87f51302) (w 0x1e1609083530c3a 0x296c52383af1879 0x260630e82ef0626 0x24aa595c2ef17bd)) (q (w 0x295c08d816318e2 0x2604063894d1656 0xd4c30e84bd0f0a 0x58c31447858242) (w 0x3904586811b07a6 0x5400588171cea 0xd4c30e84bd0f0a 0xdfc520888a87a7))))) (q (q (q (q (w 0xa023c2c4a706aa 0x89c2c680cd1462 0x295c5178e8f0e4e 0x17ac3fa8b8b0f0a) (w 0xce4123821516ce 0x1e1617783530c3a 0x1e145958c4b1c69 0x18741e98339042a)) (q (w 0xbbc0df892106a6 0x6dc46c41bf82b2 0xcbc407839510ca 0x203c25383b90656) (w 0x29aa195c1bf10c6 0x217439585b9045e 0x129c20d87a1154e 0xd4e0a5877110c6))) (q (q (w 0x185409081bf02b2 0x18741e9c33505ee 0xcae19581bf10c6 0xcb41c08efb10c9) (w 0x6fc407832b0486 0x4ec6ce811c8657 0xf4c40784bd018e 0x6fc19588630c3a)) (q (w 0xcae09084a71df2 0x6b21e9c5b91ded 0x6ec0db87710126 0x203c0a581450772) (w 0xd4a3c2c32b037e 0x205e17b86150242 0xcd430a82f706a5 0x218c30e81590f0a)))) (q (q (q (w 0x19021a9c121037e 0x3bec43287858cd6 0x129c431812107a6 0x6fc1a9823b065a) (w 0x6cc28d8692865b 0x6ec0db811d0126 0x205c19a813b0772 0x31c090861d101e)) (q (w 0x6fc0ac84bd10c6 0x4846d1832d0656 0x6de0f18dbe8127 0x129c195c6311e05) (w 0xd4e3358a74865b 0x21941e9c3bb0702 0xce4308880f065a 0xe740df88630c3a))) (q (w 0x3afa40bc0930666 0x1e8c2a88553125e 0x1f4c092893f10ea 0x5642538041036e) (w 0x205c199839d10aa 0x6de31881bf0126 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,130868728892618215167950853),(21,7674638256168252850309),(26,68916889132195395157598356),(27,564567156693471044646867304605),(31,59243416400319521383055493),(33,1477219165248086023),(38,7261345294304266425495363082428420),(44,4503172833691694953948736350560391),(46,13826056335),(48,9076798002144061571207),(67,2048733844561317598386226358026257),(73,453137137287285639664198393908),(92,62870636581021727692275848),(96,25691666153874806527926278),(97,1270064574820999191),(98,130869245464505973024653331),(107,14942159953224739758086),(112,9445872502353392214173),(121,144295177574126863061208438789530416365572),(152,9297848146914723266684),(172,55314591724295593533014037),(187,85839452097665674579779604),(188,7822306782151550607506),(193,9224371956933029240979),(194,9224227824150620029075),(196,67103426489689768914469006),(207,15089819494550180372486),(209,75262642858011976906588310),(219,249114775894806663716754714995179211366452),(223,55315034729890584581546036),(245,761192459732680849),(259,1139516820879065233),(260,1153042465383112864),(261,7969754636150751002757),(262,7969952812676565639318),(263,9445872495206029820064),(264,139102651064468),(272,1315079681447600132),(273,1315106069726666756),(274,10773348927599370608644),(280,99517413433477),(283,810742502202318980),(284,8412530547011919970436),(288,1324087980348203014),(292,95668787273862),(293,27716763718),(294,1387199398966370324),(296,68726255239228),(298,1612476688925908999),(310,1806001728584532012),(314,1914089222039158852),(317,959370086871089305),(319,25637150845),(320,102266259734690),(329,1153060604975915181),(331,77380587498732848208527522),(333,562986241667555381),(341,13209264902900382294054),(343,1396146124410445839),(344,549711874340253388804025647251),(345,15680011712221449338894),(349,515045624710964332880672653447),(352,972894629648474259),(366,869296994543485073),(374,1396163717401862163),(381,138555311210682),(400,1396151622304153647),(404,24093081694),(405,562997787680555030),(406,562997787881881622),(409,104465886920854),(413,1107989974220185750),(418,126035017979635242799349786),(423,15237433991081979469849),(425,1139548161389854877),(441,262462633392378466706752110620),(442,307041168638452088749129302044),(447,1139514621721690274),(448,1139514621251829917),(452,869298643609600157),(455,1031424932129906845),(470,32038895686787773938122796),(471,869299743725289634),(472,106115691282594),(476,105015642783906),(489,76473782584163472933929117),(491,68726255444053),(499,1491011),(504,887298196832829572),(505,896305396087570564),(506,950348591616016516),(507,124804368744580),(513,1477236207812411397),(516,11953940565911115702276),(519,116561924366468),(520,125358017388676),(521,125358554259588),(532,14362984647),(533,13826056326),(535,846853755896435892686703214612),(536,202314904633353),(545,15053020595190753755202),(547,923326993851793540),(549,32038674276312695781498884),(550,932334193106534532),(552,103374594950219900188172295),(553,986377388634980484),(554,269902968825080357342314709038),(555,119860593524899),(557,4612235513113841639501),(566,1153060606586691772),(569,9445872512250003554485),(570,3914970570949589667402261011267716),(571,76472675473262179528188057),(574,202317387915335),(575,911161349525585572552916729884),(577,27716673615),(578,15680155845003858984974),(583,9076770979996205965462),(598,1540278906014343187),(605,27716788311),(613,197370726621249),(625,1711436585126027349),(629,7933050320630171631750),(631,999917878962077846),(634,3121521),(649,1531276106215890964),(670,139102919516317),(699,9482621868161883078792),(710,1868003),(735,15384967400829514850329),(739,24763973719),(740,1958062),(741,3984951637365066612804),(742,19647258394216945212882952),(751,13429788191944442880044),(755,465562772287832854860998648845845125038098),(756,138554371571884),(757,1121500773102297238),(762,124826092322162294972129317),(769,1945622115810689074),(784,4612109404625479065625),(794,1711436585125765173),(800,140754200363191),(807,309515538814235019913793347604),(810,562985691576197168),(820,1720571876545708094),(826,1751936540138848260),(827,1878051627853299732),(828,124521868339641412000743429),(829,1787965337157812228),(830,4612100396326377136148),(831,1823994134176776196),(832,1842008532686258180),(833,76171514145718916993065096),(834,124824616366432827151122451),(835,15385147558008749203476),(836,549700692219197857197966205078),(837,563005484933226532),(838,562996686222671901),(839,1751958533056086060),(840,3547445),(841,414379000178327572),(843,3318029),(844,1769972931565568044),(845,2515281262251981745013338680082460),(848,2398324455052759318560),(851,3449113),(853,3514649),(854,3547417),(855,3318043),(856,3350811),(857,4612140928723358785553),(858,3514653),(859,3547421),(861,3318049),(862,3350817),(864,3252517),(866,3350821),(868,3252519),(870,307041169708493860410606764060),(871,14942340130748496445506),(872,1783483730447679532),(873,23019143238),(874,1819512527466643500),(875,1842030525603495980),(876,1878068121400131634),(880,1107989974219931699),(881,1026919676791791668),(884,14056905428455328612372),(885,1860016886029533206),(887,3449143),(890,3547447),(891,1896082519909613618),(892,37783433291900095187034167),(893,56826646987983072070398316851113418756),(894,4381451135646080215947555405594678),(895,210014908719159),(901,3547457),(902,3252549),(903,3318109),(906,3023177),(907,3481929),(908,454911396623728662),(909,80273342496875),(910,12950091770787864870978),(911,14610298737421724516418),(912,92368775725188),(913,1026900988382969956),(914,954843394345042004),(915,864771401797632064),(916,1134987379439861884),(918,2941269),(919,4612100396326712680473),(921,1026920776303419446),(923,454911396824776726),(925,11363649242107861958661),(927,26297162157932335384018966),(929,119688268305299409180672066),(931,963850593599782998),(934,1580821747216007212),(935,819735405523927094),(937,684627416702812184),(939,3416421),(940,3449189),(941,3481957),(944,68726255222822),(946,3449191),(947,3481959),(950,307042076661112988414421516332),(952,810728206269186100),(956,3481969),(957,657604719426961424),(960,1860053722890649650),(961,55313964661118766353457176),(962,139104932921527),(963,1134992872366907445),(964,51177427936563469212387987540404125700),(965,8412530547011919970441),(966,136354073264332),(967,1950141655940522034),(969,25569361968),(970,1715926989540073554),(975,3137893),(976,55531176345622),(984,9445872513899271258316),(989,138554371571901),(990,9445872501803837989012),(994,981897982155816976),(998,548888),(1004,1121518367436087446),(1005,99516809379987),(1010,37783433354955438108090450),(1013,186922681524277),(1020,999917878961823879),(1025,549490837424848966),(1028,815235655193903188),(1030,9445872495206566863053),(1032,136903627784342),(1034,968374537145360519),(1035,3712099431377748415190913400602646),(1036,1657393389127606289),(1038,959366238378991749),(1039,15053034108739421585474),(1041,1121515068900688019),(1043,9445759892569350504464),(1045,9187437930889862357145),(1047,824258248953725061),(1048,563000535318634528),(1050,1031423831812808851),(1056,810733703222796349),(1061,68726255304769),(1067,7859263343234412232836),(1072,28253634647),(1076,15906668685),(1077,3468379745758382317590),(1082,8188051543),(1086,6752319063033396625460),(1091,562985691710455856),(1095,47834460373014),(1097,77380587377132908953485472),(1099,6493974569610130817105),(1100,1531279404348096532),(1101,103366241173637),(1102,135802303979684),(1104,136349240836228),(1106,633901773084789917900367741088),(1110,12544240880419607060505),(1115,1153027619761291424),(1119,107605171299158485925003268),(1123,14020088513048594620445),(1125,15385039467769401614361),(1127,188022797295698),(1128,626473226892776360596723966005),(1129,846776247090651269),(1130,210015110283326),(1131,1540282755446382614),(1133,114860497212369227316109380),(1134,14094852755069543628822),(1135,3023205),(1136,11363577188362718978073),(1137,11363577188362450542617),(1138,869294245831483545),(1139,3383639),(1140,188570942341128),(1141,3383607),(1142,18740379584583234373206036),(1143,3416445),(1144,30225580658762184805892100),(1145,10330568524683647590420),(1146,26297272838392927807021076),(1147,1396183508611162134),(1148,990910129817387168),(1149,122609238179892),(1150,968391031832969373),(1151,5192923331458787901656699959402644),(1152,1531274456680013844),(1153,3383679),(1154,3137917),(1155,954847243776589908),(1156,563017030879117392),(1157,11363464594523139842073),(1158,11363568183911840456729),(1159,141303955292224),(1160,1153060609405583580),(1161,138549270642752),(1162,118757524684936),(1163,972883632652992648),(1164,24025800774),(1165,8117540287063797440665),(1166,187472571678742),(1167,16644317248),(1169,3121473),(1170,1544781406935744532),(1171,3121461),(1172,27649507376),(1174,1026939476591943827),(1175,3416405),(1176,128105990357056),(1177,1391648023146627120),(1178,25636610142),(1179,3449173),(1180,25692699239113973116993556),(1181,1108004270019068054),(1182,14094852755069543784527),(1183,25636610110),(1184,1531292598890307652),(1185,1720442134173589559),(1186,1720443783441031223),(1187,3137857),(1188,562985691710357536),(1189,4612068869480053448724),(1191,689132662241525788),(1192,135802303979668),(1193,869296994543542434),(1194,626464157735272239870382416020),(1195,11363577185613537116185),(1196,25703579728),(1197,3791296842547986086240167315699566371089301508),(1198,1116976830227316788),(1199,999899734335553686),(1200,262470492037476332793191841836),(1201,140754200232151),(1202,9445872501803636400285),(1203,140754200232119),(1204,103366241001619),(1205,117110606307475),(1206,846776247359185044),(1207,9445872513898734166197),(1208,1153060609605738557),(1209,990910129817165977),(1210,855784545856987271),(1211,106115154387079),(1212,59848580340445931772117127),(1213,8458606640825314068308624958464037),(1214,140754200223957),(1215,9335025395928627650708),(1217,77380587377131808972079252),(1218,3416373),(1219,2793781),(1220,2924885),(1221,1607831801718931476),(1222,30528992889958886600376340),(1223,117110270566547),(1224,7748456756011550802067),(1225,307041169708493860410137002012),(1226,855784546259771542),(1227,3514709),(1228,1107991623487602838),(1229,810736453880905780),(1230,954851641956925504),(1231,963858841211682880),(1232,9076770979995400429718),(1233,127554691555464),(1234,1153060607593250925),(1235,7969700589106730533000),(1236,118761685827734),(1237,71637267518359673010102420),(1238,3383655),(1239,10330568541175852195848),(1240,116010759012502),(1241,9335052421375286984858),(1242,1107986124788383795),(1243,15384967400829514850324),(1244,68726255239216),(1245,1139548161389797533),(1246,1153060609405452476),(1247,84122774044758),(1248,968374537145335958),(1249,118208439959606),(1250,3121509),(1251,1391681012522254396),(1252,37783433282875301464145940),(1253,1445688469291941908),(1254,1396151622304153638),(1255,4612100385331260874784),(1256,7969714102104837128325),(1257,1603340847750471748),(1258,1387154318989631508),(1259,3449175),(1260,3137879),(1261,25636118587),(1262,3449161),(1263,3137847),(1264,4501428926438655279142),(1265,3813571724292565617875465987345625746172329988),(1266,15385147566807594008612),(1267,9298203974172413624516),(1268,210564866080828),(1269,11990861078954968186946),(1270,114861087508179586625536036),(1271,100617461989524),(1272,2793801),(1273,1441187618577842208),(1274,76473118411324070242320516),(1275,1612459095062143014),(1276,67073900716079),(1277,67102467358087024095707278),(1278,9076622342513583374484),(1279,262468981064678267941168398340),(1280,3514711),(1281,2810167),(1282,623987067697738084227491070076),(1283,1139511323186667653),(1284,1396151622304178214),(1285,208915598639164),(1286,1026926273861558336),(1287,9445602264932790042685),(1288,1026920778988101686),(1289,1540282755446382662),(1290,19647332235247982129446932),(1291,37783433354935644885319712),(1292,37783433354935644281241632),(1293,26297162157928486757777430),(1294,1711436586065338413),(1295,3514697),(1296,1153027619291414685),(1297,1531279404817883156),(1298,1531279404817883218),(1299,810733705034899477),(1300,3121493),(1301,4706086072895540145821421006397460),(1302,14020088513049064480837),(1303,103366375415972),(1305,1950092727203282982),(1306,1026919679476473908),(1307,8117414171977224265868),(1308,1031427681043259565),(1309,1116978479696093205),(1310,77380587534779238151790760),(1311,58035080926042198874169369),(1312,4612068869479717904404),(1313,37783433354950489835978772),(1314,114861087508179586625601596),(1315,869298644079460514),(1316,851279847053607069),(1317,7084401004151520624668),(1318,1445724207111176252),(1319,1477236208819634246),(1320,9224371956933029675165),(1321,2531609),(1322,15089828501747556081668),(1323,103366375415941),(1324,756695457309204614),(1325,99517749108884),(1326,11363577184513824161817),(1327,2695449),(1328,3136315826187538694152),(1329,1265547233580154912),(1330,9224227824150620029085),(1331,92368640614409),(1332,9335097462319832473764),(1334,210013029646387),(1335,2793753),(1336,2810165),(1337,27808430166941764950343700),(1339,1441220604597878829),(1340,19647258394216945212899348),(1341,14094699632680401018900),(1342,1261025489527668741),(1343,972894631594008597),(1344,1157564209166614592),(1345,1540278906014556182),(1346,10330415389651463372805),(1347,136904768676053),(1348,8117414157133615890579),(1349,62870636653085369849487502),(1350,15790975927630359339028),(1351,8449599696438547423365),(1352,1121531562716471449),(1353,136904768675993),(1354,7637848367305944383630),(1355,963854442091814998),(1356,999887088206897294),(1357,1711436586065633372),(1358,8191327264458348617881),(1359,1711436586065240109),(1360,8191075030989150511246),(1361,3726656681889508229128),(1362,76169411045732989051043988),(1363,227054990180374),(1364,68726725263408),(1365,140754200363161),(1366,1400652473018236948),(1367,1044961022799618212),(1368,136905708339353),(1369,8117540288163107889312),(1370,24698003504),(1371,24696717357),(1372,37782916814591228576940092),(1373,972895731307806868),(1374,11806479192864883712025),(1375,841874186793285181288087199826),(1376,1441240395807178812),(1377,1121500773102272665),(1378,563017029335293981),(1379,37783433282890147018801172),(1380,4612235505416387600413),(1381,1139532214645030940),(1382,6715317487940734992405),(1383,12544348967910376710164),(1384,12544348967910376710169),(1385,1126035162075381938),(1386,633901773896626827518304231602),(1387,77380587629359780008001717),(1388,17181909207),(1389,180324604715016),(1390,12544348966810663755796),(1391,51682415722544),(1392,68725785624624),(1393,68724174864422),(1394,140754200477909),(1395,136905708183745),(1396,1153027620231028896),(1397,187473511243814),(1398,16711868609),(1399,1607853794636169276),(1400,1108005919353659590),(1401,972895730301067411),(1402,1117010917370028164),(1403,3468402264857574031380),(1404,114855074157882070536986653),(1405,4612068869479717904409),(1406,1062975421308764229),(1407,102767107247278954608328724),(1408,47834259046422),(1409,12544240884268098887705),(1410,102767107193236858792738836),(1411,103366240018453),(1412,3984951637364395507720),(1413,180326282944580),(1414,12617949347),(1415,59380204961830),(1416,7785350250207089180806),(1417,972869339471618183),(1418,9076798001593164685478),(1419,7969808689242353901701),(1420,23958749232),(1421,77378373722804218773110941),(1422,180325746081860),(1423,210030746452030),(1424,1004404981955256466),(1425,309521885785468468857410125844),(1426,1535786853340037188),(1427,881490688558545369538071666756),(1428,1153040265822601311),(1429,74356059200793093166407842),(1430,968374536138596406),(1431,9445719372819370082461),(1432,1711436586065633340),(1433,1153060608667254963),(1434,972865490711134341),(1435,846776246755106969),(1436,1153027618351849617),(1437,1107986125592977431),(1438,138001327235220),(1439,841876607301413200737071677508),(1440,27808430103891370167140360),(1441,1108007568553975958),(1442,103366240837765),(1443,122060220833975),(1444,7969952822025031950489),(1445,563009333223882800),(1446,124807187701924),(1447,180324470497288),(1448,124806717800596),(1449,188022327025683),(1450,1067447680156934276),(1451,1153027618216861757),(1452,27918090278),(1453,24025686054),(1454,8191210148874247389329),(1455,14020088513048594579485),(1456,9298023808193663434908),(1457,1031423832416747653),(1458,1153043564894355537),(1459,1107986125795221654),(1460,76473819180408546650243222),(1461,38486128336904),(1462,24025800742),(1463,100616455241791),(1464,1720571882519052382),(1465,9187347844052095877277),(1466,9445602261084432236694),(1467,126037453485803870320500804),(1468,196819360079910),(1469,1139540462862303355),(1470,136903694753975),(1471,4612077878328240087065),(1472,1531305793096966229),(1473,1153027619291496610),(1474,1819512527936544812),(1475,1121500773102297223),(1476,53882378502182),(1477,475426707971995715189270085780),(1478,83572548050968),(1479,1139529467276443796),(1480,1139516821281816738),(1481,12544348966810663952413),(1482,7969952822021810364549),(1483,9113664467040757555333),(1484,106115154362518),(1485,1130533264211607716),(1486,1135032458745126981),(1487,14647012062339038109700),(1488,24696938544),(1489,3023129),(1490,118209647976595),(1491,1116998822943662096),(1492,1396149973036507155),(1493,1117010918041362486),(1494,1531305792627163204),(1495,8117540287063797440669),(1496,4612140919377509883912),(1497,8117540287063797440645),(1498,9150557956290641444996),(1499,981897982156210240),(1500,1720545485649223727),(1501,24698003536),(1502,53199119357155448965939336),(1503,53199119357155448965890183),(1504,30528992813381748808515604),(1505,3137817),(1506,1603350193599430724),(1507,633900261706276086064218374296),(1508,208924121587772),(1509,208915598712892),(1510,1711436584052072507),(1511,1711436584052023325),(1512,136353871487108),(1513,210014908588079),(1515,195720251220004),(1516,1396146124343336982),(1517,114861087508179586625798212),(1518,196819359768623),(1521,195720318328900),(1523,881518489092744674541752844316),(1524,77380587498732848476881044),(1525,990910129817288852),(1527,1026940575633997924),(1529,9076766462650871070886),(1530,972895727079120967),(1531,195720251220036),(1532,25636094011),(1533,981902380337037398),(1535,74961592143371466979074180),(1536,15385147574503235821645),(1537,19647332235236435579551764),(1538,1715930838434857028),(1539,28412966877236173258014740),(1540,13208868674655000641574),(1541,8412688192243149996164),(1542,9187509969790390550692),(1543,8412562074958963245224),(1544,2941239),(1545,1616826354777866278),(1546,1121517267924459668),(1547,20871626814),(1548,229255355867204),(1549,959366236432547868),(1550,869294244891959444),(1551,4612140929824011616278),(1552,106115020120092),(1553,2398346975800010866710),(1554,7859209291242790887558),(1555,3394592769463074103316),(1556,27716960318),(1557,7674638264415596716172),(1558,1603350193599430733),(1559,655427),(1560,130307430326404),(1561,2695489),(1562,421967748591690496340042742049644080152580),(1563,196819158704207),(1564,7084310912915574169664),(1565,1117012568382750917),(1567,24026341446),(1568,14020088513050138124341),(1569,138555311210687),(1570,981902380739747991),(1571,140754200223897),(1572,100616454529047),(1574,68726725247056),(1575,1724945734069534770),(1576,139104933036248),(1577,1724947384947744828),(1578,24025980966),(1579,65288193117387850813456530),(1580,139104932790455),(1581,139104932520089),(1582,1261025489527685137),(1583,524940984517692547101650657412),(1584,423386199232094263),(1585,309517654545131344501353709588),(1586,14021128846212858413116),(1587,47831977173000),(1588,135254360342681),(1589,1044961020786016365),(1590,74357129233564152391721113),(1591,7969808679346279424133),(1592,1139547611432943809),(1593,37782326446705681365180436),(1594,7969961814377993674887),(1595,74356907868128918732193926),(1596,24025776215),(1597,118757524643975),(1598,24025776207),(1599,6678478043542895771780),(1600,7969961801733609947271),(1601,756687760325156996),(1602,972865490711117959),(1603,972895727750684820),(1604,8191223664071712964761),(1605,1139516821281767452),(1606,990912328840544404),(1607,756691059329900678),(1608,1121496924476006553),(1609,100616589467780),(1610,9076770979996407218326),(1611,815243902068105350),(1612,9076653868811560534184),(1613,454910297111822356),(1614,74355948493304303493226628),(1615,441404446367858710),(1616,195721459179588),(1617,188572821405734),(1618,67077457821776),(1619,47831977238545),(1620,120960709206164),(1621,180324470562833),(1622,97318054715526),(1623,226504764604424),(1624,391857152744144904),(1625,1153060608667197628),(1626,24093081662),(1627,32644723813297375276466196),(1628,3984951637365402255380),(1629,1031423832416821381),(1630,107606942218116409841975316),(1631,195720318328868),(1632,12617964804669589348377),(1633,1387141674270367764),(1634,9187478468785409106080),(1635,990910679573217413),(1636,37782068102216657152483353),(1637,1121518367771467929),(1638,7969754636151019479173),(1639,74357129229057803716575366),(1640,26297272838392927807053849),(1641,562986791423369269),(1642,1396151622304153622),(1643,9335178538107838931125),(1644,1535760461839351828),(1645,990909030104211609),(1646,999920078052524177),(1647,1031427680908943508),(1648,1139529467276443844),(1649,918830541721149572),(1650,180329101443140),(1651,11363577191111095369757),(1652,24025800791),(1653,9335178530960543547549),(1654,1544768760739938326),(1655,9445732883617715323025),(1656,140750441922748),(1657,8376897639520703226958786641149956),(1658,77378373745318368619266201),(1659,1121502420356219028),(1660,1324087980348203017),(1661,210030746648614),(1662,188022327492630),(1663,6235720156976914792593),(1664,1139547609218302100),(1665,999917878492373149),(1666,19647332235249081641074710),(1667,195719848419405),(1668,136905708208321),(1669,136904768684225),(1670,136904768495769),(1671,623979815102177205570130706585),(1672,549474892828344352),(1673,4501298322049796907033),(1674,959366238378950809),(1675,1396151622304178198),(1676,999917878962151559),(1677,6235720159176139391109),(1678,1121518367436087431),(1679,136904768684247),(1680,136905708339415),(1681,9445732885817342533785),(1682,486444291670540356),(1683,1153043565163249821),(1684,15385147574503101579341),(1685,1535741218305245192),(1686,2932803),(1687,1044931881915711525),(1688,74357129229057803783684231),(1689,7121289985950399873177),(1690,11363757328498918924308),(1691,1130525566757953671),(1692,15385134050509878386741),(1693,11806208975238779346969),(1694,761196308224704647),(1695,11437373174605322559513),(1696,990910679572709523),(1697,1139548159443738805),(1698,25692699239116721896177684),(1699,1544767661094092820),(1700,7969961813278951940243),(1701,1153042465383121049),(1702,24696594449),(1703,74357129233564152391909510),(1704,1108005919353659542),(1705,9076798003793396162710),(1706,136904768684215),(1707,99141362941285405909631044),(1708,972863841443692692),(1709,1153058410315030681),(1710,881490688558824548731148017732),(1711,126035018141776923609833493),(1712,118757524684948),(1713,959372833770864776),(1714,707149264204234888),(1715,1031424932129874068),(1716,84628017489329076144701465),(1717,981901280825409620),(1718,1139548160517439645),(1719,7822126636516986896468),(1720,1031427681311695017),(1721,139102651064516),(1722,262470492037476332793527459884),(1723,1153058410315186389),(1724,14021002745424701399110),(1725,1121522215793647785),(1726,981897982155882520),(1727,999917878961578119),(1728,119989097627488584571437060),(1729,4612235513113439019090),(1730,792726454291046533),(1731,999917328065290393),(1732,911161349304202118524245213250),(1733,14020088513049064382509),(1734,196269134504018),(1735,59152795997940253360276976861945643044),(1736,25636331607),(1737,9334921795542260662432),(1738,118757524668552),(1739,1603336999258464292),(1740,1031423832416788613),(1741,999883789739106446),(1743,100617059377302),(1744,5131922579947303091869184766943368),(1745,91815060086806),(1746,139104932782233),(1747,116010624778388),(1748,262472003526792244406432153644),(1749,999917878961954963),(1750,999917878962077849),(1751,210015110045751),(1752,130306356584580),(1753,25637412986),(1754,119860794368133),(1755,9445872513898734256301),(1756,119311306506264),(1757,1031430430090764457),(1758,9150292209824074612868),(1760,484580037223544979833145699940831188074540),(1761,1116979029519540358),(1762,12876304794493026664514),(1763,262463237744553761983627837444),(1764,210469454010749894714980565017),(1765,6494015113553259995281),(1766,792726454156722215),(1767,24026341477),(1768,1724914395572043808),(1769,1319590975911280644),(1770,7969754636150751019153),(1771,32038674285319895036256262),(1772,210012560023614),(1773,139104933036247),(1774,1315106070867517444),(1775,28412966877248818111520788),(1776,28412966877248818111553561),(1777,262470492037476332790507159556),(1778,954848886466486293),(1779,562997787881807901),(1780,8744747577974843482260),(1781,262471399174598936929398964252),(1782,8191327264457878585478),(1783,6247229765882061438279230744051718),(1784,262470492295739758674184388614),(1785,8117526774614708363397),(1786,11437373172956055117849),(1787,196819158556719),(1788,1540278906819624967),(1789,1012738318503120915942388940804),(1790,972865490711109768),(1791,1950072384023330824),(1792,122115601570979255301972012),(1793,9187478466586318905550),(1794,2535571103424878000936832075251758),(1795,24025686067),(1796,990910679707459717),(1797,1531279404482338836),(1798,2150158273491163044394182490865668),(1799,959372833770766469),(1800,1032565307809771293662220296258),(1801,14647034586385428398084),(1802,7969952794534355206277),(1803,1139529467410686085),(1804,74357129233564150579642518),(1805,24025981015),(1806,210014908719151),(1807,1603336999258267693),(1808,13245145088279206862868),(1809,11363649248705133256724),(1810,15089914069593136472110),(1811,100616455266367),(1812,8117414157133615939717),(1813,12544240881519320014873),(1814,13826056359),(1815,8707894634869595381927),(1816,7305698876042572267655),(1817,1139516820744962208),(1818,9076667379610442629270),(1819,2150165700526935801809428260470790),(1820,56494339979131811446129343967487238150),(1821,1139516820744962201),(1823,139103052849180),(1824,135252682399907),(1825,12839492373888685932572),(1826,262471398990104467994314973190),(1827,869299194304921649),(1828,981897982156111924),(1829,104465886945415),(1830,122105418783589787358388268),(1831,9445602264933125587101),(1833,144295509921707964494397551318739487744020),(1834,477902285560816616055990624411),(1835,1878056575655624724),(1836,119860593524904),(1837,202315508850757),(1838,77378373722800370482413725),(1839,8560320667433760235559),(1840,549711271537550547573542109319),(1841,6715425574331791884309),(1842,14020088505352482988085),(1843,12617964804666367746055),(1844,1387176309222187044),(1845,435612606965043340591911241923478046261254),(1846,14905446628856040955950),(1847,756690507694350397),(1848,454911396623466518),(1849,1540278906819895303),(1850,12148039828),(1851,195719848296484),(1852,8412526029114077519893),(1853,7969754636150751002769),(1854,22884950103),(1855,92369782513692),(1856,1603350193599184932),(1857,344402312522002174164126464620489035808901),(1858,6494042131851214160008),(1859,10773348934746531733508),(1860,783720904035377307),(1861,626464157218677832465591206033),(1862,88520954216476),(1863,1031427681043259561),(1865,4462608015089444818718515140993172),(1866,6678405983748827086872),(1867,2028411816040262799992341643018246),(1868,17614319690375003757757909580850020358),(1869,1477227411719389189),(1870,8296352305177677295944628969873429),(1871,9445872497404247711892),(1876,1139516820879122594),(1878,869299743322611874),(1879,9445602262733498425506),(1880,9445872482560572203170),(1881,77380587377125211902312601),(1882,1139516819939541145),(1883,6494042136800291659911),(1884,15089819494548301324294),(1885,1012737713966424133435226529798),(1887,56494339979131811446129343966883233798),(1888,32039855016569794759639046),(1889,6896281735733863701920082846433286),(1890,1477231810236170308),(1891,67103500276666613709832339),(1892,824253300950188185),(1894,84122706968597),(1895,11363685274753373192237),(1896,122115602804986445734354997),(1897,115464222238879153125818415),(1898,77380587377136757579727008),(1899,2535563671855448907461402336337926),(1900,56494725384528362084999568864028565510),(1901,423386199232118792),(1902,2150170653798582344832527269773318),(1903,24026341483),(1904,7121294490099581730973),(1905,1121484278414360724),(1906,70427898747191049426509972),(1908,118759537975444),(1911,9076622342513583399060),(1913,136351724003460),(1916,91815060062230),(1918,1121482629146919060),(1919,1121531562515169449),(1920,28723593278),(1921,549486988798443542),(1922,228703116754952),(1923,9187302791561939550332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695955,get4 s2695955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc43a8e110f45 0x6c77e87d314aa 0xbdc42a81b70ee2 0xccc1ce861d0672) (w 0x6fc4318093102e 0x203c1e941b78c62 0x1dc285817287a7 0x205e08281e30ee2)) (q (w 0xb1c2dc89b910b9 0xb401c8d8504c6 0x236440b811c91b3 0x12f41e98865036e) (w 0x187419c82f70c22 0xccc1ce81bf10c6 0x2bac58240938126 0x394c43a41b790ba))) (q (q (w 0x16e4315850b0fa6 0x564253841b036e 0x8ec431861d10aa 0xf4e0df8da30c62) (w 0x8ec0db85b90f09 0x5641e9886510c6 0x28aa049c1bf0126 0x6de2d985f70b12)) (q (w 0x2c141e9c72d1231 0x19042dc841b10ba 0x129c4a588650cd6 0x218c0ac80930fe2) (w 0x203c5b94093837e 0x16e451a481790a6 0x18c452186710c82 0x131246cc4a70a4e)))) (q (q (q (w 0x217437189219cfa 0x219433686410b72 0x214c43184a711b2 0x218c04988170fe2) (w 0x2cc2049c159037e 0x1f1c40c815989ea 0x8ec73841bf85aa 0xd5452481bf04ba)) (q (w 0x228411588d300fa 0x48441981330272 0x13d63218672837f 0x127c40bc06f0f8d) (w 0x151c24a878d1546 0x16042c2851b0a72 0x1434310854f09ea 0x12f40f481bf0fce))) (q (q (w 0xefc31884a709b2 0x149c3ca8a0a837f 0x3a7426244f586d6 0x1bcc4978e111402) (w 0x228246cc4a70dda 0x360a495c1330272 0x2606402894d8a4e 0xc4c10d80d51319)) (q (w 0x6fc4024a2b8622 0x6fe43b84a709ea 0xe14469896d08e9 0xb6402f825c88eb) (w 0x3a042a7821b00b2 0x14c473875b11ae 0x13140a9872b0e62 0x24ac23a80d5018e))))) (q (q (q (q (w 0x20cc253838511a6 0xffc4c0812109b2 0x222448f8631094e 0x2ec202cc093037e) (w 0x7ac0b587c700ce 0x14e43c64153820e 0x160428d8ab8837f 0x129c1aa86730ba2)) (q (w 0x17fc51583bf0c86 0x153c46c832305c6 0x1f9c286812b0c42 0x136425e83ff02a6) (w 0xf9c0f483a5094e 0x16602c809310ee 0x129c02c84f51009 0x54e4738cfc80b3))) (q (q (w 0xffc469c91d0989 0x28c606a896d894e 0x4ac41981e708ea 0x79c23a81070fce) (w 0x222404988771066 0x129c318898100b2 0x127c250878c80b3 0x28d638b8ce49303)) (q (w 0x129c2628a6f11e5 0x29ae6518cc091e7 0x28aa164c2c90799 0x1bd419182e30bfe) (w 0x255406a84c50e6a 0xe941c984a707fe 0x25b2515c1d5119a 0x146c5158805031a)))) (q (q (q (w 0x29be20286cc92db 0x377c47985510aa6 0x11dc3f3895501aa 0x23340c5839303d2) (w 0x38e42624a758a36 0x239c241892f1ce6 0x2a8e25387010e06 0x163c2dd8d2f0e6d)) (q (w 0xb1c16787c700fe 0xe9455183cc960b 0x20141aa8b051547 0x1de46a64b0587fe) (w 0x644262873117ab 0x147c25382cf1546 0xc64115892a8323 0x6443e38a3103d6))) (q (q (w 0x201428f83ff160a 0xbb470983269463 0x1a8c38f88eb074a 0x23cc0ad8481080e) (w 0x28ec3f38cd11bc2 0x2014292851f1462 0x99a4b6c96d14ea 0xdfc18782d50b76)) (q (w 0xa5c2b589fa9463 0x338c4fd429785aa 0x2f405a85690942 0x228404d8a31052e) (w 0x7ac48a80fb0216 0x7bc23b883300fe 0x1f1c0ed8190852f 0x11dc40283ff052e)))))) (q (q (q (q (q (w 0x48409587e703de 0x21dc1f3851b12da 0x6461df88cd0b1e 0x2476253891d1449) (w 0x228223bc54908ed 0x25b607d810b1cc2 0xefc14b8d4d0f8d 0x1f1c0338b4e852f)) (q (w 0x157c4b681eb02d6 0xa5c29b85450f1a 0x1de448e812108ee 0xffc51287310e2e) (w 0x23342c784a703de 0x76453942978322 0x11de3f388051476 0x28ac4aa80d514e5))) (q (q (w 0x11dc2a4839303d2 0x64414b87e70256 0x6464668877094e 0xd541c98a3b1805) (w 0xb3c3e342978fce 0x20cc48f8d9292ab 0x35444c4a2b9112 0x23340c88a2a9463)) (q (w 0xcaa02cc09300b2 0x10ba0c8c4a7074a 0x24bc355832b9402 0x21da515c6ed0de6) (w 0x3543494a758322 0x5ac03e88a09547 0x252c4024b059a7a 0x20d458280d5020e)))) (q (q (q (w 0x48409587e703de 0x230443b84a714ea 0x11d253ac0590126 0x39cc71c4b4f820e) (w 0x1e443cb88e7126e 0x337c1aa8a0b1482 0x15445518527094e 0x201429386f90aa6)) (q (w 0x20cc1028631169e 0x2a8e03a8bbe8df3 0x2d3e2418417195d 0xe141ed839d0659) (w 0x23046dd89530402 0xbcc0bc432d9066 0xc645a683110b56 0x290c32685cf06aa))) (q (q (w 0x265c3cd8631097a 0x201451d852715ba 0x230411684a7065a 0x24c43b83e70df2) (w 0x29d444480591182 0x97411d8b5a82f3 0x22843958077135a 0x20d4582810b157e)) (q (w 0x48409587e703da 0x22246dd895302f2 0x20cc43b84a714ea 0x164460822d0126) (w 0xe94515832282f3 0x18443f38d431112 0xc4406a810705c6 0xcb62a483930632))))) (q (q (q (q (w 0x28043b387a9163d 0x129c67e841b0e7a 0x38ea37cc877074a 0x1be44448dbb12a6) (w 0x1be646688c11066 0xa5c19182e30621 0x20140ec8a2b074a 0xa0214bca3b0fce)) (q (w 0x46c2f18d85057a 0xf7430882f30cb2 0x19bc4a983190622 0xa5c44483871b76) (w 0x21dc25e832d0df2 0x2334460822d1066 0xcb61c98b36852f 0x10a237cc5e30501))) (q (q (w 0x28c7188da1152a 0x74253ac37f048a 0x28c12e8a95856e 0x178c2b58281048a) (w 0x1e3259bc65d0cb6 0x14dc2a2856512da 0x35c41888611166e 0x228403b891514ea)) (q (w 0x20cc0f78b050216 0x1596116832d106a 0x15924b6ca690501 0x4ac3f384d90242) (w 0x23040bc88cd052e 0x166049887700b2 0x25b20bcc2051b25 0xad41bf8d71169a)))) (q (q (q (w 0x300a133c26304ce 0x1d3a14bc1d9074a 0x3bf469e85658266 0x19324b6c1ef020e) (w 0x33344b647958f2a 0x18a24b6c50b03de 0x1e543388355113a 0x1fcc27a852710ce)) (q (w 0x18c428584a712da 0x3bf4090873689eb 0x1a2a534c21b020e 0x29a43f98a758a4e) (w 0x13d643c84f50436 0x114c3e283ff1761 0x113422387290e4e 0xe14179806700fe))) (q (q (w 0xc6418a8175190a 0x7ec0838ccd1cea 0x1f400c47c58a16 0xc540ba8c8505e6) (w 0x1dc09c8914966f 0x3ec08580191763 0x18c44a681ef166e 0x9d24a6c50b094e)) (q (w 0x28946c187310bee 0x2ec439442758ba2 0x391259bc0fb0216 0x28942628e731bb2) (w 0x1d9c4978a010f4e 0x106c48c87630ed2 0x182c314890f074a 0x2e744038b37062a))))))) (q (q (q (q (q (q (w 0x163c25387c5129a 0x4cc00c47c58a16 0x25360f7816f190a 0x253474080d51315) (w 0x129c28583ff14ea 0x7bc69e8a04929b 0x29a44a68b371317 0x13d43e2821b0456)) (q (w 0x16404983e70a16 0x1f403b872889eb 0xbcc0c887268f8b 0x253618c8315070a) (w 0x2532502c1330e45 0x4840838a05045a 0x7ec77e8c85199a 0x17a24a6c1070a16))) (q (q (w 0x25344b64a6988de 0x253627a80590126 0x16a42d382a114d1 0x8b42dc8cdf16a2) (w 0x8ec20d81b692db 0x1cac03b89ad04c6 0x3540858add0e9e 0x8b441a852712da)) (q (w 0x129c43887f30b72 0x1e44481893e836f 0x193453ac3a514d3 0x18a433886311106) (w 0x182c3ff85270a16 0xc6418a896d06aa 0x2efe5d88722966f 0x181c2d48db10b4d)))) (q (q (q (w 0x142c5df85b91562 0x2cdc07d810b097a 0x16427a894d036e 0x28140b741b78126) (w 0x3ec5df494d9a7a 0x8ac28581ef129a 0x13d402c81b7045a 0x2ac43038682836f)) (q (w 0x230c41a87c50b72 0x6de02c84f5036e 0x182c27ac50b18a1 0xf4c2624b37862a) (w 0x129c399892087a7 0x195c2358d4a977f 0xffc4904bdf8f62 0x2f9606a8be1894e))) (q (q (w 0x1c2c3bf4bed966e 0x76c6a683cd17e3 0x3adc16382d50f86 0x220c1aa837f074a) (w 0x19ac27a817908e6 0x1c8c19687ff1052 0x21c459b80fb0216 0x262459f417997da)) (q (w 0x74079432d964e 0x284c21c8a251616 0x1d744738a1f132e 0x1664096812f0eaa) (w 0x162c20d8c9b0e6e 0x6da079c3ff094e 0x2de2593c05909ea 0x3b43aa89ad009a))))) (q (q (q (q (w 0x162c64d87370b32 0xffc1f384a70fe6 0x55404983e701e6 0xdfc15383930436) (w 0x2c9c10981b712a2 0x24c02c81b702f2 0x3542538c9a809b 0x6dc0bc821b009a)) (q (w 0x3532026c09300b2 0x2a9c3e18b278ee6 0x5c40ba81210406 0x19ac285862d04b2) (w 0x25441c388830836 0xc3c3358472966f 0x5e402684f5166e 0x1360db80590126))) (q (q (w 0x5e611689a304cd 0x1f403b83f713e9 0x16e4116883502f2 0x6dc02c84bd009a) (w 0x2db418e893e809b 0x21e4425886682f3 0x33043f441b78836 0x1da436c8a010c62)) (q (w 0x99e2c589190ec6 0xc3e18a82e30836 0x2efc5668385036d 0x2f942538319061e) (w 0x220a0dbc04d0126 0x220a187c6711b5e 0x24fc1ce83a51c9e 0x2b443ff81e9061e)))) (q (q (q (w 0x1ce4500892f0f52 0x230c3f0841b1982 0x24c25381b710e2 0x307a0dbc04d00b2) (w 0x1d6c632430f8256 0x13144cb879b0e62 0x4a46fc49a387fe 0x265c22184c51d72)) (q (w 0x1d543ae88e70906 0x1a2c2cd85230a3a 0x129c43c87d51422 0x110a4fac3ff07ce) (w 0x120c4cb8e731d76 0x1d74291851d11ce 0x3cc740868b0eaa 0x17c2079c3ff094e))) (q (q (w 0xf9c079468b97a6 0x4ac39b40f38126 0x24c4fa80f30fd2 0x3ce0db821b009a) (w 0x3c0a4fac6ed0645 0x7a423a8883074a 0x129c06a80e50ffe 0x1d0223ac6310256)) (q (w 0x5ec0624b379bfe 0x24fc6f885ff0752 0x1ea426286b118f2 0x8fc4978e110ece) (w 0x2804293851d0aa6 0x223c3a087390e7a 0x11d467e8c2710ea 0x1f8409584a70c62)))))) (q (q (q (q (q (w 0xf9c07988711186 0x6dc109804d0126 0x2b341c9832c818b 0x129c335892101aa) (w 0x376471b40f387fe 0x28043d38a251ce6 0x1d8c3b48767125e 0x106c25383a51232)) (q (w 0xe4c3eb87cb01ba 0x129c06a832d070e 0x24841f3866b07fe 0x16402683ff094e) (w 0x2ccc18a41b78126 0x13142ca80d50b9e 0x86c28d892f0eae 0x330439b891d0e72))) (q (q (w 0x162c20d81b70256 0xffc02c84a70cd6 0x13402c809301e6 0xe4c59e40f3818a) (w 0xa142f841b79376 0x3940db87fe865b 0xd5414b447581aa 0x335c32d87ff1106)) (q (w 0x57214bc66b1376 0x36442a98d890866 0x190c14b862f10ea 0x1cf43bc87410d5a) (w 0x4ac67e8a010f52 0x309c262851b08c2 0x4ac67e8739125e 0x21c43f08475094e)))) (q (q (q (w 0x24c1f380c501e6 0x36c2062c04d00b2 0x3ce2d485a70076 0xe943b387a7127d) (w 0x1f543f487d718f2 0x13145a98df0852f 0x1d3c4978a010082 0x32ec07f87630ed2)) (q (w 0x1fcc63c85530aa2 0x21e43188a4110ea 0x11d606a83e7094e 0x2b36131806702b9) (w 0x1ab43b385b30476 0x4ac66087410e7a 0x129c14b841b08ea 0xd5433880d5045a))) (q (q (w 0x18542c48b4d0c4e 0x16e44b680f30c0e 0xc5214bc4bd045a 0x11d6303860b01e6) (w 0x11d4313866b052d 0x12f406285b9045a 0x13602680590126 0x166212823f0e7d)) (q (w 0x18e41758c4f17f1 0xa5e1668da8818b 0xa024b6cc1116d9 0xc4c18c82f1044e) (w 0xb6c5514b339492 0x1146228815e9547 0x381259ec23d0b61 0x80c3da4bed8bae))))) (q (q (q (q (w 0x19c06a849d02ea 0x162c5848cb70b96 0x1b8c42e84a70836 0x21742e888630a16) (w 0x307e11d8b7897fb 0x2ff60268bfd0fa5 0x30f620d88e919f9 0x312e29c8547002d)) (q (w 0x2194049830f10a1 0x1b8c5fe804d094e 0xc3e026886510ba 0x37c44978bad02dd) (w 0x7bc090812d025e 0x3c0c2a985510f46 0x18c41d28803127e 0x142c68688530836))) (q (q (w 0xf9c3e985b9094e 0xc3c432809310a2 0x3842187c04d10c6 0x16403687390d02) (w 0x4ac2538c3d19fa 0xe9431088d905da 0x134049885107ce 0x37c437a8ba891b3)) (q (w 0x129c67e80590e82 0x154c2a888d90256 0x21941f383a50c42 0x1340498851061e) (w 0x2eb61638ca691b3 0x1fc459c8a210f6a 0x33f439c892f15a2 0x129c46c88530ce2)))) (q (q (q (w 0x4ac4318865101e 0x24c0268851061e 0x236659284c0861f 0x246428d872d0981) (w 0x16e45ef885d0dc6 0x142c27a862d0c0a 0x2c96335841b094e 0x1e8625387a110b9)) (q (w 0x7fc2f088fb0b05 0x289c24a87b50cae 0x131421a806f0a36 0x218c3358c3d0982) (w 0x1c5c39c892f0256 0x106c3e98cc10e7a 0x26bc6f848fb894e 0x17bc6c88433092e))) (q (q (w 0x16942e7888f047e 0x181c47d812b07f2 0x1e842dc86270c0a 0x280435687790f52) (w 0x4ac66087410e7a 0x19ac20d8b250fa6 0x24c42883e7094e 0x1360268863061e)) (q (w 0x34aa049cd5d0981 0x9d2187c4c5003e 0x298c0af443387fe 0xf3a2d2c06f059e) (w 0x107447447a18596 0x7742d248e99ce6 0x23ee2a48d268b4b 0x28043b387a90cd1)))))))) (q (q (q (q (q (q (q (w 0x10842a984e10e7a 0x26be1008e5c8cd3 0x16e411684750c4d 0x6fe2a381be97fb) (w 0xc8a46cc3ff11b1 0x1bd43b38c3d9c0e 0x313e67e87410e7a 0x19641ef85e30761)) (q (w 0x328e0fa8eb118cb 0x1cdc39c892f12f5 0x162c1ff84a719fa 0x131418085988e6f) (w 0xc0649787570db2 0x67c2ccc21f1271 0x148c3a184430cf6 0x2764509497b8a3a))) (q (q (w 0x27662a98417128a 0x129c096812f12f6 0xe9c769497b87fe 0x388c10f87891427) (w 0x1e8c39a8691061a 0x32be26289b70e06 0x1dd4272847d12b5 0x1d743ab88e7132e)) (q (w 0x165406f80f10eaa 0x148c39b85f7196e 0x174425383ff1572 0x1f1c06a8cfe92b7) (w 0x7ec1ff8819098a 0x1de43cb8937094e 0xefc3394ab98f32 0x5bc090895a99a3)))) (q (q (q (w 0x1f34285804d03de 0x335e026836502aa 0x138266fc2cb0be1 0x1e246d489610846) (w 0x108e18382e719be 0x1e5c49b8a3119ad 0x1341b284a71662 0x1a40ae4a318c62)) (q (w 0x32bc352812919af 0x338e25383ff1196 0x25ec060841d0085 0x129c1ff895b0f2a) (w 0x1e5c49b87eb13ba 0x10e1b28b3101d6 0x101c2114cff809a 0x2c8c2628e230a3a))) (q (q (w 0x1de43f58cff1486 0x1e6434888e7126e 0x2cc43ce87910f2e 0x1342e88365094e) (w 0x10a693c63119ff 0x108a021c04d0c62 0x1ba4711851d043e 0x1de4021867d1646)) (q (w 0x1e443cc869111ce 0x129c3188b310f3a 0x17441f3804d06ca 0x33347838efc8087) (w 0x354077880703f6 0x388467444238a16 0x1ba643c842307fe 0x262e0f7820b1315))))) (q (q (q (q (w 0xc1c591cc290dbd 0xe944c580d51a57 0x1ba628586e905ca 0x1b9c4cb8b9d0989) (w 0x129c2118d2f860e 0x101c1668dc68847 0x13141e4804b0552 0x1c0c4e6832305da)) (q (w 0x1b9c4c288eb132e 0x262c06a83070dbe 0x18e42118879074a 0x13425386e90bf6) (w 0x1f12211c50b1146 0x142c0b98efd01f2 0x4e409846e983f6 0x1e1c0fd8ccd0dd2))) (q (q (w 0x4c6026850b0846 0x13407588a319c5 0x108c2fd8d2e8847 0x1fa402680eb094e) (w 0x108e6688d270262 0x13144c685f50e55 0x19ec66f86d08beb 0x1de4184873b0b22)) (q (w 0x1cd439885ff0d22 0x13142fa81250252 0x228c2538b9d0e6e 0x349c09887e901d6) (w 0x108c1ab836119a2 0xb2c2184591809a 0x1de44b0815d09ca 0x174c35688e70906)))) (q (q (q (w 0x32dc39a872b0e62 0x228c2538b9d098a 0x154c2108c9e8863 0x1340758430939b) (w 0x18dc2fb81310fd2 0x34be52a84428863 0x1cac10f85d30906 0x2e742628bc1196e)) (q (w 0x10c407588a3094e 0x16442fd85f70c6e 0x1fa4211836106ae 0x1346688d270262) (w 0x321409a87228263 0x142c0fd8ccd1dfa 0x3540778e790ffe 0x1dc391442385fa))) (q (q (w 0x253409d80f9122a 0x1ffc28581fb199a 0x3102218c4a71296 0xe842a988ef17da) (w 0x3c0c43a8739074e 0x22542c8c63119fa 0x258434888e09297 0x19a414182cb0f56)) (q (w 0xe741dc8887127e 0x14742918365094e 0x14744a5494d8e5e 0x108c21887e10e5e) (w 0x1c8a6a1c4a7009a 0x1d0c17b867b0036 0x25342a983371c96 0x18c4414889510ea)))))) (q (q (q (q (q (w 0x494094804d0e5e 0x10c43f08d430242 0x6e026861d0846 0x34f42858ccd1409) (w 0x7a406a8e791dfa 0xe9456287ff1a56 0xbf400d887105ca 0x6e318804d06ca)) (q (w 0x25360958a2b1be9 0x6c4614ac5874a 0x2c1200dccd10262 0x31aa098c8330562) (w 0x23bc2df8c4107f2 0x1a441268c6b86ca 0x3ac1b287410e72 0x350e5008cfc849b))) (q (q (w 0x129c6a5c3230de6 0xac26aec3a505ca 0x5bc58285710ad6 0x1f9c158c1e91066) (w 0x39aa582c0d501d6 0x37c26b8c70b0d22 0x1e7476c8a0b0a3a 0x4b44ec8d710e6a)) (q (w 0x129c1d28d5d025e 0x67a6aec2e506ca 0x1d9c500830704aa 0x1bc437989851c22) (w 0xe94191886b0dda 0x10ba12ac2e506ca 0x1b9c47386ab132e 0x360e471842f8dbe)))) (q (q (q (w 0x364e43a85510b21 0x367609086310f9a 0x484318824d19f9 0x368602685b9094e) (w 0x9361f5824d09c9 0x1342538da11b39 0x11bc6f485e887d7 0x367607985a90b4e)) (q (w 0x173c2628a291881 0x36862d485a707f2 0x7c4db86a502b9 0x18c46c94da3804e) (w 0x368e6d18de29b27 0x364e02684a71b25 0x129c6c9824d0f99 0x93631885b9009a))) (q (q (w 0x30043d386cf1da1 0x16d43b1876711de 0x154c2a880c10096 0x134075841b10ea) (w 0x1e92060c6310636 0x3684331858910c2 0x1a241418229170a 0x21d42a986cf12be)) (q (w 0x16e425387cf0f96 0x218602686311592 0x185419b839d0cc5 0x129c6358da10f46) (w 0xee40d146158c62 0x185410982290347 0x2184026861d0b72 0x30433e85230a3a))))) (q (q (q (q (w 0x34b2060c04d06ca 0x1f341f485bf0ec6 0x93402683650182 0x35542bd856b0a16) (w 0x41437e40c18b72 0x1fcc77e81fb01f2 0x18c41f38d5d1592 0x9362c7804d0a16)) (q (w 0x14741f384a70b21 0x1b478245918e5e 0x1d0c6f8867b0b7e 0xd9420d88750aa6) (w 0x4a4397851d0c62 0x1f542c88615824a 0xf9c026858f1aba 0x35c43d586628b23))) (q (q (w 0xb941d2812f025a 0x164233ec63106ca 0x4ac6c1424d849a 0x30412646fd81d6) (w 0x306668801b07d6 0x2a9c11d86a31599 0x1ca4117841b111e 0x1fa407581450296)) (q (w 0x4842dc8d550a16 0x4cc6668728849b 0xfae0f4850b0272 0xfac3f480eb1455) (w 0x1bb44c28ce7100e 0x21e417283a50646 0x9360268121049a 0x4bc0968d911d7d)))) (q (q (q (w 0x1b9c6278903132e 0x3bc67386690dbe 0x21e440382e5074a 0x129c2858d550dd2) (w 0x218645185b9009a 0x31e41ce85f71e05 0x1cf411d87670666 0x2b362538cfd111e)) (q (w 0x31e4036849919e5 0x1d8c3958439086a 0x37c42df84c50e26 0x3ac25385530aa2) (w 0x17ec6a34c6b8836 0x129c635887509c2 0x375a635c41b01d6 0x16d43318d47874e))) (q (q (w 0x131439589ad1206 0x21d42a985511be2 0x13826b8c41b094e 0x24bc50084c51dba) (w 0x18dc63c87630ed2 0xd841ab8d710bee 0x2b34092812918d6 0x228c253831b0836)) (q (w 0x93443087e901d6 0x2b1443c4c6b809a 0x21843f480eb18d6 0x13466880c1049a) (w 0x181c2d4401b8036 0x93609c85648183 0x2db22b2c97b0f29 0x86c65f45a9996a))))))) (q (q (q (q (q (q (w 0x23a40228a1a8f2b 0x24944674861883a 0x3b32474c4a707fe 0x36f4158492580ce) (w 0x20141028d1b12ee 0x2224318813b1592 0x3e43fa4977809a 0x1dc4bdcac90e4e)) (q (w 0x7bc48a8ee9166a 0x19c42858631158b 0x25de02689770276 0x1ea454f8d750cc5) (w 0x154c2a887911802 0x106c55387391402 0x18c42538cfd10ea 0x3a4c0dd81b098d7))) (q (q (w 0x1f34635804c996b 0x2902668c12102aa 0xc7c3314d7186de 0x1cac4d689030b6a) (w 0x15440968df1098a 0x21d420d8c6b0aa6 0x1046c1c631094e 0x2c1415880f91142)) (q (w 0x334456488051a36 0x222443b82050c62 0x25dc0aa87cd009a 0x1fd406a8d7092ef) (w 0x1c9c03e8ccd02ea 0x142c0f781390266 0x32d2668c4a70ce2 0x9d44ad851b06aa)))) (q (q (q (w 0x48402684a707fe 0x6c668897684eb 0x25ec0b74cd1809a 0x24540f7807d00ee) (w 0x25ee338850b0c62 0x3b647668a350e61 0x4b40978df11b06 0x106c63585530aa2)) (q (w 0x5543e684a710ea 0x33444bd4a358c62 0x25de026801b12ee 0x8ec65a83d904b9) (w 0x129c3498b010a36 0x9d4460822f0242 0x2b244028833113e 0x9d6779804d0c62))) (q (q (w 0x25ee24a82c70be5 0x8ec3b9857f1b0a 0x2c04553854f0a36 0x129c43a841b0d26) (w 0x32c620d8cb0996b 0x1ec3e38cd1893a 0x3bcc65a827500ce 0x2b2440282010242)) (q (w 0x21da13ac04d0c62 0x227c090827518d6 0x136428687e701d6 0x6c444804d097a) (w 0x397c441427592ee 0x18c425387371602 0x35c639b8930996b 0x19c61c8cd10f71))))) (q (q (q (q (w 0x52c0a28727196a 0x30e609086311ae2 0x1bd42418d751be9 0x1cd439585230a3a) (w 0x256c57f8a4306da 0x21ec253858f0ba2 0x219a4adc63101d6 0x48443d8c3918d6)) (q (w 0x2bfe338801b009a 0x30e6291851d12c1 0x31aa13acaff04e9 0x21d257fc04d113e) (w 0x265472a81cd0a9e 0x2b244028833076a 0x2bfa4cac04d0c62 0x265457fc8770256))) (q (q (w 0x13456488050402 0xdbc57d49958c62 0x88c013830e996b 0x1f9a187c68f0d7e) (w 0xcca4cac889132a 0x280411d87a904fe 0x33ca668ccfd1602 0x16bc21c8d7900da)) (q (w 0x265c4d687170f36 0x37c4262872b0e62 0x154c2a881250252 0x129c43a841b19a2) (w 0x18c402680eb10f6 0x21ec6354cd18ce2 0x4ac026801b0ce2 0x19c43eb8cd110ce)))) (q (q (q (w 0x25dc13a801b132a 0x9d448788cc84eb 0x1aec36a401b8036 0x233c2fb86d284eb) (w 0x2dc2369c8750836 0x1cf450087670f52 0xd9455c8b30919f 0x18c409d8ac9100a)) (q (w 0x1e9c5ea87c692ef 0x8a412e866305b6 0x25d4123839d0772 0x20cc0b580f91142) (w 0xb3c63349759a36 0x19c03f89958f8e 0x25dc46089751573 0x4ec564880503f6))) (q (q (w 0x25de02688cd0c62 0xd9425385651ab9 0x25dc43b82550c62 0x159602688cd113e) (w 0x1cdc48e86450b29 0x1ce43ab858b07fe 0x2f56253897799fa 0x159644485650fcd)) (q (w 0x77403782cf0b99 0x1284668c7c718cf 0x160410485590f1a 0x33ce0aa850d0b0e) (w 0x149c4028d1b83d2 0x136425e872f0a36 0x3ac46683650036 0x159602688890aca)))))) (q (q (q (q (q (w 0x20cc5648a211009 0xde467a4d5d8c62 0x35745648953100a 0x1f9c10288330c62) (w 0x13400d88cd0aca 0x20144d78afe86f3 0x13441984a7196a 0xde42b288cd0036)) (q (w 0x159609d887686f3 0x19da4d7c76318f1 0x261467346778a36 0x33d62dc864095ff) (w 0x349c3f084230861 0x4ec5624423809a 0x108c3eb86310a16 0x6c1bc8cf5009a))) (q (q (w 0x28c414d88708847 0x134285862d0b72 0x10c63e683790036 0x1f5412a80430cf9) (w 0x10e3e6804d0862 0x48465b89251611 0x174420d8bd50b16 0x18b42dc8931141a)) (q (w 0x108c02187d70a16 0xde400d804d094e 0x95628589668087 0x35143c383eb0dd1) (w 0x21e4172898b01aa 0x18b42dc8b9d04aa 0x10c44587e90a16 0xde400d804d094e)))) (q (q (q (w 0x33fc2fb8cb68087 0xfae25385d107fe 0xfac44a86151295 0x3ac253872f0a3a) (w 0x17fc6a243eb809a 0x108e2e883ff196e 0x6c1bc8cf507d5 0x162c65b43eb8086)) (q (w 0x220c50685d10863 0x6c2538cf507d6 0x13402180eb06f2 0x3ac253842287d7) (w 0x21c2211c04d06ca 0xd940aa86fd0b22 0x256a211c423009a 0x10c21188670256))) (q (q (w 0xc3a2c8c04d07d6 0x255c6fa8325055a 0x10bc515835d06da 0xb9409585910dfa) (w 0x129c1f5842310ce 0xc3e026804301d6 0x129c6a285fb19c5 0x2e7449043eb81d6)) (q (w 0x108e2538cf51186 0x377c3a484611c85 0xf0c36b8a7311e6 0xd5c5158df50746) (w 0x4ac37e836306c2 0xc3c445842310f2 0x134253804301d6 0x33a2021c3790036))))) (q (q (q (q (w 0x16e4313430f8996 0x289c32787ca8b23 0xbf412a87cf16e6 0x193a30ac3ff0b16) (w 0x19c530464f81de 0x81467b817301aa 0x129c133467d8a16 0x19f43ea82e50836)) (q (w 0x106c1ff8615094e 0x6c0268bd50242 0x2842133c3790086 0x3304090823b1732) (w 0x106c5ea8b79196e 0x26b4473858f0b16 0x129c1ff84c50e56 0x134133804301d6))) (q (q (w 0x33d412a87e084cf 0x31ac0908a348c2b 0x1342dc88710fc2 0x1dd42f946e98f9a) (w 0x67c1638b8d1c22 0x4bc5108b391b06 0x21d45648c6b0f96 0x1ba468687cf0faa)) (q (w 0x10c13386150f9a 0x18c4026801b06f2 0x1ba62dc862c8c2b 0x129c5b98cb50ffd) (w 0xe7467848f39052 0x28ac37e832306aa 0x21c4492c2e50256 0x1eda479c0eb11e6)))) (q (q (q (w 0x1fcc59c8a21175a 0x24942538813196a 0x10c00d88f319ea 0x1854075826706f2) (w 0x7541ef4267809a 0x23ce1aa8615873a 0x19f43b481211a85 0x230c5ce841b19d2)) (q (w 0x1fa42538d0d0b72 0x249613383790086 0x37d46b488f311c5 0x1ab4348842310f2) (w 0x108e07587350dea 0x4ac10d842f14b9 0x189c43c80c105ca 0xfe45ce85b919ea))) (q (q (w 0x6c2538423098a 0x3ac13383790086 0x201200dc04d124a 0x2484021c0ef160a) (w 0x1341ff84a70276 0x3a0c4aa42678fce 0x339c512880508fe 0x1bc44c2892f0ef2)) (q (w 0x59443583230dda 0x129c090892b02c6 0x20cc44f801b0c86 0x1340f783a505ca) (w 0x20144958549199a 0x22240f780ef0086 0x248400d804d0cde 0x21dc1ff87e7094e))))))))) (q (q (q (q (q (q (q (q (w 0x18bc4ba416584ce 0xe042f181690cba 0x222441986890562 0x15ac4af85710cde) (w 0x198a0b4c1ef0276 0x16d42fb823b1c4e 0x106c4d6890318f2 0x8a416d825c84cf)) (q (w 0x2dea158c07f1d92 0xee433185e3053e 0x47c06481cd073a 0x2ad471743798066) (w 0x1e9c1bc80bf058e 0xac411d85b50ece 0xfe43e3807f03d6 0x1cac3b984c51a9a))) (q (q (w 0x15ac20d816904ce 0x129c25e85790ae2 0x4ec33788891066 0x2ae448a416983de) (w 0xbf409d804302d2 0x13820b4c66f1112 0x1f9a158c41b119e 0x4846a5416982d2)) (q (w 0x10e21bcc2e5094e 0xd8438b88f1003e 0x24e42628d450e62 0x18dc43a442385ca) (w 0x37c4467c55110d7 0x313c097812d0846 0xe94253841b0cd2 0x222444f804311e7)))) (q (q (q (w 0xde4026801b0cde 0x6c3378889074a 0x11421d4043809a 0x5a4021887686f3) (w 0x13400d81651182 0x59657f86ec8087 0x5a60cf84990885 0x10d438ac7150bdd)) (q (w 0x1304232845d1243 0x4bc0cf8df10886 0x129c06f841b189e 0x15442a983a5009a) (w 0xfec3664925925e 0x249449cc4c50986 0x6c32184a7125e 0x108a4a5c5510aa6))) (q (q (w 0x137c6f8843502d2 0x1ce419182ed1ce6 0x15444a586ed0e26 0x13417284a70aa6) (w 0x129c6304169874a 0x286c38b83789297 0xde6739841d0e7a 0xc1c18483610445)) (q (w 0x131453784c2883b 0x25564c2892f19ce 0x1392202c4051d31 0x339c26284c30d36) (w 0x1bcc4c2892f1402 0xb9425383230dda 0x166620385988d37 0x256e16d82d50501))))) (q (q (q (q (w 0x22224bacced11ad 0xf1c2f9498b8cde 0x125452784df02b6 0x1de42a481e90afe) (w 0x1cc440286ad0e2e 0xfac26283630e6a 0x136425e850d07fe 0x3ac0aa889f094e)) (q (w 0x134021898b0a9e 0x17d465743c78036 0x10141f5c5ff0bf6 0x174c66f45f585d2) (w 0x1a0433d84430da2 0xd841ab86910e76 0x10142628d450e6a 0x1ce4733815c880b))) (q (q (w 0x24e2508c1290d4a 0x129c67e8739125e 0x10c075889f0c86 0x6c2a88553009a) (w 0xba42928da29463 0xd8c6738477061a 0x3ac0aa889f0316 0x3ac253842f1462)) (q (w 0x154c02680431316 0x2e12518c01b0aa2 0x3a5c52e4a358cfe 0x34ba52ec0eb060e) (w 0x10d421c849900da 0x37c426287310e2e 0x137c537c125094e 0x10c075889f1462)))) (q (q (q (w 0x28c62a88553009a 0x1b141868e8714f1 0x264c221836303b2 0x24bc26284c308c2) (w 0x40948a11085e 0x154c2a883c71462 0x3ac44f8643094e 0x134021801b1316)) (q (w 0x14c43878e00878f 0x395c39c46c59326 0x3ac4c5c4a711ae 0x1dd42024a11809a) (w 0xf42202c5f512aa 0x26145c28703059a 0xd8c0ec8ce7142a 0x295433f87490a62))) (q (q (w 0x129c26284c3080e 0x14c6094812501d6 0x24f46ec83c10be5 0x239c4818779060e) (w 0x1cd439587310d22 0x4a4202843f0a62 0x190c0758a11024a 0x14c6253804d0036)) (q (w 0x101c3d289d713c5 0x14c42fd83eb0cc2 0x190c2538405087e 0x49402680eb0036) (w 0x1992202ca110252 0x240c711873b146a 0x38ac39a872b0d22 0x18dc094812501d6)))))) (q (q (q (q (q (w 0x10fc1ff83ea887f 0x129c5088129080a 0x29ea1f5c04d01d6 0x131423086c506c2) (w 0x28040ec892f0f52 0x2bdc603842f0e72 0x101607584a711ae 0x240c3338d4719f5)) (q (w 0xd841ab872b135a 0x129c52e8307098a 0x22241f5804d01d6 0x227c1e3801b0cde) (w 0x10c0958129024a 0x239c4cb85e6887f 0x227c25386df0dce 0x17ec43a453181d6))) (q (q (w 0x10140928531087e 0x19bc444804d0c86 0x227c02183c70036 0x4c2021c3c710d6) (w 0x7ec2a4854f0276 0x1c41678c228263 0x28945f3843d0606 0x1bc449787570e2e)) (q (w 0x1a541d283230dda 0xde40cf86750e92 0xffc098887705ca 0x15240fd8583092a) (w 0x37c07780f1100a 0x190c02684a701aa 0x1f9c021889f0036 0x4ec56643798a9e)))) (q (q (q (w 0x26342ff830a878f 0xf1e1e387e68617 0x15441d2895513e9 0x21dc17284a70aa6) (w 0x190c0268379078e 0x22221bcc89f0036 0x1f9c41983c79d6a 0x10d425d8710880b)) (q (w 0x7ec1ff8583092a 0x153c07788050a92 0xb6c764443f89be 0xb1c1e681db0f8e) (w 0xd8c185821b04ba 0xe742c18549100a 0x10e4199849500ce 0x26b438b8c1f086a))) (q (q (w 0x1cac398870b0d22 0x129c1ff84c50e6a 0x137c090854f1066 0xc2e3f38405087e) (w 0x1c5c40285491aad 0x13146a2873106c6 0x21dc17283ff0a63 0x137c21f81ef0616)) (q (w 0x134253840506f2 0x153c3f380430036 0x8fc2128a1a8617 0x101609d8ecc86f3) (w 0x101421fc0671db5 0x345c43b83ff094e 0x13446b87410dea 0xc2c4c5830b0fce))))) (q (q (q (q (w 0x1f9c419801b078e 0x129c21f816a880b 0x20140fd80d50616 0x101409083ff01de) (w 0x23a2202c04d0fce 0x3932185c4050616 0x7b4759439f873e 0x345c49286ec880b)) (q (w 0x201444f813110ee 0x6c3f380d501de 0xe9434d443f809a 0x190c2b285e78aa2) (w 0x2b3443b45f5913e 0x13421f85f50bce 0x6c3f3889f0c86 0x3bc0988804887f))) (q (q (w 0xfec6c4413181aa 0x99c3888773086a 0x227c3218583092a 0x130c133872a8beb) (w 0x154c2a885f50a36 0x4c40f7854f094e 0x5a2098c4df10ee 0xc2c098889f01de)) (q (w 0x13400d80430fce 0x144c76e4267887e 0x1b0c20e86e7132e 0x99c29884010cfe) (w 0xb94097812d03de 0x153c21f84df0262 0x10c44f804d094e 0x4c600d830b0fce)))) (q (q (q (w 0xac2133c5650fcd 0x252c1338877094e 0x20cc00d83c70262 0x143447d41318fce) (w 0x136425e854f04cf 0x6c09881550086 0xac6098889f07d6 0x23845c282c90dad)) (q (w 0x1aac4c287091c46 0x7641b180eb0d4a 0x5840358a548593 0x110c36782c902b6) (w 0xd8c07584a7010e 0x1ae2a8855303b2 0x28435b81771b35 0x130c3c681210e6a))) (q (q (w 0x146c29b854508ee 0x1ac3e381f3178e 0x129c26c84bd0a9e 0xd8c0758155113e) (w 0x6c1f5880503b2 0xac40268043113e 0x554133406b8262 0x197c1aa8d1a810f)) (q (w 0x157c2ac878d0bc2 0x10c26c84bd010e 0x2304026813101d6 0x21e00d854900d6) (w 0x129c0ad81530d45 0x54e40281d901d6 0x4a4075889f14dd 0x154c2a8815309be))))))) (q (q (q (q (q (q (w 0x54e0268131010e 0x33cc63381f30f8d 0x20141b184d9097a 0xa34478417781d6) (w 0x5841868195003e 0x1cd435686910d6e 0x4a40bb851b0986 0x129c0a98c07024a)) (q (w 0x1ac0758043113e 0x20140ec804d06c6 0x238a035c131010e 0x25d41e187410d22) (w 0xb940758ddf11ae 0x3aa400d40878256 0x54e03588891066 0x13640bbc4bd178d))) (q (q (w 0x99e0fa854f02aa 0x238c16f839d141d 0x1bd434887c71bea 0x130c402873503ae) (w 0x99c28d854914e6 0x4ac07584a703ea 0xd04145837484cf 0x238c4ab82ad031e)) (q (w 0x1d0437a8691064a 0x377c46b8af712ea 0x21dc172812b04ce 0x10c00d864302a6) (w 0x2224026813101d6 0x1c421e404380d6 0x289423f845d059e 0x1c5c3bc84430d2a)))) (q (q (q (w 0x1bc40cf8675125e 0x129c68b88610dda 0x15442a9801b0c86 0xffc07880df05ca) (w 0x4c602680ef02d2 0x10a0a9c12b0bcd 0x1c9a0c7c01b0cd6 0x1b320cfc1330272)) (q (w 0x10d426082678932 0x1612146c72b0e22 0xb2624a82b18a16 0x33a414683fb1b12) (w 0x2a9c39e87730ece 0x1f3432184a719fa 0x15442a9854f01d6 0x106c02680ef03de))) (q (q (w 0xc2e00d8043031e 0x7bc18581211dc5 0xa32185c0d50086 0xffc674841b135a) (w 0xc2c7318cf50fc2 0x6c32182fd094e 0x1f34077818f0086 0x15442a9804d01d6)) (q (w 0xffc25d828c8617 0xc2c098816909be 0x3bc00d8643094e 0x154c02680eb0f9a) (w 0x129c36941318aa2 0x126c03841318262 0x1a542218439086a 0x255433a86810e26))))) (q (q (q (q (w 0x1f346f884230b32 0x4bc09684df05ca 0x129c2a985510bce 0x4c400d8643009a) (w 0x7644c940718f9a 0x24bc0ad87eb098a 0x1a4c3a087390d5a 0x10720b4c4a719fa)) (q (w 0x1b0c2d785ff0b16 0x1c5c21c806d0cfe 0x1cac3988691135a 0xa366f884c50e6a) (w 0x21c20a9c153010d 0x142c31685b9177e 0xffc1e9430b98b6 0xc2c3ea8cf50fc2))) (q (q (w 0x34b2185c4a70836 0x4a414687eb0e5a 0xc2c20d8169024a 0x13425385530aa2) (w 0x63c021801b0c86 0xa3625386d30262 0xa3425380710da5 0x6c321804d02a6)) (q (w 0xa3418d83e70262 0x24bc3ab80928037 0x33f439b87390c5e 0x1c62c583ff094e) (w 0x1d5c180862f0125 0x1d8c48c4093925e 0x4c61ff858b0126 0x5aa0a9c41b094e)))) (q (q (q (w 0x24c090871319ca 0x129c2c583ff00e2 0x25c418340938836 0xc061d883de851b) (w 0x1f842c886051945 0x13417e8a2717c2 0x254a185c18f0f9e 0x8041a983e50c7a)) (q (w 0x1f3c3eb830b071a 0x47c049430b831e 0x101400a800b1052 0x24e17e84bd03da) (w 0x24c1a0c5b91a19 0x24c2049c04d031e 0x24c285862d0262 0x63c20d830b094e))) (q (q (w 0x18141a94093809a 0x2f7a1bac38d09ea 0x142c302862d0b72 0x62c1ba8acb09ea) (w 0x24e185818f0126 0x2884185cead07bd 0xc2c1f2437583ce 0xf0e0fa8eb10617)) (q (w 0x23d41aa86151be9 0x63c20d86fd1456 0xf1e026812b01d6 0x146c1aa89bd0b21) (w 0x2f8461386fd1106 0x63c04980eb078e 0x7d41854093809a 0x204c67a88288617)))))) (q (q (q (q (q (w 0x13404983c302a6 0x54c49843c7831e 0x24c1e388670c82 0xde2049c18f009a) (w 0x48433e4153825e 0x106c253807107fe 0x2e0c16e8c5e80e3 0x31941c5837b071a)) (q (w 0x48448a8cf7166a 0x181428582051016 0xa34349437989ea 0xf7c0778c8a851b) (w 0x313c36f839d051a 0x1c44238379154e 0x1f4410284f50c0a 0xb9417e84a7097a))) (q (q (w 0x24c41e80930836 0x1f4462d883a80e3 0x20e2038c0710126 0x11cc41c4379870e) (w 0x2b5c0b38c6486f7 0x25442b98c7082cf 0x1f4c1c389831d3e 0x254441c438b8f9e)) (q (w 0xe2e1c5837909ea 0xe1c45285731479 0x18f41788ad4871b 0xa4e58682930502) (w 0xdec41c8b0d02cd 0x1f441bc84f50c0a 0x20f403880930716 0x1c60498a810126)))) (q (q (q (w 0xce20b3c2dd07c1 0x33f21bcc249018e 0xe740b3437b966e 0x7546fa87b30c7a) (w 0xd54515806f0cb6 0x1bf41bd851b11ea 0x20ec0958c270836 0x3ac33684a71016)) (q (w 0x2dd47208ed482cf 0xdec09083b503ea 0x202c10387b300de 0x19b425380eb02ce) (w 0xf7c1db829282cf 0xe341c381f51c66 0x20e440586270c52 0x1c404981670cda))) (q (q (w 0xb94217828c82cf 0x24c075883b0256 0x1874302866d00e2 0xe1c239407182ce) (w 0x15cc63242078cda 0xe1c4b7820715ae 0x181403888391016 0x20f4336809302ce)) (q (w 0x32e445e40718126 0x59e2858c708127 0x32e445e85911091 0x19b42e185c1094e) (w 0x81e0b387e301d6 0x3540728e3f1d3d 0x22f45fe8848851b 0x129c25e828d1972))))) (q (q (q (q (w 0x1f8c33685c30b82 0x81c42f416782ce 0x59e038888502ce 0x17142538d39135d) (w 0x7d418042078b86 0x227432c829d051b 0x21cc103885f070e 0x19b40b386050c3a)) (q (w 0x1c6038882d110a 0xa020b3c299046d 0x231402142078146 0x238a11bc0710087) (w 0x217a149c9571bba 0xed472042999a72 0x1c411b884c853b 0x8de4a38a6c80e3))) (q (q (w 0xb82180cb19197d 0xae605f80b70572 0x1be2170c13b02e5 0x153432b437b8c7a) (w 0x1b3c5c2438b8bc2 0xf1e23587b0871b 0xe0432d837b0cbd 0xf1e1e3865686f7)) (q (w 0xe0414085e50cbd 0xf860948a6e87a7 0xfae2e185c71741 0x5a2211c2e519cd) (w 0x20ec62d87d107c2 0x4c42a9855111e6 0x190c253841b0da6 0x4c6038883f1092)))) (q (q (q (w 0x153c28585491a45 0x3bc3e887ef0da6 0x4c6253813101d6 0x24a20b4c4010cf1) (w 0x39b21f0c4970906 0x19ac098442f8596 0x10fe2a4837a8263 0x2852098c1311071)) (q (w 0x24cc1834237846e 0x35ba23bc2e5074a 0xbbc40e447f8212 0x12ee30d8dda8907) (w 0x3662298c4fd1539 0x13e470b456585de 0x93609d824c8b33 0x27fa2e3c1e911f9))) (q (q (w 0x13ec70143ed87da 0x17d630f8b148bcb 0x2cca30ac61f1c31 0x39d44fe46659cea) (w 0x19f62938c728cf3 0x2fb234ac00f1cc1 0x170422a469b8b82 0x166097805888ab)) (q (w 0x2e2a097c23d0555 0x125c5a742ab9cea 0x3161d480c48d8b 0x1042366cbd71b1d) (w 0x11bc316859d198e 0x195c2828609099e 0x19ac57286050a82 0x386070896488df)))))))) (q (q (q (q (q (w 0x1a5237cc1e51545 0x7b46444695889e 0x1cb607c8ec68dfb 0xcda1e1c66f0785) (w 0x8cc08d83b9018e 0x18745178a570626 0x2bac44c473785de 0x152451e4749894e)) (q (w 0x3c1bc47b18726 0xc4c607811b04de 0x46e177861d14ae 0x1524517859f0cbd) (w 0x17fc51943798726 0x167e3338b890f56 0x2d9c19a81211df1 0x1fae1c8837f0772))) (q (q (w 0xbb473983eb1d85 0x1c0c47588e7125e 0xfae25383c90e02 0xcd2409c2ef1585) (w 0x46c11d83910772 0x12f442387b10e92 0x19ac177861d1016 0x1fac39b411b98b6)) (q (w 0x316c313811b06f2 0x20ec30e82ef0cd6 0x46e40584a7097a 0x1fbc4dd862f1e05) (w 0x129c09588f503b2 0x106c038811b074a 0xbb46e9822086f3 0x7c65c86f5051e)))) (q (q (q (w 0x326c2c58a610e6a 0x16420d83ff1132 0x1cc63f4737894e 0x245458b816f0f66) (w 0xfac09081ef059e 0xd543698551189e 0x19a439b884715ae 0x1f4428584f50c16)) (q (w 0x46c1d2866b06f2 0x129c09882fd107e 0x170c301411b80e2 0x37d42f386f50b8a) (w 0xe9425382e5010e 0x21e095831b07ce 0x6c2e085c30125 0x1d6c5fb801a8127))) (q (q (w 0x129c1ff88990e62 0xfae00d807086f3 0x179e0ee806f02c1 0xfae1f5878510e5) (w 0x24e25385b90125 0x21c301c85f0099 0x1c4049864307d6 0xde61bc8070810f)) (q (w 0x2aac1f5c7e30035 0x46c04980870cd6 0x19ac5fe408780e2 0xde445e801a8127) (w 0x21c03884bd0126 0x2d7434440878236 0x30442d940938772 0x2314035884c8237))))) (q (q (q (w 0x21e043806b80e2 0x1a8a1bcc1d902b5 0x8dc1e545b38dd6 0x19a61638dcc846f) (w 0x2582375c3631009 0x3943f747378c6e 0x29ac2ff8a1a8e93 0xd45f447858256)) (q (w 0xd633585490726 0x3144305878b1b29 0x1d243e847b18a16 0x35401a87b10e93) (w 0x1d2201ac131010e 0x160a0dbc0d5036e 0x6dc04347b1893e 0x9340b741b78262))) (q (q (w 0x35823f5c50b03de 0x1fac1d28c4f0242 0x142c628860b16c6 0x3542538035036e) (w 0xd60988071010e 0x2132098ca9513f5 0x1a9c2284035806a 0x1c0438288eb11ce)) (q (w 0xe9460b8320836f 0x114630180348643 0x21c22880eb07d5 0x2f7a1f5c071006a) (w 0x1814077801b1c7e 0x2aac6288b250b72 0x21c038866b0a16 0x43c03507d6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,761166616981053505),(20,130868728892618215167950853),(21,7674638256168252850309),(26,139099495915605),(27,564567156693471044646867304605),(31,59243416400319521383055493),(33,136350783955029),(38,761166616981053492),(44,391858251719172103),(46,13826056335),(48,9076798002144061571207),(53,139104864624725),(56,139094060081216),(67,1139547607002701909),(73,549700692145365843807141281937),(92,62870636581021727692275848),(96,1112516666678870180),(97,1270064574820999191),(98,53881573171255),(107,14942159953224739758086),(112,1153060607123431581),(121,8560320698774942154901),(141,170980635361318),(151,1612459094592331823),(152,67102467358088673363148942),(169,391858251249369095),(172,1661896990164557884),(178,11474257655553352679453),(179,851279296895164548),(180,124522495528939918125498373),(187,633900261706276086060728647765),(188,14094924829706951254067),(193,9224371956933029240979),(194,9224227824150620029075),(196,67103426489689768914469006),(199,1157518020081016917),(200,4612077878328575844374),(207,864775251229179968),(209,9187302802008508219542),(219,97019507005258390101475335),(223,136354274590877),(245,761192459732680849),(259,837764099563708551),(260,1153042465383112864),(261,7969754636150751002757),(262,7969952812676565639318),(263,9445872495206029820064),(264,139102651064468),(272,1315079681447600132),(273,1315106069726666756),(274,10773348927599370608644),(280,99517413433477),(283,28412155116929533650141204),(284,8412530547011919970436),(288,1324087980348203014),(292,95668787273862),(293,27716763718),(294,84122774044726),(296,68726255239228),(298,140754199961753),(307,307041169708493862060008423452),(310,1806001728584532012),(314,1301598570319036460),(317,959370086871089305),(319,25637150845),(320,102266259734690),(326,1153027620096802978),(329,762659319474357768217977626628),(331,2150170652891482066181341298696238),(332,126037158072189611890327607),(333,562986241667555381),(334,135252883726499),(341,58035486812987758201766036),(343,1396146124410445839),(344,9445854484106256318617),(345,15680011712221449338894),(348,515041091128496350622567727240),(349,515045624710964332880672653447),(352,972894629648474259),(356,9445854484103035035729),(366,869296994543485073),(368,972878135564640392),(374,1396163717401862163),(381,138555311210682),(384,59380406288420),(389,1153027620096778402),(391,68726255444033),(400,423374102792126511),(404,24093081694),(405,1062255322732092060519150829588),(406,202317387636773),(409,104465886920854),(413,1107989974220185750),(416,1121522214250029209),(418,126035017979635242799349786),(423,15237433991081979469849),(425,1139548161389854877),(441,262462633392378466706752110620),(442,9445602263832808669341),(444,10330469431197724491796),(445,77380587539282836839481501),(447,1139514621721690274),(448,1139514621251829917),(452,869298643609600157),(453,9445872513899338244253),(454,262470492037476332793661743148),(455,1031424932129906845),(463,14905446628856175190060),(470,32038895686787773938122796),(471,869299743725289634),(472,106115691282594),(476,105015642783906),(481,139101174309026),(483,9445872513899271258321),(489,633901772789696058665725083805),(491,68726255444053),(496,5839118384),(499,1491011),(502,32039670540121858879045636),(504,887298196832829572),(505,896305396087570564),(506,950348591616016516),(507,124804368744580),(513,1477236207812411397),(514,9445872482559229968537),(516,11953940565911115702276),(519,116561924366468),(520,125358017388676),(521,125358554259588),(526,762659319474267695125717221380),(529,11363577191111229612061),(532,14362984647),(533,13826056326),(535,14905446628856040955953),(536,3984951630218375233556),(537,563005484933226578),(543,9445872502350774812829),(545,15053020595190753755202),(547,923326993851793540),(549,32038674276312695781498884),(550,932334193106534532),(553,986377388634980484),(554,32946955232168386186657838),(555,119860593524899),(557,4612235513113841639501),(566,1153060606586691772),(567,16980582613),(569,9445872512250003554485),(570,9113736533434378395812),(571,2398346975800010866708),(574,202317387915335),(575,707149264137011284),(577,959367338091946117),(578,15680155845003858984974),(583,9076770979996205965462),(598,1540278906014343187),(605,16980582615),(613,197370726621249),(625,1711436585126027349),(629,7933050320630171631750),(631,999917878962077846),(634,139104933036185),(649,1531276106215890964),(664,999917329071923353),(670,139102919516317),(690,1031424932129742981),(699,9482621868161883078792),(710,1868003),(712,1153058410315161769),(716,139102651064453),(719,51681207705638),(722,292768062317445137),(724,67076987797542),(729,1265541735216627734),(735,15384967400829514850329),(739,118211795878045),(740,1958062),(741,3984951637365066612804),(742,19647258394216945212882952),(751,13429788191944442880044),(754,1121518367436087502),(755,1261043631469527057),(756,138554371571884),(757,1121500773102297238),(762,999917328065290406),(778,8191327264456335212694),(784,4612109404625479065625),(794,1711436585125765173),(800,140754200363191),(807,37782658546659548329320477),(810,562985691576197168),(818,815247201408360596),(820,761198506106298407),(826,1751936540138848260),(827,1878122546353291284),(828,1107986125795016852),(829,1787965337157812228),(830,4612068857384486019092),(831,1823994134176776196),(832,1842008532686258180),(833,76171514145718916993065096),(834,124824616366432827151122451),(835,15385147558008749203476),(836,549700692219197857197966205078),(837,1720577375983206447),(838,562996686222671901),(839,1751958533056086060),(840,3547445),(841,414379000178327572),(842,8191286701821307068551),(843,3318029),(844,1769972931565568044),(845,37782953658532082238308398),(848,2398324455052759318560),(851,3449113),(853,3514649),(854,3547417),(855,3318043),(856,3350811),(857,4612140928723358785553),(858,3514653),(859,3547421),(861,3318049),(862,3350817),(864,3252517),(866,5839118344),(868,3252519),(870,7220787912409933663549492291813412),(871,14942340130748496445506),(872,1783483730447679532),(873,6308946002),(874,1819512527466643500),(875,1842030525603495980),(876,1878068121400131634),(880,1107989974219931699),(881,1026919676791791668),(884,1153058409174204585),(885,1116978473857425461),(887,3449143),(890,3547447),(891,1896082519909613618),(892,779215654804922503),(893,56826646987983072070398316851113418756),(894,999905232430629017),(895,210014908719159),(901,3547457),(902,3252549),(903,3318109),(906,22079701072),(907,3481929),(908,454911396623728662),(909,80273342496875),(910,12950091770787864870978),(911,14610298737421724516418),(912,92368775725188),(913,1026900988382969956),(914,954843394345042004),(915,864771401797632064),(916,1134987379439861884),(918,8191345248616529993875),(919,4612100396326712680473),(921,1026920776303419446),(923,304565289076457720656460890156),(925,11363649242107861958661),(927,26297162157932335384018966),(929,119688268305299409180672066),(931,963850593599782998),(932,756690509506453525),(934,1580821747216007212),(935,819735405523927094),(937,684627416702812184),(939,3416421),(940,3449189),(941,3481957),(944,68726255222822),(946,3449191),(947,3481959),(950,307042076661112988414421516332),(952,810728206269186100),(956,3481969),(957,657604719426961424),(960,1860053722890649650),(961,55313964661118766353457176),(962,3210102802481504632857),(963,1134992872366907445),(964,51177427936563469212387987540404125700),(965,8412530547011919970441),(966,136354073264332),(967,1950141655940522034),(969,25569361968),(970,195724143591525),(975,3137893),(976,1441187619047596064),(984,9445732885816738578577),(989,138554371571901),(990,9445872501803837989012),(994,9297920205609078169724),(998,548888),(1004,1121518367436087446),(1005,99516809379987),(1010,37783433354955438108090450),(1020,999917878961823879),(1025,549490837424848966),(1028,815235655193903188),(1030,9445872495206566863053),(1032,136903627784342),(1033,1121500773102297241),(1034,968374537145360519),(1035,136349105725449),(1036,1657393389127606289),(1039,15053034108739421585474),(1041,1121515068900688019),(1043,9445759892569350504464),(1045,9187437930889862357145),(1047,824258248953725061),(1048,563000535318634528),(1050,1031423831812808851),(1056,810733703222796349),(1061,68726255304769),(1067,7859263343234412232836),(1076,15906668685),(1082,8188051543),(1086,6752319063033396625460),(1091,562985691710455856),(1095,47834460373014),(1097,77380587377132908953485472),(1099,6493974569610130817105),(1100,1531279404348096532),(1101,103366241173637),(1102,135802303979684),(1104,136349240836228),(1110,12544240880419607060505),(1115,1153027619761291424),(1119,107605171299158485925003268),(1123,14020088513048594620445),(1125,15385039467769401614361),(1127,745559),(1128,626473226892776360596723966005),(1129,3210116319878328795156),(1130,210015110283326),(1131,1540282755446382614),(1132,3984951637365872042066),(1133,114860497212369227316109380),(1134,14094852755069543628822),(1135,3023205),(1136,11363577188362718978073),(1137,11363577188362450542617),(1138,869294245831483545),(1139,3383639),(1141,3383607),(1142,18740379584583234373206036),(1143,3416445),(1147,1396183508611162134),(1148,990910129817387168),(1151,5192923331458787901656699959402644),(1152,1531274456680013844),(1153,3383679),(1154,3137917),(1155,954847243776589908),(1156,563017030879117392),(1157,11363464594523139842073),(1158,11363568183911840456729),(1159,141303955292224),(1160,1153060609405583580),(1161,138549270642752),(1162,118757524684936),(1163,972883632652992648),(1164,24025800774),(1165,8117540287063797440665),(1166,454914145738465302),(1167,16644317248),(1168,59378997182532),(1169,3121473),(1171,3121461),(1173,136349710737540),(1174,1026939476591943827),(1175,3416405),(1176,128105990357056),(1178,25636610142),(1179,3449173),(1180,56494705102120269701302147541570387988),(1181,1108004270019068054),(1183,25636610110),(1184,1531292598890307652),(1185,1720442134173589559),(1186,1720443783441031223),(1188,562985691710357536),(1190,26297272802364132197343252),(1191,689132662241525788),(1192,135802303979668),(1193,869296994543542434),(1195,11363577185613537116185),(1196,25703579728),(1197,837766848812695697),(1198,1116976830227316788),(1199,999899734335553686),(1200,262470492037476332793191841836),(1201,140754200232151),(1203,140754200232119),(1204,103366241001619),(1205,117110606307475),(1206,20871684134),(1207,9445872513898734166197),(1209,990910129817165977),(1211,37782658497119953367769110),(1212,59848580340445931772117127),(1213,24697774257),(1214,140754200223957),(1215,9335025395928627650708),(1216,136354073288849),(1218,3416373),(1219,2793781),(1220,2924885),(1223,117110270566547),(1224,7748456756011550802067),(1226,1116971878264086536),(1227,3514709),(1228,1107991623487602838),(1229,810736453880905780),(1230,954851641956925504),(1231,963858841211682880),(1232,9076770979995400429718),(1233,4612140928724499922964),(1234,1153060607593250925),(1235,7969700589106730533000),(1236,118761685827734),(1237,71637267518359673010102420),(1238,3383655),(1239,27918090327),(1240,116010759012502),(1241,9335052421375286984858),(1242,1107986124788383795),(1243,15384967400829514850324),(1244,68726255239216),(1247,84122774044758),(1248,968374537145335958),(1249,118208439959606),(1250,3121509),(1251,1391681012522254396),(1252,37783433282875301464145940),(1253,1445688469291941908),(1254,53881908879382),(1255,4612100385331260874784),(1256,7969714102104837128325),(1257,1603340847750471748),(1258,1387154318989631508),(1259,3449175),(1260,4612077878329515450423),(1261,25636118587),(1262,3449161),(1263,3137847),(1264,4501428926438655279142),(1266,15385147566807594008612),(1267,9298203974172413624516),(1268,210564866080828),(1269,11990861078954968186946),(1270,114861087508179586625536036),(1271,100617461989524),(1272,2793801),(1273,1441187618577842208),(1274,1873531533537984534),(1275,1612459095062143014),(1276,67073900716079),(1277,67102467358087024095707278),(1280,3514711),(1281,2810167),(1282,8412404431376664789092),(1283,1139511323186667653),(1284,1396151622304178214),(1285,208915598639164),(1286,1026926273861558336),(1289,14094753691269427855407),(1290,19647332235247982129446932),(1291,37783433354935644885319712),(1292,37783433354935644281241632),(1293,26297162157928486757777430),(1294,1711436586065338413),(1295,3514697),(1296,1153027619291414685),(1297,1531279404817883156),(1298,1531279404817883218),(1299,810733705034899477),(1300,3121493),(1302,14020088513049064480837),(1303,103366375415972),(1307,8117414171977224265868),(1308,1031427681043259565),(1309,1116978479696093205),(1311,58035080926042198874169369),(1312,4612068869479717904404),(1313,37783433354950489835978772),(1314,114861087508179586625601596),(1315,869298644079460514),(1316,851279847053607069),(1317,7084401004151520624668),(1318,1445724207111176252),(1319,1477236208819634246),(1320,9224371956933029675165),(1321,2531609),(1322,15089828501747556081668),(1323,103366375415941),(1324,756695457309204614),(1325,99517749108884),(1326,419244493120719170420776521546877722836998),(1327,2695449),(1329,1265547233580154912),(1330,9224227824150620029085),(1331,92368640614409),(1332,25569501246),(1336,2810165),(1338,209465354231863),(1339,1441220604597878829),(1342,1261025489527668741),(1343,972894631594008597),(1345,1540278906014556182),(1346,10330415389651463372805),(1347,136904768676053),(1348,8117414157133615890579),(1349,62870636653085369849487502),(1350,15790975927630359339028),(1351,8449599696438547423365),(1352,1121531562716471449),(1353,136904768675993),(1355,963854442091814998),(1356,999887088206897294),(1357,1711436586065633372),(1359,1711436586065240109),(1360,8191075030989150511246),(1362,76169411045732989051043988),(1363,227054990180374),(1364,68726725263408),(1365,140754200363161),(1366,1400652473018236948),(1367,1044961022799618212),(1368,136905708339353),(1369,8117540288163107889312),(1371,24696717357),(1373,972895731307806868),(1374,11806479192864883712025),(1375,841874186793285181288087199826),(1376,1441240395807178812),(1377,1121500773102272665),(1379,37783433282890147018801172),(1380,4612235505416387600413),(1383,12544348967910376710164),(1384,12544348967910376710169),(1385,1126035162075381938),(1388,17181909207),(1389,180324604715016),(1390,12544348966810663755796),(1391,51682415722544),(1392,68725785624624),(1393,68724174864422),(1394,140754200477909),(1395,136905708183745),(1396,1153027620231028896),(1398,16711868609),(1399,1607853794636169276),(1400,1108005919353659590),(1401,972895730301067411),(1402,1117010917370028164),(1404,114855074157882070536986653),(1405,4612068869479717904409),(1406,1062975421308764229),(1408,47834259046422),(1409,12544240884268098887705),(1411,103366240018453),(1413,180326282944580),(1414,12617949347),(1415,59380204961830),(1416,7785350250207089180806),(1417,972869339471618183),(1419,7969808689242353901701),(1421,77378373722804218773110941),(1422,180325746081860),(1423,210030746452030),(1424,1004404981955256466),(1425,20737638462),(1427,27649384465),(1428,1153040265822601311),(1429,74356059200793093166407842),(1430,968374536138596406),(1431,9445719372819370082461),(1432,1711436586065633340),(1434,972865490711134341),(1436,1153027618351849617),(1437,1107986125592977431),(1438,196819158491183),(1439,841876607301413200737071677508),(1440,27808430103891370167140360),(1441,1108007568553975958),(1442,103366240837765),(1443,122060220833975),(1444,7969952822025031950489),(1445,563009333223882800),(1446,124807187701924),(1448,124806717800596),(1449,188022327025683),(1450,1067447680156934276),(1451,1153027618216861757),(1452,27918090278),(1453,24025686054),(1455,14020088513048594579485),(1456,9298023808193663434908),(1457,1031423832416747653),(1458,1153043564894355537),(1459,1107986125795221654),(1460,76473819180408546650243222),(1461,38486128336904),(1462,24025800742),(1463,100616455241791),(1464,1720571882519052382),(1465,9187347844052095877277),(1466,9445602261084432236694),(1467,126037453485803870320500804),(1470,136903694753975),(1471,4612077878328240087065),(1472,1531305793096966229),(1474,1819512527936544812),(1475,1121500773102297223),(1479,1139529467276443796),(1480,1139516821281816738),(1481,12544348966810663952413),(1482,7969952822021810364549),(1483,9113664467040757555333),(1485,1130533264211607716),(1486,1135032458745126981),(1487,14647012062339038109700),(1489,3023129),(1490,118209647976595),(1491,1116998822943662096),(1492,1396149973036507155),(1493,1117010918041362486),(1495,8117540287063797440669),(1496,118758598451335),(1497,8117540287063797440645),(1498,9150557956290641444996),(1499,981897982156210240),(1500,1720545485649223727),(1501,24698003536),(1502,53199119357155448965939336),(1504,30528992813381748808515604),(1505,3137817),(1506,1603350193599430724),(1508,208924121587772),(1509,208915598712892),(1510,1711436584052072507),(1511,1711436584052023325),(1512,136353871487108),(1513,210014908588079),(1516,1396146124343336982),(1517,114861087508179586625798212),(1518,196819359768623),(1521,195720318328900),(1522,81920394977365),(1524,77380587498732848476881044),(1525,990910129817288852),(1527,1026940575633997924),(1528,3023169),(1529,9076766462650871070886),(1530,972895727079120967),(1531,195720251220036),(1532,25636094011),(1533,981902380337037398),(1534,9445854487954815623337),(1535,74961592143371466979074180),(1536,15385147574503235821645),(1537,19647332235236435579551764),(1538,1715930838434857028),(1540,13208868674655000641574),(1541,8412688192243149996164),(1542,9187509969790390550692),(1544,2941239),(1545,1616826354777866278),(1546,1121517267924459668),(1548,229255355867204),(1549,959366236432547868),(1550,869294244891959444),(1552,106115020120092),(1554,7859209291242790887558),(1555,3394592769463074103316),(1556,27716960318),(1557,7674638264415596716172),(1558,1603350193599430733),(1559,655427),(1560,130307430326404),(1561,2695489),(1562,421967748591690496340042742049644080152580),(1563,196819158704207),(1564,2535563671855448907461402672087084),(1565,1117012568382750917),(1566,13209264920493440819222),(1567,24026341446),(1568,14020088513050138124341),(1569,138555311210687),(1570,981902380739747991),(1571,140754200223897),(1572,100616454529047),(1573,121509860581523),(1574,68726725247056),(1575,391858251719172118),(1576,139104933036248),(1577,1724947384947744828),(1578,24025980966),(1579,65288193117387850813456530),(1580,139104932790455),(1581,139104932520089),(1582,1261025489527685137),(1585,309517654545131344501353709588),(1587,292766962805800977),(1588,135254360342681),(1590,74357129233564152391721113),(1591,7969808679346279424133),(1592,1139547611432943809),(1594,7969961814377993674887),(1595,74356907868128918732193926),(1596,24025776215),(1597,118757524643975),(1598,24025776207),(1600,7969961801733609947271),(1601,756687760325156996),(1602,972865490711117959),(1603,972895727750684820),(1606,990912328840544404),(1607,756691059329900678),(1608,1121496924476006553),(1609,100616589467780),(1610,9076770979996407218326),(1611,815243902068105350),(1612,9076653868811560534184),(1614,74355948493304303493226628),(1615,441404446367858710),(1616,195721459179588),(1618,67077457821776),(1619,47831977238545),(1620,120960709206164),(1621,180324470562833),(1622,97318054715526),(1624,47834124697608),(1625,1153060608667197628),(1629,1031423832416821381),(1630,107606942218116409841975316),(1631,195720318328868),(1632,12617964804669589348377),(1633,1387141674270367764),(1634,9187478468785409106080),(1635,990910679573217413),(1636,37782068102216657152483353),(1637,1121518367771467929),(1638,7969754636151019479173),(1639,74357129229057803716575366),(1640,9150233614644433592340),(1641,562986791423369269),(1642,1396151622304153622),(1643,1261021641035644935),(1644,1535760461839351828),(1645,990909030104211609),(1646,999920078052524177),(1647,202317387800623),(1648,1139529467276443844),(1651,11363577191111095369757),(1652,24025800791),(1653,9335178530960543547549),(1655,9445732883617715323025),(1656,140750441922748),(1658,1153058409173934249),(1659,1121502420356219028),(1660,1324087980348203017),(1662,188022327492630),(1664,1139547609218302100),(1665,999917878492373149),(1666,19647332235249081641074710),(1667,195719848419405),(1668,136905708208321),(1669,136904768684225),(1670,136904768495769),(1671,623979815102177205570130706585),(1672,549474892828344352),(1673,4501298322049796907033),(1674,959366238378950809),(1675,1396151622304178198),(1676,999917878962151559),(1678,1121518367436087431),(1679,136904768684247),(1680,136905708339415),(1682,486444291670540356),(1684,15385147574503101579341),(1685,4501284810150933577748),(1688,74357129229057803783684231),(1689,7121289985950399873177),(1690,11363757328498918924308),(1691,1130525566757953671),(1693,11806208975238779346969),(1694,761196308224704647),(1695,11437373174605322559513),(1696,990910679572709523),(1700,7969961813278951940243),(1702,24696594449),(1703,74357129233564152391909510),(1704,1108005919353659542),(1705,9076798003793396162710),(1706,136904768684215),(1708,972863841443692692),(1709,1153058410315030681),(1711,126035018141776923609833493),(1713,959372833770864776),(1714,707149264204234888),(1715,1031424932129874068),(1717,981901280825409620),(1718,1139548160517439645),(1721,139102651064516),(1722,262470492037476332793527459884),(1723,1153058410315186389),(1725,1121522215793647785),(1726,981897982155882520),(1727,999917878961578119),(1728,119989097627488584571437060),(1731,999917328065290393),(1732,911161349304202118524245213250),(1733,14020088513049064382509),(1734,196269134504018),(1736,25636331607),(1738,118757524668552),(1739,1603336999258464292),(1741,999883789739106446),(1742,5111741693517791455449574748192925),(1743,100617059377302),(1746,139104932782233),(1747,116010624778388),(1748,262472003526792244406432153644),(1749,999917878961954963),(1750,999917878962077849),(1753,25637412986),(1754,119860794368133),(1755,9445872513898734256301),(1756,119311306506264),(1760,484580037223544979833145699940831188074540),(1761,1116979029519540358),(1762,12876304794493026664514),(1763,262463237744553761983627837444),(1764,210469454010749894714980565017),(1765,6494015113553259995281),(1767,24026341477),(1768,1724914395572043808),(1770,7969754636150751019153),(1771,32038674285319895036256262),(1778,954848886466486293),(1779,562997787881807901),(1781,262471399174598936929398964252),(1782,8191327264457878585478),(1783,6247229765882061438279230744051718),(1785,8117526774614708363397),(1786,11437373172956055117849),(1787,196819158556719),(1789,1012738318503120915942388940804),(1790,972865490711109768),(1795,24025686067),(1796,990910679707459717),(1797,1531279404482338836),(1798,2150158273491163044394182490865668),(1799,959372833770766469),(1802,7969952794534355206277),(1805,24025981015),(1806,210014908719151),(1807,1603336999258267693),(1810,15089914069593136472110),(1812,8117414157133615939717),(1814,13826056359),(1818,9076667379610442629270),(1824,135252682399907),(1827,869299194304921649),(1828,981897982156111924),(1829,104465886945415),(1836,119860593524904),(1837,202315508850757),(1841,6715425574331791884309),(1842,14020088505352482988085),(1844,1387176309222187044),(1846,14905446628856040955950),(1847,756690507694350397),(1849,1540278906819895303),(1851,195719848296484),(1853,7969754636150751002769),(1855,92369782513692),(1856,1603350193599184932),(1858,6494042131851214160008),(1860,783720904035377307),(1861,626464157218677832465591206033),(1862,88520954216476),(1863,1031427681043259561),(1866,6678405983748827086872),(1869,1477227411719389189),(1876,1139516820879122594),(1879,9445602262733498425506),(1884,15089819494548301324294),(1888,32039855016569794759639046),(1890,1477231810236170308),(1894,84122706968597),(1895,11363685274753373192237),(1896,122115602804986445734354997),(1899,2535563671855448907461402336337926),(1903,24026341483),(1904,7121294490099581730973),(1906,70427898747191049426509972),(1908,118759537975444),(1911,9076622342513583399060),(1913,136351724003460),(1916,91815060062230),(1918,1121482629146919060),(1919,1121531562515169449),(1920,28723593278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a41ff8c190ec5 0x19ac5fe801b117a 0xd404384bd00e2 0xb3416586d6806b) (w 0xd601a806a80e3 0x1ae29b85590b01 0x1462043c3a51075 0xd5c6f74187830e)) (q (w 0x48468b426b84d6 0x11463358d7687d7 0x25fa301c49f0afd 0x135a3f5c1010966) (w 0x85419c481d8072 0xe743704861842e 0xf2c21783ce8dc3 0x2da435cb85085f))) (q (q (w 0x6e60c081b91b6a 0x2840e848a5835e 0xadc14048e98abe 0x23ce24c85ee91e3) (w 0x1fea47ac2cd1709 0x6e247dc5410a92 0x1b520dcc08b03d2 0xf4247ec35906ce)) (q (w 0x23ca47ac3cb11ea 0x23ce6c884430ba6 0x39b2492c4670821 0x9a643588f504d2) (w 0x2a22435c2e7060d 0x127c6b549298202 0xc3414283d09267 0x3a240e7493d86c2)))) (q (q (q (w 0xb162458489058a 0x122e1b082cd08ed 0x115c009801707e1 0x38324a3c40d0816) (w 0xff621e843b07fa 0x5a4a5c1dd18b9 0x11542f849558306 0xf161d383a1078a)) (q (w 0x1f3433a869d01e9 0x1a760f28e8a81eb 0x2da4b2c2cf0f65 0x104467049718136) (w 0x25fe2e78afc92eb 0x88a4c1c4b1099d 0x294c66140238046 0x185c19a422382b6))) (q (q (w 0x17f408d498b8c12 0x1e143008a1b064a 0xc9630784ce8237 0x31723c2c12b0445) (w 0x331c4ba498d83ae 0xbac6e349758a82 0x46e095811a9327 0x37d24ddc0c70231)) (q (w 0x35d419149bd955a 0x25d6307897493c7 0x25d24fec60f19c1 0x27fe2a083c7101a) (w 0x3402228c60508a1 0x23fe282854111fe 0x32cc32d859d13f9 0x115c1fa49fd8a82))))) (q (q (q (q (w 0x196c4fe8450941f 0x1e52228c5050a82 0x180467e47958eae 0x2846622861893fb) (w 0x1b4e43a85f90da5 0x203a192c3250cb5 0x43c7774875961a 0xf2c166839e9457)) (q (w 0x26ac6754a3187a2 0xe8c3d049ab8a96 0x1dea1d1ca3111fa 0x4410982151b96) (w 0x36023d0c0150016 0x23f4518412d825a 0x10d401084089463 0x136c2d740218876))) (q (q (w 0x9c2ca44db8bfa 0x28d633f88fc9467 0x1d4a51ec0d711f9 0x1b42014a61822e) (w 0xde406b8a308807 0x10945534a6b83b2 0xc7c2da4a6d8252 0x386c331431f954e)) (q (w 0xc7e4d6831e94df 0x29be4d6890314dd 0x29f2135c2e704d5 0x1b1c365800501ae) (w 0x1b1e4c687b2800b 0x35e06b8a7d0cfd 0xc8a365c46f0fcd 0x29ce30084db1822)))) (q (q (q (w 0x2d8a53cc3a112c1 0xffc2184a7b822e 0x12bc27c84ec8863 0x217c620888494fb) (w 0xe742a786669503 0x259a544c3330c2a 0x231254ac8c509fe 0x21cc45a8a950cd6)) (q (w 0x2a761ff8bf6952b 0xd5454e89c51791 0x120c44d88bd1156 0x20546aa871b0b72) (w 0x10542fa4aa385de 0x1e444d685af1dbe 0x2124551885f1882 0x23242e185c50b82))) (q (q (w 0x17d646284ff1b56 0x2a8e27f861f1a11 0x231455185f51109 0x17d643988b5152a) (w 0x193a54ac2011989 0x15742fa4aa387fe 0x53c19b45f5916a 0x27542614aad873a)) (q (w 0x266630e899893ab 0x310255ac69b0c95 0x148407a4ab98b9e 0x1f3433d871f0e86) (w 0x18c41728d2a81eb 0x180e2af8602958b 0x10aa565c8ef0ca1 0x2452566c4f30ac6)))))) (q (q (q (q (q (w 0x94c6aa4ad58276 0x1dc39282f70672 0x187409d8ad500fa 0x192c2fc871895ab) (w 0x1c663c8841b0ba2 0x16a61d5823d0b51 0xcaa56bc25b0c55 0x2e4a195c6ab132e)) (q (w 0x128a575c0ef19b2 0x7cc2be8449089e 0x345a57bc5370b02 0x59643b82e502ca) (w 0x186257ec2c30779 0x216a57fc2170432 0x2132582c859006a 0x210a584c8331126))) (q (q (w 0x3144282829d1126 0x7d43378b090c3a 0x224e4128ea8853b 0x2f8a584c75717c5) (w 0x53c4e14b0d87fe 0x2c3258ac31b1d52 0x224a58cc7130eae 0x224e14e8035162a)) (q (w 0xa7458ac0351089 0x19bc56c429d9126 0x2c94449884c964b 0x173c4e9429d853a) (w 0x24bc3ab865f098a 0x6c401980969127 0x2c5442140978366 0x209401a882093a7)))) (q (q (q (w 0x2c9601a88b8962b 0x2cce24380130855 0x2cde3378c471099 0x35ca5a7c4a11cb1) (w 0x4c00b845707e2 0x2d762508db51ad6 0x10125bcc55b19dd 0x2dee59b866f04ee)) (q (w 0x2e4257bc55715ed 0x311c280820f1066 0x1012107c2050cde 0x2bdc5bd820f08ae) (w 0x83e2808b370cde 0x156c2c284871b59 0x19bc2808205041e 0x57c00e815a841f))) (q (q (w 0x8fc212811a803b 0xda41ad8da8884b 0x2ea400e868088af 0x1c0438288eb0d4e) (w 0x129c6c68b0c8cdf 0x251c29f84ce966f 0x2e0e08a8ca896f7 0x2e26305861709d9)) (q (w 0x2e2e437803510d9 0x2b562858ad51085 0x2e36100838907bd 0xf1633183c502bd) (w 0x21fc33882df116d 0x12743df81f3078a 0x1e9c2a8888d1962 0x280467e85f90ece))))) (q (q (q (q (w 0x2b543ee8ce90ed2 0x1b40348680878b 0x33f46838443078a 0x1d543b98a0116a6) (w 0x2a9c3b485510d46 0x22346748c9f139a 0x162c56a87dd1156 0x154c47943c58836)) (q (w 0x100c3698681116f 0x1d9c50f87730f4e 0x4a46748769135a 0x106c1e28b91824a) (w 0x1f7445488ab111a 0x100a1e2c84315aa 0x16bc5c9c769143e 0x17ec55c85ac9733))) (q (q (w 0xd9418683070436 0x26f617289bc9573 0x2614473890d19f9 0x38c1bc86a50d46) (w 0x11bc25d8b14921b 0x85c1388d0e962b 0x1d3a5d0c27d0426 0x440058015165a)) (q (w 0x2eb640d829a965b 0x190c5d68ba1101d 0x4400580150e4e 0x16e43904b2d965a) (w 0x2cb425d8836975b 0x18741268860965b 0x4400580150e9e 0x2e8401a8808977f)))) (q (q (q (w 0x84c0088217062a 0x20da596cb2d104a 0x1c9c5df829b162a 0x20cc59687711036) (w 0x1f3c00a800b0022 0x2c00a8720965b 0x12846814ba18022 0x2f1e2308ec4977f)) (q (w 0x21d25e4c4651bd5 0x15525eac35506ca 0x12842bf471d8e3a 0x135c28d865097af) (w 0x10d22c9c3f90b26 0x16d25efcc370832 0x130a5f0c23f083e 0xb7c3d04be38956))) (q (q (w 0x174458c843c8f43 0x3034391849d07fe 0x84c008800b002a 0x2b5c0b94b19842a) (w 0x1f3c419861b0a06 0x31c458c883695af 0x19c419861b0a06 0x8541098ad704ba)) (q (w 0x1dea56bc7cf165a 0x2c00a8ad70f42 0x1c8459687cf0022 0x543a38b2d03da) (w 0x1f3c00589bf0022 0x186c56687d88f43 0x1f3c45084fd095e 0x1c9400880150016))))))) (q (q (q (q (q (q (w 0x543a389bf0f42 0x13f63e780110016 0x623d0cd350031 0x11fc3d049bf86de) (w 0x44005801501aa 0xf9412d872088ff 0x2c543388d0d0736 0x20cc284820d02e6)) (q (w 0x44005801504e2 0x1f3c0f682fd04fa 0x34343e7420d965a 0x1824605439b965a) (w 0x20dc6ad85b908fe 0x1b7c58a86711016 0xb94005841b154e 0x1f3c2848b2d097a))) (q (q (w 0x4400580151142 0x83627e820d0242 0x836106839b1065 0x2cdc2e5854f0591) (w 0x1c8c2c585d107fe 0x106c1cd85b9031e 0x20b4008800b002a 0x2e8401a88370f9e)) (q (w 0x13f459687cf03da 0x836419820d1042 0x2a9a164c4870855 0xe6e481893f1892) (w 0x1d3c1da824d0665 0x440058015041a 0x83659687cf042a 0x856407838710e9)))) (q (q (q (w 0x2bfc2f4844905f5 0x1294414861b0b56 0x130c511874707f2 0x1e5c49b89010992) (w 0x2c00a827115f2 0x9dc10c82130022 0x35441b852704fa 0x345461088751042)) (q (w 0x2cb410a8833062a 0x83440782170f9e 0x84c557420d8426 0x9c42d385e90432) (w 0xb4210ac2190426 0x85210cc6990dba 0x9de4148215975a 0x1a6a17dc3a917f1))) (q (q (w 0x175c46d44498756 0x29c4660447f87f6 0x24fc1458d7489fb 0x1e9c6168cbf0c96) (w 0x27342a8875711de 0x4ac64f87630ece 0x33a4318820d0b16 0x1874412874f0836)) (q (w 0x2c00a8ae512fa 0x1744416881b0022 0x10c22e5cb15106e 0x20b4253804d01d6) (w 0x10c456c87468863 0x208458a88370ba2 0x4400586710b96 0x1c8c405820d002a))))) (q (q (q (q (w 0x10c6008800b002a 0x8522e5c54309ad 0x440058431162a 0x4541cc4215802a) (w 0x85c1388875062a 0x854407827d0426 0x5642f8421785fa 0x2c320acc5d10c62)) (q (w 0x2cc4138c7970eb2 0x85c4108bd50c62 0x2c00a82150e4e 0x85e41b85d10022) (w 0x375c481839d17f1 0x13c3c8861d1c82 0x2cc43a782a9059a 0xa6c3b081591232))) (q (q (w 0x20b440d84cb0c62 0x5410a872706ca 0x85c3b880110016 0x440058015106e) (w 0x44005801504ee 0x14d42c04215962a 0xb3c0ee83d0842f 0x9f62a18b8284ef)) (q (w 0x2c00882151141 0x26942ca4011802a 0x8562fe851b002b 0x13b2218c14f0125) (w 0x22842f4c61b09fe 0x441fa83f30aba 0x140409e89a88dbb 0x1f3e28e864c8f43)))) (q (q (q (w 0x165240dcbad13cd 0x1a44c9482d885a 0x57c00e8ba90646 0x11fa377c6a70dde) (w 0x3a433f447f8a46 0x2bb445040e981b6 0xfcc2ae85e890eb 0x27c1c448db87ea)) (q (w 0x236e00888da9327 0x133a4d2c4f9099d 0x87473449a98a86 0x279a538ca9f06da) (w 0x2a6c5f789e78b72 0x14143c884cf0a36 0xfdc3948631154e 0x20ac3a9812b0836))) (q (q (w 0xbf438d804d0e4a 0x1b745fd83f107ea 0x442298447089a 0x1c6c026872508de) (w 0x113436e8bfb05fa 0x20ae0088453088e 0x1c8c557c23b0ec1 0x306c2dc836b066a)) (q (w 0x134c6aa87271886 0x11bc2828b7d0e52 0x1d3c30e82ef0c32 0xfdc02687251056) (w 0x2fec1fa83f10e36 0x114c223844d0dba 0x134e39082fd0022 0x245408f825b1441)))))) (q (q (q (q (q (w 0x6c3168bb702de 0x142c0f78721031e 0x134c38d812b1afa 0x48436e8bfb097a) (w 0x442298447089a 0x162c3278018823f 0x2edc3918b7307fe 0x1c6c0c7801b19ea)) (q (w 0xd439484d30ee2 0x111c22686dd17f6 0x1d3c390801108a6 0xfdc40d4019823e) (w 0x1b745fd803507e2 0x442298447089a 0x166c1818a44823f 0x24bc3ab88ef1132))) (q (q (w 0x25dc391425b87fe 0x129c3948019023e 0x113436e8bfb006a 0x1dc40088453088e) (w 0xbfc325401989a6 0x1d5c47786d9197e 0x17443188ce90ec6 0x113436e8bfb0b16)) (q (w 0x1c8c269877108a6 0xfc4223864313ce 0x1c9208fc3f70022 0x47c394801908de) (w 0xbfe2828ce0823f 0x1c6428289a9137d 0x33a436989ad09ba 0x1b745fd83f507e2)))) (q (q (q (w 0x442298447089a 0x6439284d30ee2 0x1ca41fb89e70e46 0x4422383f1023e) (w 0x441fa83f105fe 0x6639080190e4a 0x228208fc5070b95 0x7bc34a40198032)) (q (w 0x156c03042ff8abe 0xfc62ab80608607 0x23621fbc5f909c9 0x1b5a223c5f90bee) (w 0x11361af83710d16 0x1d1a223c4470c91 0x1d1a229c0fb0216 0x3592269c135027e))) (q (q (w 0x1f43a344dd820e 0x13f4471459b80ee 0xdbc57544fd894e 0x141447f87bc8b97) (w 0x1a5629489608c33 0x1b6609180d71461 0x2d201ec03d1039 0x57a38cc0bf091a)) (q (w 0x16ce034823f0b66 0xdd65108ee106e9 0x1e6418285fb1661 0x32fc3af875b0d22) (w 0xbd4140471b8ba2 0x12c0af474f9c6a 0x33c0d6404b80d2 0xdbc18640cf818e))))) (q (q (q (q (w 0x14d464647bd81c6 0x1cb60f1872c9037 0x20761b581db07a1 0x13141aa85fd0029) (w 0x5649787570b7e 0x1342133c49704cd 0x42408f482b8a76 0x12cc08184d0823f)) (q (w 0xa1c142830c91b3 0x7640718a14850b 0x18c468848ff85ca 0x37b24bbc36b074a) (w 0x1f1442749bf8aba 0x7bc0b9816f01fa 0x4e44f3c46f0a16 0x11bc08680fd0e52))) (q (q (w 0x7bc3e281749463 0x142c51889e70266 0xc442b47c588de 0x47c642817509a2) (w 0x213a018c1fb0a86 0x214a3e2c46f0f8a 0x2d5c4dc485795ce 0x29a432549e782b2)) (q (w 0xf941f18355073a 0x18c42e889e7058e 0x7bc429867107cb 0x2512518c85d13cf) (w 0x20e24f4c84113d2 0x2b5e42f8acd809a 0x2a6a573cc4710b6 0x18c442e8a3114ea)))) (q (q (q (w 0x29d62dc88389463 0x259c3e288511462 0x142c3168ae710b2 0x2b2e56587749463) (w 0x2b9e250849f1c91 0x2c12555c5b91555 0x2bae4328c470f8a 0x36a257ccaab1071)) (q (w 0x17c419f84e908be 0xb1c4ad81210be6 0x1fc50e826502e6 0x17f411d823d0406) (w 0x353463c85b50f6a 0x217c42a880f0836 0x275c3d188ef0c62 0x186c42d87a70ef2))) (q (q (w 0x20e42dc850b0c56 0xe9449f87a50eca 0x19c4429866b10ca 0x29d46aa433f95f2) (w 0xcfe285833f10a2 0x117e432866b15d5 0x13a60ba8033017d 0x434328827110b1)) (q (w 0x80c66681751082 0xb3c41c87b500fa 0x217422f850b0ba2 0x1b8c6314271867e) (w 0x43408288591082 0x2d2a53ac85d01aa 0x5d403c87b5093a 0x174453a82710a16)))))))) (q (q (q (q (q (q (q (w 0xcfc22f851b10ba 0x2104565881884e3 0x9c410181fb0f6a 0x117c19f885d0ba2) (w 0x293440e42718a36 0x214c3388a30949b 0x9c628d827114eb 0x2c34565c79f127d)) (q (w 0x29f44288859074a 0x105442d8d870c36 0x214c265891919d2 0x21742e882711996) (w 0x13a2138c45f067e 0x127416387b50406 0x153c6528aa9092a 0x20e403e863104e2))) (q (q (w 0xcfc42e850b0ba2 0x13442c427188be 0x2b36566885889d3 0x20643da4af990be) (w 0x1e643b88c7b0ef2 0x21040b78a0b01fa 0x2be46ad88570ada 0x187443e855d10b6)) (q (w 0x2174138850b10a2 0x27a453a4af9867e 0x214a53ac54f15f2 0x153c51889430ce2) (w 0x18c454d87911206 0x216a57cc33f10ba 0x253c3b88c751202 0x3bf40b980d501f2)))) (q (q (q (w 0x24dc57c885110fa 0x62c0fd8a9b0f2e 0x2174138850b14ea 0x20e24a7c631067e) (w 0x5cc07c877100ee 0x21f428581fb1dfa 0x235253ac27110a2 0x1dc44818b1316de)) (q (w 0x5bc59880fd0f22 0x356c42b856d1082 0x29d43f8852710b2 0x142c428861d10fa) (w 0x253c318854f04e2 0x314a42bc33f10ba 0x279c31889451082 0x215c2a7833f10ba))) (q (q (w 0x203c084803090af 0x216a407c8570a16 0x20e442f804d0aba 0x117e22f880f10b2) (w 0x2932407c64315d5 0x21942e888410a4e 0x1ed43f882cf101e 0x1604429820303f6)) (q (w 0xcfc42e850b1996 0x2932407c85908be 0x1ed43f88841059e 0x17444cd820303f6) (w 0x313242bc33f10ba 0x215c158887d892a 0x1744407851b08be 0x203e19f885d10ca))))) (q (q (q (q (w 0x203e4078c471609 0x146c2be8925099d 0x203c57286091462 0x117c138833f0a16) (w 0x50409b8770901f 0x13bc20a884a8ee3 0xc3c42d47718ee2 0x214c33588650ee2)) (q (w 0x2174138845f0ce2 0x9c6407850b067e 0x17c219fc0f91df9 0x268419e445f97e2) (w 0x16c42d7823b082a 0x4660038118867b 0x21423b8c9bb1815 0x1d944fb480f874a))) (q (q (w 0x12ec43248578dea 0x23542378b0491ab 0xb3c65348d590ca 0x253e0ff8586928b) (w 0xf924cdc55d0b01 0x16e442e89a183ea 0x279e33888d51072 0x217c316850509d1)) (q (w 0x279c576885b0ce2 0x8ec1cd49e79072 0x107c21c49f78b6a 0x1414274885a9463) (w 0x2462274c85f09fe 0x1e5c4d68759105a 0x10f2416c58b0f22 0x215c3d24a4d80da)))) (q (q (q (w 0x301242bc6630f56 0x17445128a9b0bfa 0x218a371c85d0dc6 0x2dec72449e793ce) (w 0x53c30f84f694eb 0x1b4034867a95d7 0x2bfe30f8c6c95f3 0x2c160a781e70399)) (q (w 0x264e1ed8993039d 0x1ed258ac13d1aa5 0x9c43e98ae7128a 0x2c6643189e710a6) (w 0x21644208a27158d 0x146c58c85350a72 0x279c429863104e2 0x216a563c86311aa))) (q (q (w 0x15d44318ac712c6 0x140c58a45758ade 0x12bc27649638c36 0x1792563c61b09f6) (w 0x29ba2f2c44f0aae 0x154c38886cf170a 0x216c1fc86d3086a 0x215428285e51306)) (q (w 0x143c2ba849510be 0x21642eb85d910c6 0x155c5638862962b 0x2c5420a841b10b6) (w 0x106c4904b1590b2 0xfe424a85e510b6 0x218c2ba85051306 0x37522bac859162a)))))) (q (q (q (q (q (w 0x240c58f45e58406 0x23544314921935a 0x10542d745758aea 0x260e25285fd09da) (w 0x375a47bc8f70dfd 0x5ec3424b15809e 0x100401284c482f7 0xe9c36b4025844a)) (q (w 0x10c60f28430844b 0x2e5204cc29f0131 0x2c243ba429f821a 0x2c2640c85d10d0b) (w 0x16ba4d3c109134d 0x1bd43b283230bfe 0xe9437f87ab0f4a 0x21742dc8d5510a2))) (q (q (w 0x20e420a81211096 0x18c425785e90fb2 0x2c6646a89e710a6 0xfe459bc7571941) (w 0x29d426787a310ba 0x155c2ad8567126a 0x23542578b190a9e 0x31c1f9456792fa)) (q (w 0xfce5638d1d0fb2 0x46229dc53b14a1 0x159c4314119801e 0x1f6604d80ba8acf) (w 0xb5c16e8389146d 0x159c27d8862946f 0x29462068bea8acf 0x13ec66383f31829)))) (q (q (q (w 0x7fc2bf43f3895e 0x2b1e0a68d3094eb 0x29163ab88ef1489 0x32f2342c6850be1) (w 0x1d5c49783ff0ba2 0x2e1423286ce9633 0x192c32685531697 0x1e746c889350cc6)) (q (w 0x18c436f86911206 0xb4029872496af 0x4f448b4725818e 0xd1c14a88f0922f) (w 0x2dbe533815c91e3 0x185c20a8c3f17e5 0x2dce0a784f109de 0x110629984410a5d))) (q (q (w 0x14be43f836b0ff5 0x14ce0c085591b35 0x28e61d78a471471 0x2dee07f81110031) (w 0x2e0e3ee80350fbd 0x19f634680ef0cf9 0x22ba2e5c4a70b95 0x14fc72c468d964a)) (q (w 0x40c53045358a6a 0xc4c17980188a7f 0x226211ac319046a 0x1b0c33a80e90956) (w 0x19d6034806d0d7e 0xb82530cd511b69 0x282a170c1ef0a16 0xe941b583c91246))))) (q (q (q (q (w 0x129c095873e9247 0x2c960bf81ce8e7f 0x2d1a269c14309a5 0x15844b14b478aba) (w 0x14fe087853e92c7 0x34f2474c1f311d1 0x19ac2284b9583da 0xfc625a83f088a3)) (q (w 0x18624d4c5051351 0x187c5f946198cd6 0x269e28389a69743 0x28e229dc4b10a75) (w 0x334c14d43b38766 0xf4e2a683d28537 0x2c122a6c49f16b9 0xdbc33e4a39876a))) (q (q (w 0x24e0f280928cfb 0xb120fec1fd146d 0x49c2d942c5891a 0x16ce1f48a5c891b) (w 0x5219ec61f0679 0xa64439401581d6 0x219214cc5c50b86 0x2a0251bc7e901d6)) (q (w 0x3400c4a5d8b82 0x2c160c0817d1503 0x1932137c26f16c1 0x22a25aec6330a22) (w 0x333a5b0c8b3006a 0x2eb630f800f0292 0x242a5dbc6311535 0x23c0d9490b86de)))) (q (q (q (w 0x2f561db83b10712 0x1bfa5f3c4150f41 0x2fae0ec83a51ba2 0x26fa5f6c1011a81) (w 0x14040f7817300ae 0x21c24dfc13d0f42 0x2fc643c88671096 0x1722289c5130e39)) (q (w 0x109c0e884930586 0x5f46cd4427829a 0x127c2ad857e8b93 0x15240f4899a97e7) (w 0x2fde27f866b1337 0x18142228d371a9d 0x23c40e744458c1e 0x301654c817d035a))) (q (q (w 0x11e2156c2ad0b69 0x156410b44138826 0x22ec0958c3c842f 0x1e9437a87650aba) (w 0x153c1d286670f56 0x1604234858488f3 0xfb457c8a30980f 0x12a42558bdf0e3e)) (q (w 0x297e52f815c9463 0x22c2469c4a711a5 0x1f144458c0b8036 0x22ec42788c91a1a) (w 0x243c2828c0a981b 0x4ac43c86411aaa 0x213c4648c0d0fd2 0x232c4d74c0b9176))))))) (q (q (q (q (q (q (w 0x2324026858b0fd2 0x2f9467b4c0d909e 0x222c1858355181a 0x20dc464801b031e) (w 0x1fa200dc8c3109e 0x6c45887c51722 0x106c46188a31192 0x22ec4278c0b0b72)) (q (w 0x1d9c67488c28037 0x33f40c7873d1556 0x213c185c4a71192 0x255a445c01b1176) (w 0x164406088790436 0xfe45ce85b919ea 0x1a4449780eb098a 0x1d0439c818f009a))) (q (q (w 0x63e25388c919fa 0x22c444587e9109e 0x1a02445c8bb0036 0x2d4c6838443084a) (w 0x1da42a88a0119fa 0x33a420189cd193e 0x16e443c88c30b16 0x228c464862d12ce)) (q (w 0x106c55387550e22 0x29cc6274aab9176 0x8943314a73874a 0x1e9c1fb88f313b6) (w 0x33a43b487671402 0x355414185b91186 0x154c53988790346 0x1dcc555890f0da6)))) (q (q (q (w 0x228c464841b154e 0x23da112c8bb106e 0x1dac3b386f50f4e 0x8943f44837874a) (w 0x213c44585050f8a 0xc2c458401b8036 0x48445d82258f8a 0x22c2185c84f0036)) (q (w 0x6c090818f831e 0x22ec427830b0fd2 0x1c7c57c83fc9117 0x2d4c2c28d07092a) (w 0x29cc500891319fa 0x1da4201854f0aa2 0x1c443aa89cd193e 0x230c553858b19d2))) (q (q (w 0x18b44b385b910f2 0xc2c3f4888b0a0a 0x213c45188c90836 0xc2e00d81211176) (w 0x150c04581131149 0x1ec432890d100e 0x1f2439481f30906 0x21e46a6814b028a)) (q (w 0x1b4c5538a730ee6 0x6c090884f0836 0x63c45d830b121e 0x22ec00d8121109e) (w 0x63c11287e8831f 0x6c09088bb109e 0x105441b89188037 0x11e427885e90242))))) (q (q (q (q (w 0x63e25784ff0c36 0x243c0c78b4710f1 0x18ac2dc88c315b2 0x213c00d84ff0c36) (w 0x10540a784f2831f 0x22fa112c4ff0c36 0x1a433a83ed115a 0x293c21c85d3092e)) (q (w 0x1d5c50f8b0d0806 0x24643b18769125e 0x20bc51b430b8b16 0x53c4d843fd81aa) (w 0x1cac4d68b6d0476 0x205446d83fd1132 0x8945798617094a 0xc2c20a815510f2))) (q (q (w 0x230c0c788b1173a 0x2324451862b0b72 0x213c00d861b09fe 0x2c3428a8454844b) (w 0x1d6c59e86ff0cce 0x1cac39889ad1206 0xe942c580c51132 0x13cc3c787aa87fb)) (q (w 0x18042fc84a50dfe 0x17543424403874a 0x199415386d5059a 0x39451b80e9100e) (w 0x100c06283fd01aa 0x105420c841f044a 0x63c4588b9d0616 0x243c45188c902aa)))) (q (q (q (w 0x16e4461858b15b2 0x6c27f861b0c56 0x80c73d418f909e 0x26b45f38918844b) (w 0x5ca185cd4d0ee6 0x1f24101807f027a 0x230c0c787e90616 0x2b64315890f0b72)) (q (w 0x213c00d861b09fe 0x77416789f28037 0x60429c8518831f 0xff622a85ee8617) (w 0x2332201c2f71585 0xbc6d344798036 0x3b0214fc10f053e 0x132426184a90956))) (q (q (w 0x17a617789c08a2b 0x2bc2133c4a904cd 0x2072254ce490856 0x36a449a4665859e) (w 0x176c29187e48e53 0xd6c1758d048bb7 0x6de09581b68f1f 0x114023873f01ed)) (q (w 0xc095815f02b6 0x13c54140018002 0x23ac47383270646 0x9b434f80010d46) (w 0xf3c1e582cb06d6 0x4ac3c781b714ee 0x239c4fe83228003 0xc8a001c6a311d6)))))) (q (q (q (q (q (w 0x11647588e71506 0x19ec5a98a0305d9 0x1c041e782cb0da2 0x1e3c42a841b008a) (w 0x217c0008003003a 0x214c1b488510256 0x110a001c8d513ce 0x23bc2eb848116ba)) (q (w 0x19bc50b834f008a 0xf2c2fd87010e06 0x217c00080031a0a 0x279c42988d510aa) (w 0x2b9a000c8510256 0x14142a1857f0aea 0xe4f38853097a 0x2164001854f0c41))) (q (q (w 0x7643da87f115ae 0x214400081d503ba 0x64f3885311aa 0x16e420d884b10b9) (w 0x279c42988d51aaa 0x2b3428280011072 0x613887d310be 0x279c4298d55101d)) (q (w 0xc3c42940038b72 0xc42e88d513ce 0x641c800109d2 0x23bc60084570c95) (w 0x154434d85f10eea 0xe9c1d083e10da6 0x3ae4195401d8c62 0x3de2938922808f)))) (q (q (q (w 0x9420080890051 0x19ec34b80e915f2 0x2ea423f89830d82 0x23bc3b286d10daa) (w 0x8f411f86f5125e 0x1eac3d187a503ba 0x252442b835b06d2 0x3dc2ae8655127e)) (q (w 0x18c430d885510be 0x163c2b3885911aa 0x1f4c4f388530006 0x16e46aa885104e2) (w 0x442d84ff1072 0x127c1f884a8804b 0x1b52014cae70942 0x2f34261808981d2))) (q (q (w 0x260c014857f0a36 0x8fc49788ef0eca 0x24fc42b87a30f4a 0x186c42a885f0aba) (w 0x159c42c88d50c62 0x16e46aa88510006 0x442d84ff1072 0xb3416582710fa6)) (q (w 0x9416787b503fe 0x273a001c9e710a6 0x210466440258a4e 0x355442880030fe2) (w 0x279c42988390b72 0x216427f82710fa6 0x2354000885b0ace 0x1b8c5148bb68007))))) (q (q (q (q (w 0x15fa07bc85d0c62 0x146c2ae81f30052 0x217435987b501ee 0x1f4c4f388530006) (w 0x235427f861b04e2 0x442d856710b2 0x19d42fe88be8003 0xe0b0889900da)) (q (w 0x335a014c2a316a9 0x150c53a40f7824e 0x192c14385f0836f 0xa8e163802a84e3) (w 0x17bc2f982890431 0xbb675c87508433 0x172000c00110c5 0x3ec189405d8922))) (q (q (w 0x291c000434f85e6 0x14dc2a28bfa879f 0xe1e1c3800087c3 0x4a22bc4611459) (w 0xd12181c3f10606 0xd1631c82eb0752 0x3a12248c6090cf1 0x28120fec38903fa)) (q (w 0xd2406944a98272 0x2fbc14087230962 0x724050809f0136 0xd2c14043499052) (w 0x70c04f8bef0a76 0x24404788290142 0x15642af8bee8387 0xd240e181cf0697)))) (q (q (q (w 0x22c048808f03ca 0x206a0e1c19d034a 0xd2624f8bef0822 0x104439180d109a9) (w 0x2441a480bd00a6 0x72c0d581a50116 0xd1c1de809f0696 0x70c1d883b911e2)) (q (w 0x23c0f28829033a 0x2c424940d18122 0x14c24f82ba8163 0x24a40cec7230026) (w 0x3440f2809f0a86 0x70e0c080910116 0x2f2058c0570161 0xadc0588065090e))) (q (q (w 0x70c0e882bd0586 0x6c439181810026 0x2440f285431252 0xd2c04f80d10116) (w 0x150c0d840658122 0x20a4032828102fe 0x1960f280d1011e 0x14c02f82c50179)) (q (w 0x141446040d18e46 0x794059834b0afe 0x2ce03281a70122 0x104425889a91181) (w 0x14c05c849f17de 0x66404881e50396 0x19408087230136 0x2441a580b30116))))))))) (q (q (q (q (q (q (q (q (w 0x2ce048834a80cb 0x5f416e80d117dd 0x73c59281d10302 0x2cc045809103ca) (w 0x2e6414808f0762 0x1c8c31f82f914c9 0x26c5f782810712 0xec405c80a1013e)) (q (w 0x22c048808f1052 0xbe40d58a648173 0xa04391863f0306 0x28404f809b17de) (w 0x22c048808f1052 0x67414040d18166 0x2c940e8818102fa 0x79441480d1039e))) (q (q (w 0x2cc0458091011e 0x2c424f80bc81a3 0xee41408afd056e 0x11c22140b19052) (w 0x198c3d187a91a52 0x230c31886210aa2 0x1f844598035094e 0x27ec09084a9029a)) (q (w 0x22f423d80b104f2 0x21c41ce8883112a 0x11e02088290772 0x220c01a81911185) (w 0x21c403288a90172 0x20a404780d10772 0x72c090814d1166 0x7940238bef0302)))) (q (q (q (w 0x194454808b0122 0x23c06880b90166 0x22f40268846808f 0x2c645987e101d6) (w 0x18c4058832b1e01 0x1f8445980351186 0x72c09084a9028e 0x794023872302fa)) (q (w 0x2cc04580651152 0x1462023c0d1073a 0xd441a680d3034e 0x2fbc14087230972) (w 0x28404f809b037a 0x2cc06880470382 0x20a404780910116 0xa041a8830a808f))) (q (q (w 0x1960e3809f1052 0x235a058c2cb12c1 0x22cc05885530df6 0xf2401388c11022) (w 0x1e9438589b713ae 0x180433187ab0f46 0x225445e88e1060e 0x2c8c186872f0a46)) (q (w 0x230c31783551106 0x26cc4aa81b317aa 0x143c03282831896 0x11c0f2882917de) (w 0x71c050839d02fa 0x40445480cd01aa 0x3fc00080f90fc2 0xa04150841280cb))))) (q (q (q (q (w 0x312c25081b3068e 0x794414810100ca 0x27c050817d008e 0x19462581ae80cb) (w 0x5f402381e50142 0x7941a581ca80cb 0x12841a540b38a8e 0x2cc0d988f10176)) (q (w 0x79441480650396 0x312a032c17d008e 0xedc1c440b3893e 0x6bc05980ba8173) (w 0x7040e280c7180a 0x11c0f2882900ca 0x157c0e7406582fa 0x31c0d78c4b0142))) (q (q (w 0x1940be804703ca 0x7240508c4a8167 0x3460f2817d019b 0x2304438861d066d) (w 0x1f842ae88b30c42 0x3440d780f90196 0x153c04f83811186 0x20a405981cd0392)) (q (w 0x1940be804703ca 0x145c2348bee8167 0x2ec0638489035e 0x27c16b81cf0392) (w 0x20a405988830712 0x1940be804703ca 0x33c06681b28167 0x7940be80650166)))) (q (q (q (w 0x1d44234065808e 0x2fbc050849f016e 0x2ce0f485390a8e 0x3014391807b108d) (w 0x2dc414834b0176 0x2fbc05081e9093e 0x2cc02385390a8e 0x76453140b3808e)) (q (w 0x3f400c40cb86f2 0x12bc5c78599019b 0x3460998018819f 0x34e08981010031) (w 0xaca0a3c5590615 0xeac157823d025e 0x9246568e84825f 0x64636188be8307))) (q (q (w 0x67602a80530665 0x13220d3c63512c1 0x2b543ee41ab93e2 0xc1c06c8dee8363) (w 0x19ac27f8af6837b 0x71e2fd8c408387 0x111a13cc9271881 0x1ccc26242af9452)) (q (w 0x12842c342b39cc6 0xaee2a4865e856f 0x2d04352851b1125 0x24dc70542bd82c2) (w 0xc1a161cbcb0f2e 0xd9430085f904f2 0x71e0e3830684f3 0xd9407582791345)))))) (q (q (q (q (q (w 0x29842bf42798ba2 0x2c0a162c55d029e 0xabe2e88527055e 0x1ff216bc50516f9) (w 0x6216ec7fb006a 0x5d4642813500f2 0x23bc4f6407982de 0x229a09ac5d10eae)) (q (w 0x15244a742f9878a 0xbcc08183168617 0x14246d384d0861b 0x1d5c4778bda868f) (w 0x45460e43498ba2 0x4ac1bc434b8002 0x346068816e869b 0x1f7a0d3ca9f034d))) (q (q (w 0x12fc12d43519a1a 0x96e2e883491632 0xede2e883ff1489 0x161a1dece1f1b81) (w 0x10ca1e2c54113fe 0x1e5c3ac85950bfa 0x1a443ce8bca8827 0x111e258882a8867)) (q (w 0x174452285930269 0xc4c000413591de 0x11a615483c88627 0x41c6378c850db9) (w 0x210a243c5031a92 0x121c000448987fe 0x149c0728a42890f 0x12a61b58b7e8927)))) (q (q (q (w 0x213a006c00d141d 0xf46d344b99cde 0x20f201ecbb3022e 0xdac3fe44b98972) (w 0x4c54044bf9102 0x151c625853909ab 0x5e00b84d489d3 0x5a15bc1ff056d)) (q (w 0x7fc15b8b2f16f2 0x13562508a74856f 0x2eda22fc45f13e5 0x10d2209c5d10826) (w 0x1dd4389849708fa 0x6bc04584a288fb 0x220228bc007160a 0x2c1a28cc87f006a))) (q (q (w 0xedc58c8e8106aa 0x220229dc3ff0eae 0x14a46d4456789fe 0x164e29089608aeb) (w 0x32209c3ff0825 0x49c06b400d8026 0xc6c1f386ef11fa 0x19242248662824f)) (q (w 0xc6c1f3879b0f52 0x240c4cb82fb0c62 0xd8c47f44498e56 0x2a14529873a8c73) (w 0x2b12337c0e700da 0x19d61d2836501d6 0x19ee32589271985 0xeac34bc9590cc5))))) (q (q (q (q (w 0xdb4767864a8d3f 0x24d44828bca8d67 0x1b8e2ae88b28dbb 0x2ae237dc6311431) (w 0x1a4447789b707f2 0x1c8e1b287ab0f46 0x242428d81ef0b01 0xf9239dcb650c62)) (q (w 0x375a39fc671040a 0x240c13f475193b6 0x1e3e08187da84ff 0x28523dac66b0c49) (w 0xc023e4c2e5074a 0x1f4e16685d5043a 0x11e23edc96d1411 0x2bc23f2c035159e))) (q (q (w 0x48402247f18c36 0x19c3b98915063e 0x1ecc24e8b6b0be6 0x20f45108b39058e) (w 0x142c14d841b1016 0x20ea407c0350036 0xc1a12ac80f04aa 0x645ab8b13136a)) (q (w 0x1a2459a80d50506 0x4ec774895f067e 0xa6c2a7883b0c3a 0x19c441e83650da6) (w 0x202c424883f04aa 0x7ec01a801b0a16 0x1b142a8838c84ab 0x20f43698a1d0cc6)))) (q (q (q (w 0x212441f86711a52 0xd400d8631094e 0x1bfc41e433f91de 0x18a441d860b11ca) (w 0x28043d4833f12ce 0x48431884e50e72 0x41c0ba816f00ce 0x142c0fd82550002)) (q (w 0x106c01a801b094e 0x3b402c868084ab 0x1f946ba844301ba 0x1cec22485d90bae) (w 0x15444b381ef1076 0x18c4401854f0aa6 0x129c2858849107e 0x9543f785270836))) (q (q (w 0xcd202cc0350036 0xee452c808b0306 0x19e452d814b1926 0x37630e880b13de) (w 0x16f4076c603128d 0x150c223862b09ae 0xbbc06e433f8a0a 0x210c075800101bb)) (q (w 0x18743e880d5067e 0x111e3698844871b 0x6ba272c54f0aba 0x324c0c08533015a) (w 0x15fc5df85171cb2 0xa5c00e40ad8c06 0x1b4c33189db074e 0x13fc31188450e46))))))) (q (q (q (q (q (q (w 0x146c2918847015a 0x20fc0008a3f04f2 0x18c4338883d1092 0x374272866b0036) (w 0x187419f88430fa2 0x3762858078815b 0x31ec64740ad815a 0xeec12442978a16)) (q (w 0x1c8417b83370672 0x1de44bd42f79926 0x23c3d380b7016a 0xe741dc8055127e) (w 0xcfe04d83370672 0x16f42a180ed1351 0x185c177862b023a 0x3c04d8533067e))) (q (q (w 0x6c4058c9305ee 0x3b614b861d0cd6 0x2a7c47080b10be5 0x154c3c886df0ee6) (w 0x211420d86d30736 0x14742bf82c5092a 0x28fc272851b0a46 0x4421818306ca)) (q (w 0x4440898033005a 0x212441f80ed000e 0x6c3188671107a 0xa5c3e8861d0cd6) (w 0xb1c00e88868067 0x210c05f884506ca 0xb427f85790002 0x20fc01981110226)))) (q (q (q (w 0x20f404581e51092 0x3741c6401d8ce2 0x760f2801d015a 0x74019c66b109d) (w 0x18343098146803b 0x9e43dd88470b56 0x274c3e8883d08f2 0xb40fe80011086)) (q (w 0x44c082803b0072 0x2c1428b81b30222 0x127c2508db509d2 0x22c0f280071016) (w 0x3762a786d28163 0xed45ba8ae90e9d 0x1a4c41d81210c3a 0x3b640580eb184e))) (q (q (w 0x2c7a0c1c13d0fa1 0x61a14bc7ab0ed6 0x20c3c4b50ac2 0xb1c5b542c5870a) (w 0x2ce451087b314ce 0x266219fc6711016 0x441d812105de 0x149c0768c270d26)) (q (w 0x213c19f87ef0e92 0x19c402c80350fa2 0x1b1a02cc41b03ea 0x16143518535093e) (w 0x139455387ef0b02 0x106c0fa812b067e 0x19c416b883b0a0a 0x37f2076c0591086))))) (q (q (q (q (w 0x127c17f80190102 0x2062c085850a6a 0x14d419fc947099d 0x157c2a18080870b) (w 0x1f445cb83850412 0x182431685bd01da 0x210c5728505042e 0x1660fa867100b2)) (q (w 0x16602c8aed1089 0x862e885d70041 0x20611983830621 0x3b633f86c30525) (w 0x87e203821f1781 0x2132119c89b0001 0x8fc044438580b2 0xcb42cb4089847a))) (q (q (w 0x15c164432d8baa 0x1740478a8b016a 0x4ac2538c4e8737 0x9f613e8000880f) (w 0xd9408ac1150001 0x133e41e86430972 0x1854277806309d5 0x2031c14315fe)) (q (w 0x17ac0004107820e 0x74c0cb81d089d7 0x74e1798000832f 0x8e631585a10471) (w 0x246c26b86090c2e 0x42848347007a 0xf411c8da685e7 0x134430b860909ae)))) (q (q (q (w 0x23c405a42398002 0x204c0434347839e 0x168602c883d073a 0x240c37f80631075) (w 0x2b842f9854f0ee6 0x18e02c883d0c62 0x4ec2018c570665 0x2201c50b03de)) (q (w 0x2efc72c45ab94ae 0x7222eac55d1aa2 0x312a0cdc19b11e2 0x2a640cd81b30abe) (w 0xb439080c70192 0x7cc40580bb016e 0x2fc14a82b8818f 0x6a40f9880b03fa))) (q (q (w 0x323c04140c9834a 0x14c0cd40838136 0x7cc40580bb018e 0x14e0648083034a) (w 0x2bc2998a991905 0x128472c855903e6 0x9e44234083893e 0x213c3dd88431736)) (q (w 0x40b3810112aa 0x325c39083810fa2 0x20f404d809f191e 0x156404181fd068e) (w 0x14c250849f1cb2 0x7cc40581a9034a 0x764071893c80a7 0x2be33588ae8107)))))) (q (q (q (q (q (w 0x128449940bb8b06 0x157406e88a6818f 0x7cc05785830193 0x21b2080c18b11f6) (w 0x52c252839d189e 0x26cc0e788a70242 0x31c0c0853d0a66 0x7cc04d81010ad2)) (q (w 0xd1a080c18b11f6 0x145c1c0802d013e 0x22bc00c83530116 0x31c582863b12aa) (w 0x2084250849f0ad2 0x4040c588fb03e6 0x62c47d80ba8203 0x2ee064810103e6))) (q (q (w 0x156406380af0615 0x2bc2c040c98176 0x7cc47d80bb0192 0x89c00040af8316) (w 0x32618880008177 0x2080c3150001 0xcec00041678462 0x6a61bb80008337)) (q (w 0x20e7c3830001 0xc5c000410f821e 0x89e18c800083fb 0x208ec2fd0239) (w 0x3fc00041118222 0x3ee07d800081ff 0x2081c1030001 0x45c000410b8216)))) (q (q (q (w 0x8ae1158000822f 0xe5a118c2ef0001 0xbc400042b985fa 0xbc61be800085df) (w 0x2116c22d0001 0xe4400043118726 0xc5e5178000862b 0x218cc2fd147d)) (q (w 0x1a0c000433b8cf2 0xdf6525800086ef 0x21c1ca070001 0x2d1400043919492) (w 0xe5e5a480008727 0x2252cb3f0001 0x2a94000455994b6 0xdfe1bf80008ad3))) (q (q (w 0x22f5cabf0001 0x2c5c000460d96ce 0x188e5b180008c27 0x233ccb4d0001) (w 0x2eac000468196a2 0x1a4e5d280008d07 0x2239c4730001 0x1e2c00046c596ee)) (q (w 0xde01b80008d8f 0x2391c92d0001 0x2e1c000473b97d2 0x1f9641380008f17) (w 0x21c7c38f0001 0x336c000480f92de 0x206e65d80009027 0x2404c8090001))))) (q (q (q (q (w 0x25cc000481d9ace 0x20a641a8000904f 0x2415c9510001 0x31bc00048359a92) (w 0x3860708000906f 0x2160c2c10001 0x120c0004839984a 0x21066f980008907)) (q (w 0x2428c89d0001 0x2da400045658aca 0x2156595800090a7 0x242cc2fd144d) (w 0xaac000485b9d2a 0x21764b480008557 0x242fce8f0001 0x2ff4000447588ea))) (q (q (w 0x219617e89ba90c7 0x226ec4dd0001 0x2364000427b84f6 0x222e17e89e890f3) (w 0x1dc2449c96b0001 0xecc000477185fa 0x226e17e8a5c8767 0xa6244eca2b0001)) (q (w 0x14fc000429985fa 0x228e5bd80008a7f 0x208cc2fd0231 0x29ec0004235846a) (w 0x17a62f48000914b 0x2456cda70001 0xa7c000482f905e 0x114e2298000853f)))) (q (q (q (w 0x2159c2fd0565 0xc3400042fd8922 0xd3e1a78000861b 0x201ec03d0001) (w 0x2ebc00044918a76 0x1e3e3c780008a77 0x2040c0810001 0x5143a340018b42)) (q (w 0x262458145a18296 0x196c2e7851b161a 0xf0c42246598cb2 0xb2c3504747904a) (w 0xbec61a46a1847a 0x5437687a31752 0x3ac1ff821f0a92 0x162c1728891116a))) (q (q (w 0x18e43fe87db047a 0x127456f48c3874a 0x15f43e0854f059e 0x152c28289ff0616) (w 0x18e43fe88c3114e 0x22ec1d2858f0fa6 0x11bc45d430b8536 0x230e45c88810536)) (q (w 0x26b44cb8c7d1271 0xd5447186df0dce 0x17dc2fc86370cb6 0x10f2464c0eb0c5e) (w 0x7c26484c504ce 0x255c13585b3186a 0x1a4449789dd1752 0x1e8c3d2823f0dea)))))))) (q (q (q (q (q (q (q (w 0x232433188570f56 0x1ff42a4837b054e 0x229c07586390916 0x22d418588b31186) (w 0xe941728891104a 0x19ac440829b1176 0x220414d88bb1172 0xc2406a81ea84cf)) (q (w 0x48412e821b05ca 0x23ac5048d170476 0x94c124426b80fe 0x94e0b983391626) (w 0x7fc15a82bf0179 0x12bc19f42bf8722 0x141c018433f89f2 0xdb410e871a887b))) (q (q (w 0x261447781c68917 0x16ce5658ca0838f 0xd245e780270895 0xd262e888ef13ca) (w 0xcda225c03508f1 0x251a17ac28105ea 0x13e46b9848f1aa2 0x28345e2448f895e)) (q (w 0x80c41b46399106 0x230e30581008e37 0x2ef2464c36f16bd 0x9ce13987c7174e) (w 0x13ce279856b09ed 0x13de4c2892f13a9 0x152c4d5860f006d 0x2faa2a5c311022a)))) (q (q (q (w 0x23561d28d050bf6 0x211246bc71d0cc1 0x230c31448d98dd2 0xffc32788ba91b7) (w 0x22cc2c588450786 0x19c4285882511b2 0x43422987fd114e 0x22044cf8175020a)) (q (w 0x229a327c0070a16 0x2c243ba83ff026a 0x4d611287c11032 0x18aa46cc58b1545) (w 0x1f6a472c5b90182 0x316c43784770cd2 0x239445988d91176 0x114c3fe88a706c6))) (q (q (w 0x41408680390076 0x193c003850b01aa 0x22ea01cc50b1b2a 0xd8c1b287fd0576) (w 0xe4422403b86aa 0x17943e04039952e 0x3540e387751032 0x22ec1b285d1026a)) (q (w 0xe42858c5b09a6 0xaec14d886e8577 0x265c1f684c688ef 0x108c07786e7043e) (w 0x15241f087fd08f6 0x173c2e986570a36 0x1f0210fc2e5116a 0xb1c167869104d6))))) (q (q (q (q (w 0x2c34342875f0eaa 0xffc3ed823f043e 0x19ac62888a70c0a 0x21bc23b88bb0f8a) (w 0x162c28588450576 0x1cda10fc8b91166 0x1264481866317f2 0x1d5416582cd092e)) (q (w 0xffc58686851a4a 0xc425f426b8b16 0x142c41287c5021e 0x19ac2398c508063) (w 0x229c13585d11176 0x224445a83550062 0xc61df88b30a16 0x86c6a688df1b2d))) (q (q (w 0x142c11288db0f82 0x2ec422942258b16 0x174445d866b044a 0x142c44888b504d6) (w 0x4d2112c3a51166 0x89445387c5021e 0xe94459850b0062 0x132c6e74031908a)) (q (w 0x187411888bb0672 0xc44378c5b09a6 0x22cc45c8039043e 0xe745348c408063) (w 0x8ec19c83330462 0x174431884cb16da 0x1cfc1e188ba8073 0x22044598825108a)))) (q (q (q (w 0x3152018c8b90062 0x282437888570ece 0x166c1bb4135874a 0x181c45d829b1052) (w 0x18ac43788810cd6 0x16e46bd83510c5a 0x5542858031108a 0x1d6c65040319172)) (q (w 0x87e1ff8a230e62 0x5d2112c37f062d 0x12c400642bb820e 0xecc199400d8966) (w 0x66c4528c9286a3 0x1ecc24a8cdc86ef 0x119c00684d087c3 0xcc4be400d89ae))) (q (q (w 0x20ea019c643109a 0x20f40ec89cf168e 0x12e43f7851b109e 0x16440583f30a86) (w 0x13c40c18033109a 0x213430d84fb095e 0x1e7454f40338aba 0x60e318869116ae)) (q (w 0xbca1f6c5430471 0x4ac28d87d1021e 0x31e42ff83230c9a 0x1e9437a88ef0eca) (w 0xa6c37f87ab0f46 0x16441e883b010e 0x21343188033108a 0x1fbc1ce8d1285e7)))))) (q (q (q (q (q (w 0x8e401e8115193a 0x213430e8059107a 0xddc42342398462 0x23bc1e58a9b073a) (w 0x20f43d587a30e16 0x8c4426861d00b2 0x324c13785aa86ef 0x198c1ce819b1932)) (q (w 0x150c3f781d906ee 0x22743e882390a36 0x16441e880b0462 0x187431886430a0a) (w 0xa8c6494239909a 0x28424f88e90be2 0x1ecc1ce869b03e6 0x284c4ed86631b22))) (q (q (w 0x1c2c48187790cca 0x1fbc3ce87910f32 0x14d42a1864d08f6 0x16441e883f0a36) (w 0x21343188033108a 0x9dc1f085ee8547 0x1e743cc870b0ef2 0x1a6c201864b0fa2)) (q (w 0x36442a9839d074e 0x20fc33089db0cc6 0xcc4228059107a 0xa8c42686310a0a) (w 0x342bf437785e6 0xc1c0f9860301aa 0x31e46a685ff0f66 0x1e943d387650ef2)))) (q (q (q (w 0x8e40c182a306ee 0x20f441f884905e6 0x1414019884500b2 0xd941f6400d909a) (w 0x20f400684cf0972 0x190c426850500b2 0x1f4465387b2801b 0x16040f781f312ca)) (q (w 0x3400d866b0a82 0xcc4228059107a 0x211406e884d0a0a 0x31d4647400d8066) (w 0x20ec0a1807902e6 0x1fc2019c4870536 0x15fc72c814d0592 0x2fcc2ae8bbf0baa))) (q (q (w 0x1ecc27f861b03fe 0x1b4c6a68845109a 0x149c3f787a70ef2 0x24d43d188ef1416) (w 0x8d203cc00d1086 0x142c0fd8107190a 0x224036816881bb 0x2ea44f08321186a)) (q (w 0xb8c118883b010e 0x212411383130436 0x2140068843107e 0x1eac37a8903036a) (w 0x18c43d188ef143a 0xd9406e87d106b6 0x190c03c83550972 0x37649a883d109a))))) (q (q (q (q (w 0xfc472c84e509a9 0x21143d9861b17e6 0x37445186d31a9a 0x12e41b287a70ef2) (w 0x20f4426864300f2 0x13fc22340dd926a 0x12e40f480dd02d3 0x190c41e884d00f2)) (q (w 0x13fc19e4079870a 0x19842fb884d135a 0x199c043814f073a 0xa3c2f840dd908a) (w 0x8e61b082cd060a 0xf0426385df0be1 0x10741838309004e 0x39fc0b7428f8472))) (q (q (w 0x35407587d10a06 0x1b443b786c1051e 0x1dcc67382390dae 0x13ac06e86df0e56) (w 0xe741d38087029e 0x199c4ed85fb0bf2 0x211442688490cc2 0x37600688430896)) (q (w 0xa3e42284ff1099 0xa3c4268c59109d 0x1e400688430896 0x17c414883c8851f) (w 0x36943e84291859a 0x210c2258845109e 0x49c69d42a3801a 0x5a415b87ef03b2)))) (q (q (q (w 0x1ab43d288490cd6 0x1ecc37a8ba90522 0x167c11e82a3031e 0x21343d38779010e) (w 0x1c2c147883b108a 0xe1441e80dd0f56 0x34421844b109e 0x20f203cc58f00f2)) (q (w 0x3ac2f340dd870a 0x22c08881b4824f 0xa3e24b85ee82d3 0x13fc3f883f10855) (w 0x2dcc04342a38c36 0x26b449082f3873a 0x1ecc0f98bd6860b 0x396418287731a9a))) (q (q (w 0x153c23d84810546 0x16441e861b09fe 0x15fc5f98b4e860b 0x153c2aa81f30a1e) (w 0xa2434c874b09b2 0x35342f985ef0f66 0x16441e84ff1092 0x16041aa8ac08513)) (q (w 0x213c317866b0cb6 0x16441e893f0cc6 0x1dcc481877f0e16 0x13fc3b989ad05e6) (w 0xbce02c883d0c36 0xbcc6a683e10511 0x16427f883d060a 0xa2603c854f109a))))))) (q (w 0x7fc33584b90795 0x20f42bf857d03aa 0xa8c72c430580b2 0x1ecc18284a1093e) (w 0x16427f883d1a9a 0x1e9c3858779109a 0x372182cbf90f56 0xc162a783050742)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121488676460159028),(1,484618588364562009499029939574719148924948),(2,730469250420861735095045865478),(6,1745064),(8,163),(9,119860593524871),(10,8458398706495535794414775813185561),(11,14631420108),(12,9798992004),(13,16913473660),(14,77682671213039733154390149),(16,99143871261569238558179398),(17,1315106069726666765),(18,37782068102216657152507933),(20,130302598029444),(21,7674638256168252850309),(24,14362550358),(25,41376602901644892985745152840389599297),(26,16979255381),(27,564567156693471044645457993780),(28,9076622325468669714497),(29,77379960282356661709414453),(30,990910679572586548),(31,59243416400319521383055493),(33,136350783955029),(34,15237402456538739040278),(35,1026907036435193956),(37,1261029338288168967),(38,761166616981053492),(41,485329623343659017569263820932),(44,16711688360),(46,1630351),(48,9076798002144061571207),(49,616559429491235207428732223536),(50,8412422443576889213028),(53,1153060607526371488),(56,1842030526073356337),(60,125908846706782),(64,1031430429486719028),(65,96725429056282854917644313),(67,100066832949311),(68,2150145887743171673261244556714005),(73,67102135271651103778979985),(75,544755279439118145865691381904),(76,918838238302544004),(86,5213195817592598492371656471879700),(87,1139527264494559316),(88,7896147808239322538117),(89,1026942221612621924),(92,869299744127860893),(93,95119098552372),(96,1112516666678870180),(97,1270064574820999191),(98,53881573171255),(99,981901281026252884),(100,103366039732276),(101,19647332181191590783664148),(102,959350843269759108),(103,9335025397028340572294),(104,7969714099905478312068),(105,117108525670534),(107,1002816059063645395572853194758),(110,1376320),(112,1153060607123234868),(116,14942245541958624911366),(118,51177306289149382257757807293560307716),(121,8560320698774942154901),(122,20771337599837721755763337266649415684),(123,1261038133911388167),(125,84122639949876),(127,86321663205428),(128,97867541938228),(129,117107988783156),(131,86321931657268),(133,84122639835188),(135,117108257234996),(136,86321663090740),(138,117108525670452),(139,117107988668468),(140,702645114753835061),(141,391851654179504153),(142,7822104116319625445429),(143,117111142981785),(147,10330559522983360274449),(150,14647106643980540108804),(151,15681344921747711213615),(152,67102467358088673363148942),(154,35737819324454),(163,137453652033693),(169,391858251249369095),(172,68726255222832),(178,74960115813791545119973398),(179,95118292983860),(180,66497856775238581174181940),(187,633900261706276086060728647765),(188,14094924829706951254067),(189,68627115144758503900436649918075142163),(193,765084727121329560131620798517),(194,9224227824150620029075),(195,1126020867820282043),(196,67103426489689768914469006),(199,1441187618577653777),(200,122114642317775470844084228),(203,8191210138977971642510),(205,1107989974219931700),(206,104465886683271),(207,864775251229179968),(209,9187302802008508219542),(211,517249969381982002508687944186045084901422),(212,106115557187636),(213,1481734860644581396),(216,1121512867729408024),(219,8191327263358501232785),(220,5792975780109901430917),(222,6247229765882061438279230744109062),(223,136354274590877),(225,139104932815063),(227,126035128867268016761905172),(231,106115557072948),(233,12013690932),(245,761192459732680849),(254,846774597487591476),(259,837764099563708551),(260,1153042465383112864),(261,7969754636150751002757),(262,1335320),(263,139102650900633),(264,139102651064468),(266,881490688558545325553915420740),(267,1153041915627348128),(268,111225086474612668952330256),(271,563005484933226516),(272,1315079681447600132),(273,18135916674775919785852948),(274,9334876755697360715828),(275,103365100077108),(277,92919806599220),(278,125905424130100),(280,12282388532),(281,103366039478324),(282,1031427678694064180),(283,28412155116929533650141204),(284,13578190782673145184301),(288,1324087980348203014),(292,95668787273862),(293,27716763718),(294,84122774044726),(296,68726255239228),(297,4990049707845364480756481860509846),(298,9187235239766686097493),(301,15385147562958229372981),(307,7896071201958834642969),(308,14906410421716555046944),(309,32644908294248910180327486),(310,1806001728584532012),(311,1135012671898640540),(312,14021182889409796472877),(313,614076596539639133972722679824),(314,1301598570319036460),(315,1441187618913198097),(316,4612140928723359014937),(317,959370086669557812),(318,118211795460148),(319,27717525629),(320,102266259734690),(322,1387137825576951828),(324,8449599695885770899502),(326,1153027620096802978),(327,24696946767),(328,1657500589095370797),(329,762659319474357768217977626628),(331,28991602750),(332,1878101107352944693),(333,68723839262773),(334,16980123831),(335,7969952790684990742580),(337,136903896260814),(341,58035486799474759088373812),(342,196817279508527),(343,563005484463005721),(344,9445854484106256318617),(345,841868142201076057502747377717),(347,9445723876418997428369),(348,7084401006900166230069),(349,7969714102104837128244),(350,42540427780243015090040092231427325960),(351,515040184249637175666559483956),(352,972894628842987572),(353,4612140929824212877332),(354,106115556941876),(356,14027382918),(363,136903493427383),(366,1139528367697264668),(368,136901479833736),(374,12949997181997993336838),(375,12550823988),(376,103916399468596),(377,13614818644765420740776),(378,74355948493302104738513046),(379,1107986124922470532),(380,9187505487084369928276),(381,25636069431),(382,950360136756658228),(383,113809923711111),(384,59380406288420),(385,9076770979996205940871),(386,990910126796562491),(389,5192913417355649726938252042477593),(390,959370085729984564),(391,68726255444033),(392,139100905775156),(393,103366039601204),(394,139100905906228),(395,103366375276596),(396,58034638010511503456116761),(399,1860034479557959735),(402,77380587498748243787415740),(404,24093081694),(405,15827698275141298602004),(406,1657520382720884781),(409,104465886920854),(413,1107986123714625588),(415,8449599697538193727694),(416,1121522214250029209),(418,1878034033922203674),(419,4503162922312920053990337025245320),(420,8458074321772828788305047134240797),(421,959372834509135924),(422,84628017399257081986621460),(423,103364361871412),(424,69218124440399974285623348),(425,1139548161389854877),(441,262462633392378466706752110620),(442,1153027618821652637),(444,10330469431197724491796),(445,77380587539282836839481501),(446,7084401000295847854108),(447,1139514621251829812),(448,1139514621251829917),(449,1139511321575858228),(451,139101174472756),(452,869298643609600157),(453,9445872513899338244253),(454,616549454119193417213159809045),(455,1031424931592904756),(456,851275997957562420),(457,103363288014900),(459,7969952822025031721012),(461,7342596869989313257617),(463,14905446628856175190060),(465,122113314174702019078783005),(470,32038895686787773938122796),(471,869299743725289634),(472,106115691282594),(473,8449478085502699847732),(475,1878069770868924476),(476,105015642783906),(478,484580037223544979833145699940831389499438),(481,139101174309026),(482,9445872501803837989024),(483,9445872513899271258321),(487,869298643609600052),(489,77380587431177754084917405),(491,68726255444053),(496,8191345279403593179152),(498,1153027618217369701),(499,1491011),(501,1396198901975277621),(505,9187478468785342161058),(506,950348591616016516),(507,1540298698364862486),(510,911154397611759415835708833838),(514,9445872482559229968537),(515,391859900986613785),(516,11953940565911115702276),(519,116561924366468),(520,125358017388676),(521,68726255485013),(529,11363577191111229612061),(530,47832447000583),(531,67103316025426146988507271),(532,14362984647),(533,13826056326),(535,122113314174702019548717088),(536,67103315912816914985099409),(537,169882935926844),(542,959355791609110676),(543,9445872502350774812829),(544,1567320846287667228),(545,15053020595190753755202),(546,1130525566757953741),(548,12581242458806910828599),(549,8322211925),(550,8296451425309334873987295448899613),(552,1139547610292068540),(554,32946955232168386186657838),(555,1711436586065436741),(557,4612235513113841639501),(559,486424497575297056),(564,11806208975238779494439),(566,1153060606586691772),(567,16980582613),(569,9445872512250003554356),(570,9113736533434378256436),(572,2064508),(574,228705666981956),(575,1711554783766814797),(577,959367337286344756),(578,15680155845003858984974),(580,116559507660869),(581,68726255165485),(582,247725469443760135),(583,9335160512713877790870),(584,1878069770868924468),(585,37783433354946641343520793),(594,841876607301413147960312102964),(596,4612077878328575631385),(598,1540278906014343187),(604,1135012670489198653),(605,16980582615),(613,197370726621249),(621,196818957426771),(622,707149264204136500),(625,1711436585126027349),(626,1826984),(628,14832746653),(629,1121500773102043188),(631,999917878962077846),(633,9482734457606637142166),(634,139104933036185),(635,15384998935372755279892),(638,26297272838395678129823769),(649,6896281737245057883437319374520340),(650,102762605791365006471888902),(651,544756791260619565993779429509),(652,1139528367697559616),(663,7822284264151601283133),(664,999917329071923353),(665,986374640124436622),(669,8117540287063797243956),(670,139102919516317),(671,959348643239198744),(677,9335079439120800653364),(678,9335034404227326812244),(684,97868145918004),(690,1031424930250530868),(691,1121515617112473664),(692,76169411045731338307141684),(698,20771337604794015790745954374455230493),(699,9482621868161883078792),(710,1868003),(712,1153058410315161769),(713,20771337599837721755952508793843449885),(716,139102651064453),(720,963870935705747542),(722,292768062317445137),(724,67076987740207),(729,68726255288382),(735,15384967400829514850329),(739,118211795878045),(740,8191061516341776359566),(741,4612077878327770497053),(742,19647258394216945212882952),(749,4612235513112969232461),(756,968374536339898420),(757,841874185760249485565018914868),(762,7181353014),(774,1107986125392363572),(777,7969795168547397214260),(778,8191327264456335212694),(780,139104932765844),(784,4612109404625479065625),(785,1031422181135917108),(794,1711436585125765173),(796,107602810525759462613622848),(800,140754200363191),(810,562985691576197168),(812,633901773896424095159414923289),(823,3726481021159518445573),(826,4612068860133533720601),(827,1878122546353291284),(828,124807187562548),(829,37783433354932895636430868),(830,68725181423645),(831,1823994134176776196),(832,124805576818740),(833,1117010918040322100),(834,59380406452272),(835,15385147558008749203476),(836,549700692219197857197966205078),(837,1720577375983206447),(838,139104865665236),(839,1751958533056086060),(840,3547445),(841,118208037281844),(842,20771337599841348607198328976205774877),(843,67077457707070),(845,37782953658532082238308398),(846,76472675441733133644497041),(847,549498533536260143),(848,292764215704674336),(851,3449113),(853,3514649),(854,3547417),(855,3318043),(856,3350811),(857,114859316620756203868667949),(858,3514653),(859,3547421),(861,3318049),(862,3350817),(864,3252517),(866,126037453125510951858634804),(867,8412517030714137452596),(868,3252519),(869,139102516346904),(870,7220787912409933663549492291813412),(871,14942340130748496445506),(872,1783483730447679532),(873,770135),(874,1819512527466643500),(875,1842030525603495980),(876,3568500365629460897857599763771208290642616326),(878,68726255501372),(880,1107986123713929267),(881,125359291662422),(884,1153058409174204585),(885,1116978473857425461),(887,69952773377026010453851045877095014422),(890,3547447),(891,1896082519909613618),(892,779215654804922503),(893,4612172442924828983328),(894,999905232430629017),(895,210014908719159),(901,3547457),(902,3252549),(903,3318109),(906,22079701072),(907,3481929),(908,7637744768020833730696),(909,972861641883426868),(910,32040039506532928642973762),(911,14610298737421724516418),(912,92368775725188),(913,1026939476591665204),(914,954846144130785364),(915,864771401797632064),(916,7748189985644503742582932820574252),(918,999920074092650643),(919,4612100396326712680473),(921,1026920776303419446),(925,77380587498732847335899188),(929,119688268305299409180672066),(931,139102583791702),(932,756690509506453525),(934,1580821747216007212),(935,74356059173766546995822742),(936,945818228946570266949900886022),(937,684627416702812184),(939,3416421),(940,3449189),(941,3481957),(944,68726255222822),(946,3449191),(947,3481959),(950,307042076661112988414421516332),(952,4624924244112600370573806167687221),(956,3481969),(957,657604719426961424),(960,1860053722890649650),(961,55313964661118766353457176),(962,26296350433634148407255060),(963,1134992872366907445),(964,51177427936563469212387987540404125700),(965,1121500773101920308),(966,136354073264332),(967,117108995416116),(969,25569361968),(970,229259248238693),(975,3137893),(976,14430027929),(984,9445732885816738578577),(986,1139547611433074904),(989,138554371571901),(990,11363757328497979400217),(996,2398346975800010735636),(998,548888),(999,14020088513048997437500),(1001,55529699713069),(1004,7674638256168252833927),(1010,9445759892563914293264),(1013,1139529467276009619),(1020,999917878961823879),(1025,549490837424848966),(1028,689132665597231156),(1030,9445872495206566863053),(1031,9445872513898734166068),(1032,136903627784342),(1033,990909030103982132),(1034,968374537145360519),(1035,136349105725449),(1037,1031422181739896884),(1038,1031424931324395572),(1039,15053034108739421585474),(1041,1121515068900688019),(1043,990910129816936500),(1045,135802303709236),(1046,209464213676113),(1047,824251650474549300),(1048,563000535318634528),(1050,7969961801733610037300),(1051,7969714099905276977204),(1052,7859209280796557885492),(1056,8117526774614707970100),(1061,68726255304769),(1064,135802303840308),(1065,76473819180403598176731188),(1066,74356059200793092361044020),(1067,67074370494502),(1068,702645110458195989),(1069,5608481308422950846488),(1070,103364630306868),(1071,1031427681043161140),(1072,135252212474006),(1073,9445854487954815524916),(1074,5756068781163868618805),(1076,15906668685),(1077,1387141674538803220),(1082,968380032555729028),(1084,990910679572701236),(1086,114907354595420),(1091,562985691710455856),(1093,47152719074377912071675957),(1095,47834460373014),(1097,117110606028852),(1099,6493974569610130817105),(1100,1531279404348096532),(1101,14020390255875379257397),(1104,136349240836228),(1105,86321663098932),(1106,1031441424602669108),(1110,116009483796532),(1115,1010274538049924576746314326082),(1119,107605171299158485925003268),(1121,135800693096500),(1123,14020088513048594620445),(1124,14020088513048594522141),(1125,15385039467769401614361),(1127,745559),(1128,626473226892776360596723966005),(1129,391859901388996628),(1130,19647258425742142872952854),(1131,945823066162643891089882841154),(1132,563005484463202333),(1133,9445854480804768546868),(1134,14094852755069543628822),(1136,11363577188362718978073),(1137,11363577188362450542617),(1140,113812205387921),(1141,3383607),(1142,18740379584583234373206036),(1143,3416445),(1144,105016045478050),(1145,1010274538049924576745777381442),(1146,14906410421716555104288),(1148,990910129817387168),(1152,1531274456680013844),(1153,3383679),(1154,3137917),(1155,954847243776589908),(1157,11363757328498918924313),(1158,3210026231940245561366),(1159,141303955292224),(1160,1153060609405583580),(1162,118757524684936),(1163,972895729965277320),(1164,24025800774),(1166,454914145738465302),(1167,16644317248),(1168,27716534334),(1170,125358352932996),(1173,136349710737540),(1175,3416405),(1176,128105990357056),(1178,25636610142),(1179,3449173),(1180,56494705102120269701302147541570387988),(1181,1108004270019068054),(1183,25636610110),(1184,1531292598890307652),(1185,1720442134173589559),(1186,47833118089233),(1189,1261043631469543441),(1190,26297272802364132197343252),(1193,869296994543542434),(1197,837766848812695697),(1198,1116976830227316788),(1199,999899734335553686),(1200,262470492037476332793191841836),(1201,136903896260761),(1202,92368640942129),(1203,140754200232119),(1208,7674566190327542120583),(1210,9335183030162325938380),(1211,562985691240464413),(1212,59848580340445931772117127),(1215,1031448570488528965),(1216,136354073288849),(1217,13208976764344660058195),(1218,3416373),(1219,2793781),(1221,116011228913830),(1222,1261023840260243473),(1223,117110270566547),(1224,7748456756011550802067),(1225,4503172834296305406182343509754001),(1226,1116971878264086536),(1227,3514709),(1229,1153060607325036701),(1230,954851641956925504),(1232,140750441390181),(1234,990910129817403588),(1235,959353042561581192),(1236,1121513419298078877),(1238,3383655),(1239,27918090327),(1243,15384967400829514850324),(1244,68726255239216),(1246,26296424243129542303227924),(1247,14430093465),(1249,118208439959606),(1250,3121509),(1251,1391681012522254396),(1252,37783433282875301464145940),(1253,1445688469291941908),(1255,4612100385331260874784),(1256,7969714102104837128325),(1257,139102583947432),(1259,3449175),(1260,4612077878329515450423),(1261,25636118587),(1262,3449161),(1263,3137847),(1265,51509734994936261081140763764432666646),(1269,11990861078954968186946),(1273,1441187618577842208),(1274,1873531533537984534),(1275,15238622994164391534662),(1276,67073900716079),(1280,3514711),(1282,8412404431376664789092),(1285,208915598639164),(1286,1026926273861558336),(1288,619044376919506660841263349911),(1289,14094753691269427855407),(1290,19647332235247982129446932),(1291,37783433354935644885319712),(1293,26297162157928486757777430),(1294,1711436586065338413),(1295,3514697),(1296,1153027619291414685),(1298,1531279404817883218),(1304,487338849928789141157854662042117690564612),(1305,13134568224772870938629),(1306,2150098845719558013830938960642052),(1308,8191322748762079862938),(1309,1116978479696093205),(1310,2150098845719558013830939430526982),(1312,4612068869479717904404),(1318,1477224662806241285),(1320,8449599695888791535749),(1322,15089828501747556081668),(1327,1481698022776799240),(1333,435607954788752551008007783661828038639622),(1334,227054989811719),(1335,27716673598),(1336,14020912673430744506413),(1337,427889797718532118),(1339,1441220604597878829),(1340,2150158270771006118245676999884844),(1342,1108007568553976006),(1343,972894631594008597),(1347,136904768676053),(1348,14094285368043391729814),(1350,15790975927630359339028),(1351,8449599696438547423365),(1352,1121531562716471449),(1353,136904768675993),(1354,9187478468785409106077),(1358,195720251220053),(1359,1711436586065240109),(1360,8191075030989150511246),(1363,227054990180374),(1364,68726725263408),(1366,1108003718115508287),(1367,91817610354748),(1368,136905708339353),(1369,8117540288163107889312),(1370,7707625171273014369665196663193646),(1371,24696717357),(1373,972895731307806868),(1374,11806479192864883712025),(1378,4611965274593325129748),(1379,9076798001593970188423),(1380,4612235505416387600413),(1384,12544348967910376710169),(1385,1126035162075381938),(1386,1121512867729973332),(1388,17181909207),(1389,180324604715016),(1390,12544348966810663755796),(1392,68725785624624),(1393,68724174864422),(1394,140754200477909),(1397,999917328870719671),(1398,16711868609),(1399,1607853794636169276),(1402,1117010917370028164),(1404,1787965337627672585),(1405,4612068869479717904409),(1408,47834259046422),(1409,12544240884268098887705),(1412,563005483322449937),(1413,180326282944580),(1414,195720318328917),(1415,59380204961830),(1416,7785350250207089180806),(1418,32039153918684608174850087),(1421,77378373722804218773110941),(1422,180325746081860),(1424,1004404981955256466),(1427,27649384465),(1428,1153040265822601311),(1430,12886237208),(1432,1711436586065633340),(1433,119860794851527),(1434,972865490711134341),(1435,229256563826756),(1437,1107986125592977431),(1440,27808430103891370167140360),(1441,1108007568553975958),(1443,14430150839),(1445,2211045118197206648118984216928300),(1452,27918090278),(1453,24025686054),(1456,1139536064413335652),(1462,24025800742),(1463,10330933365181262250004),(1464,1720571882519052382),(1465,108207937653511455197610167),(1468,9445705861470195286161),(1471,4612077878328240087065),(1472,1531305793096966229),(1473,1139528367697231896),(1474,1819512527936544812),(1476,999917878962077875),(1477,1139528367697477686),(1478,9445602264932655841437),(1481,1616847796261036037),(1482,869287647083921543),(1483,9113664467040757555333),(1484,454917443132006405),(1487,14647012062339038109700),(1488,968378385771675814),(1489,3023129),(1492,1396149973036507155),(1494,8191322758109472415891),(1496,118758598451335),(1498,9150557956290641444996),(1499,208915598712924),(1500,1720545485649223727),(1501,24698003536),(1505,3137817),(1507,180326148710470),(1508,269902968529932455462302138396),(1509,208915598712892),(1510,1711436584052072507),(1512,136353871487108),(1513,210014908588079),(1516,1396146124343336982),(1518,196819359768623),(1519,1612468993082908740),(1520,24025423879),(1521,1531274456545263635),(1525,4501298320949949734937),(1526,990910679572783251),(1528,9298185939429985140790),(1530,972895727079120967),(1531,139104932782237),(1535,74961592143371466979074180),(1536,15385147574503235821645),(1537,19647332235236435579551764),(1539,1153043564894724256),(1540,13208868674655000641574),(1545,1616826354777866278),(1546,1121517267924459668),(1555,3394592769463074103316),(1556,27716960318),(1557,7674638264415596716172),(1559,655427),(1560,130307430326404),(1561,2695489),(1562,421967748591690496340042742049644080152580),(1564,2535563671855448907461402672087084),(1565,1117012568382750917),(1568,14020088513050138124341),(1574,68726725247056),(1575,391858251719172118),(1576,139104933036248),(1578,24025980966),(1581,139104932520089),(1585,309517654545131344501353709588),(1587,292766962805800977),(1588,135254360342681),(1594,7969961814377993674887),(1595,74356907868128918732193926),(1596,24025776215),(1597,118757524643975),(1598,24025776207),(1600,7969961801733609947271),(1602,972865490711117959),(1603,972895727750684820),(1608,1121496924476006553),(1609,100616589467780),(1610,9076770979996407218326),(1612,9076653868811560534184),(1616,195721459179588),(1618,67077457821776),(1619,47831977238545),(1621,180324470562833),(1622,97318054715526),(1625,1153060608667197628),(1631,195720318328868),(1632,12617964804669589348377),(1633,1387141674270367764),(1635,990910679573217413),(1640,9150233614644433592340),(1642,1396151622304153622),(1647,202317387800623),(1652,24025800791),(1656,140750441922748),(1658,1153058409173934249),(1660,1324087980348203017),(1662,188022327492630),(1669,136904768684225),(1670,136904768495769),(1675,1396151622304178198),(1676,999917878962151559),(1679,136904768684247),(1680,136905708339415),(1682,486444291670540356),(1689,7121289985950399873177),(1691,1130525566757953671),(1693,11806208975238779346969),(1695,11437373174605322559513),(1702,24696594449),(1704,1108005919353659542),(1706,136904768684215),(1708,972863841443692692),(1709,1153058410315030681),(1711,126035018141776923609833493),(1713,959372833770864776),(1718,1139548160517439645),(1721,139102651064516),(1722,262470492037476332793527459884),(1725,1121522215793647785),(1727,999917878961578119),(1732,911161349304202118524245213250),(1733,14020088513049064382509),(1739,1603336999258464292),(1742,5111741693517791455449574748192925),(1743,100617059377302),(1749,999917878961954963),(1753,25637412986),(1755,9445872513898734256301),(1756,119311306506264),(1761,1116979029519540358),(1762,12876304794493026664514),(1764,210469454010749894714980565017),(1771,32038674285319895036256262),(1778,954848886466486293),(1779,562997787881807901),(1781,262471399174598936929398964252),(1782,8191327264457878585478),(1786,11437373172956055117849),(1787,196819158556719),(1789,1012738318503120915942388940804),(1790,972865490711109768),(1795,24025686067),(1796,990910679707459717),(1797,1531279404482338836),(1799,959372833770766469),(1802,7969952794534355206277),(1806,210014908719151),(1810,15089914069593136472110),(1812,8117414157133615939717),(1814,13826056359),(1827,869299194304921649),(1829,104465886945415),(1836,119860593524904),(1837,202315508850757),(1842,14020088505352482988085),(1849,1540278906819895303),(1851,195719848296484),(1856,1603350193599184932),(1858,6494042131851214160008),(1860,783720904035377307),(1862,88520954216476),(1869,1477227411719389189),(1879,9445602262733498425506),(1884,15089819494548301324294),(1888,32039855016569794759639046),(1894,84122706968597),(1896,122115602804986445734354997),(1899,2535563671855448907461402336337926),(1906,70427898747191049426509972),(1908,118759537975444),(1913,136351724003460),(1916,91815060062230),(1918,1121482629146919060),(1919,1121531562515169449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695955 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c6a683e10be5 0x16427f883d05e6 0xc14144854f109a 0x1114599428980f2) (w 0xbce30784ed0afa 0x2dca182ccf90875 0x4ac53943218c3e 0x1f4219ec059107a)) (q (w 0x210c19ec33d04aa 0xa24422800d109a 0x954421437780f2 0x34144884d108a) (w 0x1ecc4b28ca6870b 0x24c08e838e8783 0xbdc64980ad001e 0xf04405801d071a))) (q (q (w 0xe143e88059107a 0x34144884503d2 0x3e03c854f109a 0x23c0d98053035d) (w 0x103c72c80930302 0x2c4250849f1926 0x202c1e0800f0b06 0xe143e88059107a)) (q (w 0xa24422884d03d2 0x20ec03c854f001a 0xcf441d400f86ee 0x2134421800f0c3a) (w 0x1e41448845001a 0x31344ed869a801f 0x142c0f7857f092a 0x24dc5098ad10fa2)))) (q (q (q (w 0x1e443cb870b1206 0x12e4293864d0f3a 0x154c318800f0fde 0x213402c883d0aa2) (w 0xa2442289d30896 0x210c41f80790a9e 0x29bc3c8400f801a 0x379c31888c70002)) (q (w 0x20f400688430896 0x1740c4400180b2 0x31a409e87a1096e 0x4422861b12c6) (w 0x379c22540018fde 0x14e5d18d4c803b 0x2de409087b316de 0x20f45998e5909de))) (q (q (w 0x13fc603858500b2 0x2b622782a280f3 0x2bec3c889ad1305 0x213c25c8631118e) (w 0x186c05680790cd6 0x16441e87ef09fe 0x112a03cc00d1086 0x1e442280b18952)) (q (w 0x210c02c883d0fde 0x43e88749001a 0x582000c00d1086 0x1d240378d4d1746) (w 0x7cc0f787b30fa2 0x1e60ea800d1086 0x20f20c4c3630f91 0x1394000805900f2))))) (q (q (q (q (w 0x1e602e81d08003 0x18a000c0011099 0xcc3d98965093a 0x15244278501109a) (w 0xce00081fb001e 0x3442182551099 0x18c019884480c7 0x13fc68c40338002)) (q (w 0xe7c20340638ab6 0x130476086331b16 0x3a439c892f11de 0x129c6138cc101b6) (w 0xe3c1dc42898836 0x2114144883b0f16 0x202c424804100c6 0x14e472c847b107e))) (q (q (w 0x152442783190a8e 0xefc3e8800f0a36 0xbda031c00d1086 0xc6430e82311036) (w 0x3c28d8549109e 0x210c03183bf0fa2 0x109414442a3801a 0x212442282a31076)) (q (w 0x14e472c847b107e 0x1524427884d0a8e 0x1f44007851b0002 0xa2600688430066) (w 0x22628a8bcd0111 0x1c2c49788ef14ee 0x215c3d587a3047e 0x21240438631127e)))) (q (q (q (w 0x20ec0068843107e 0x36ac40d8720810f 0x156c27f80870462 0xc6442680630512) (w 0x210c1df80330fa2 0x1524427851b001a 0x151c29c8e5908f6 0x606e800f0002)) (q (w 0x3e2fc8db31305 0x3482019c5d104d5 0x213400085bd0c36 0x36c57c874280c7) (w 0x382c260843917be 0x1cf449787170ece 0x162c253844b0e72 0x2e646fd40878836))) (q (q (w 0x15442a985db0886 0x21c27084ad0c62 0x122412a841b0fa2 0x129c225883f1092) (w 0x34421884d0b16 0x44238063108a 0x1d642448ca080c7 0x16425c86510f2e)) (q (w 0x112c29385d1109a 0x210c0008847006a 0x21e03187ef001a 0x344218a930e91) (w 0x36e043884500c6 0x12e429385d118c5 0x36c27f87b5109e 0x442384890b7a)))))) (q (q (q (q (q (w 0x18c3f7800d1086 0x16404388450c36 0x11ec00b4001909a 0x146c2a285370a2a) (w 0x1661698000801b 0x2031c55f0f61 0xf0c00040878dd2 0x36a06ec83301b7)) (q (w 0x441e140db9042 0x21643ee42558002 0x2a7445e42899bca 0xb4e23780dc8547) (w 0x34ea17bc22b044d 0x2bc3fd834d147a 0x1c04351894b0f7e 0x4ac18d83e7008a))) (q (q (w 0x8f41d280351156 0x11620d811b084a 0x2be1a9865905b9 0x86c331879f1b2d) (w 0x2bc308862f0192 0x146402288a7074a 0xc66237858b04aa 0xc645c1847309e9)) (q (w 0x129218cc46f16c2 0x24bc1ff86c5042a 0xc6434642158eae 0x183c40987e6867b) (w 0xc6419e85410cb6 0x1045ec8a34867b 0x35445080cb1806 0xfe439d830d1082)))) (q (q (q (w 0x165c2ca821b004e 0xf9c5d483230bfe 0x231432d860f0636 0x106070880503b2) (w 0x27cc5e980691479 0x1eac1a6815f1a76 0x23ac37a86ab0e02 0x4ac18d83e70de6)) (q (w 0x28f2065c1d9074a 0x27cc1a6804b1772 0x1c2c35689031a76 0xc6c1f3875f0eaa) (w 0x4ac1d2832703b2 0x20141d280cb0082 0x4ac46288891182 0x22e432d862f01c2))) (q (q (w 0x9542a08cb30b9e 0xc64346833d0632 0x104335868c8083 0x9ec30b88128197) (w 0xc9c0258a6a81c3 0xc6c1f386f50d5a 0x22dc46e404b83b2 0x1ddc3d2804b0e82)) (q (w 0xd6416586ef0dae 0xf9c69d89f306ce 0x7641d2812b0636 0xe9453787008097) (w 0x152c402804b04f7 0xe942d287c703e6 0x231444488c10256 0x150407088b90fce))))) (q (q (q (q (w 0x954020866b0196 0xe9413d8d3a8083 0x12e3f38889100a 0xb72065c6cb1705) (w 0x11bc02540e188de 0xd54065804504aa 0x2222025c0410622 0x12c43f827b88de)) (q (w 0x235a025c255006a 0x17e44d6890318fa 0xc44c851f0d46 0x22d418d83e71606) (w 0x3941ff858b03b2 0x642001cb0d0ba6 0x584091806d01ae 0x1cd4356837901ee))) (q (q (w 0x76418d83e70006 0xe07283ff0b16 0x226403685251461 0x287c4cb81611606) (w 0x1d543ae86ad135a 0x3941ff858b0ebe 0x11bc45380030323 0x76445a831b07ce)) (q (w 0x1f7c45c82551102 0xc4402588b30ffa 0x10601880038082 0xf443c8bb107e9) (w 0x12e2a085071026 0x7bc309890702dd 0x13d45d8860b1012 0x2cb4025868d0a16)))) (q (q (q (w 0xd412a800302aa 0x9ec28c40038082 0xf2c71288f28083 0x1d9c38087730f4e) (w 0x33a45378553047a 0xf9c1d286d3026a 0x12e46088c50636 0x1e9c24a89db07f9)) (q (w 0x8f43b387730afe 0x29bc2a785530aa2 0xe94369813519d2 0xc6c1f3804b03aa) (w 0xa5a025c8c10a82 0x106c1d28d3f0dea 0x11bc02585070fce 0x1f7c335830a8097))) (q (q (w 0x12c45980311172 0x12e12a80410006 0x19ac018830b0fbd 0x31c3df41358d1a) (w 0x7bc03582b11a9a 0x1b4c537854f0ee6 0x1145c1850b074a 0x1a343358135006a)) (q (w 0x954020804b16c2 0x11b44ba40418006 0x1162a083250cb6 0x1b4a025c0410001) (w 0x1972035c12b14e6 0x260404c80290c76 0xa605e80b50942 0x2663e381eb0001))))))) (q (q (q (q (q (q (w 0x30a205ac3291231 0x8cc45040c78756 0x20cc6cf839110ba 0x20ba09ace4b0462) (w 0x4d609a8ef30222 0x403d80751141 0x9ee40e800083d7 0xa94114c2290001)) (q (w 0xc2e53f864c8563 0x16c42d782cb1629 0xc6642f8000861b 0x82a192c6330f9d) (w 0x2193c501040a 0x1b4c45c407f80fe 0x282c0a980f48653 0xd9431888ef1802))) (q (q (w 0x37c07882e5094e 0x126c055843681eb 0x1ae438f8ec103be 0x250c096855109be) (w 0xf2c1e48d171ce6 0x1bb438987390f46 0x3c406f80f50e06 0x18c456484a706ca)) (q (w 0x2ae1b28ac513b2 0x187430682311421 0x10432c886f06fe 0x218c3fe88b30b1a) (w 0x11bc45385490a6e 0x401887df104a 0x218c13588b281bf 0x44538891116a)))) (q (q (q (w 0x22042e7846f01e3 0xe7406f880f0cae 0x85418a83b881bf 0x10443786630f46) (w 0x1644459846f114e 0xe7406f86050c5e 0x892020c001104a 0x8c419a8243049e)) (q (w 0xa06fc6410c3a 0x10406f886f0b22 0x2142001c8250002 0x244207ac473045a) (w 0x34ec2e787030cee 0xe9407880e50bf2 0xc4444087fd17d6 0xc07a8355070e))) (q (q (w 0x21bc01887df114e 0x2094000804101be 0x11a2001c66b08de 0x276c0278dd71bee) (w 0x1d8c3d18b6d1232 0x162c3e988cb0e06 0x33d423788b3114e 0x1d1c440826710de)) (q (w 0xc43ef88b50cd6 0x1061aa80030002 0xec35b80850329 0x194c3fe8735017e) (w 0x1524006856f0ae6 0x1a403388b50a36 0xaf403787c112b6 0x18f41ff888101d6))))) (q (q (q (q (w 0x259c28288a7015e 0x19ac67a88b30082 0x1f7c001826710de 0x441287470062) (w 0x337c3a88b6c801b 0x173c3b187750f46 0x1a4006865f002a 0x1f4c02088b5057a)) (q (w 0x229c1ff80eb1102 0x33d445989670a0a 0x99c43780010cd6 0x1d1c01887df0006) (w 0xf4c2358c2a801b 0x18c32f801710d2 0x1f043fe895b0a92 0x340ea81dd03b2))) (q (q (w 0x229c057863b0c7a 0x33d44b388b30a0a 0x2204133866b10de 0x400180410e8e) (w 0xe41280310fbe 0x2006c22b0001 0xc9c000401585ee 0x21d201dc0310216)) (q (w 0x1062808205106a 0x102027c0bb0001 0x201dc0310076 0x18e0b9804180ee) (w 0x16e400040858282 0x2160f68084815f 0x18a06fc22d0001 0xec0a082050a02)))) (q (q (q (w 0x74c080403b8062 0x1dc00c40f181f6 0x228207acb3500ef 0x2096c1370282) (w 0x42c00a415384ba 0x8563088312802b 0x612112ceff0001 0x34cc00c895303a6)) (q (w 0x2ec17b8b950762 0x41138213042a 0xb0414f8076830b 0x13203bcd630a0e) (w 0x19c403b88af118a 0x3aba03bc0010076 0x73e0d481cf1066 0x34342858ee511b5))) (q (q (w 0x403b81cf040a 0x21540004077830a 0x73e4d689f6830b 0x17ac2a885530891) (w 0x149c25388770da6 0x11e44ae8107100a 0x136403b810f0d1a 0x153c37e41d38076)) (q (w 0x25740e986d30086 0x2c8201dc0770076 0xa340e881c90352 0x16f402880810762) (w 0x41c09c8bb102e6 0x641028155041a 0x343403b810b01f6 0x142c33886290c16)))))) (q (q (q (q (q (w 0xf943ff403b8076 0x1462538a408087 0x2b24021407786de 0xec0aa820d06ea) (w 0x16e433881f50c62 0x2322021c0011a1a 0x208c07a40818c62 0x140c0f6813d122e)) (q (w 0x140c09b882281eb 0xc407a8000826f 0x3d2021c04301eb 0x1012021c0430896) (w 0x6c3368155041a 0xd0400040f58002 0xefc4ce83e48353 0x10c0d488a901ea))) (q (q (w 0x2ec400c40438ce2 0x10c28480fd021a 0x82c64280d081eb 0x3d4021850903ea) (w 0x23bc1858cc28087 0x10c00040d1930a 0x6410580008087 0x10f207ac1330272)) (q (w 0x98c00041098212 0xd9405d83168267 0x9bc64c40bb86aa 0x1f1a09cc2310466) (w 0xce430e880503b6 0x4ec118807300aa 0x26c4bc800080e7 0xb8440281db0f8e)))) (q (q (q (w 0xbfc4df842900e6 0x3ec00c40738276 0x76c04c40fb8216 0x3ec774850b100a) (w 0xee2039c13b00e6 0x266118819d0ab2 0xbc1dc88c30335 0x264404c88a102ce)) (q (w 0x4ec77e84dd05fa 0x41c1df8155165a 0x187419d402f80e6 0x8c440a800080e7) (w 0x66425089708133 0x15447481c90026 0x182430281470662 0x1be400040138136))) (q (q (w 0x6e40d640558772 0x145a07dc08b0726 0xac24f84a109d2 0x64015c09f0222) (w 0x6a60a2814b056a 0x188c04586c7016d 0x3bcc4c081350222 0x262c302861d028e)) (q (w 0xeec04f81a9066a 0x44407d41a98462 0x5140a583910032 0x3ee0ea81a90022) (w 0x216c3a9882f0001 0x62c017814b028a 0xd5455783348353 0x8cc3e1801b0772))))) (q (q (q (q (w 0x444311838302ce 0x51430e877b0016 0x6a40ee87c70296 0x2005c23101f6) (w 0x3fc3bd80fb848e 0x187403983390222 0x2c11881dd0f8e 0xce407d885a8353)) (q (w 0x6a43f3861d00e6 0x2c0c5802f0462 0x44407d80188353 0x1874039833901fe) (w 0x2282088c00b0462 0xee41c8816710ba 0x22820d6c8330776 0x92465689910056))) (q (q (w 0x66c19981350c12 0x20aa015c8a3035a 0xccc0ce8013057e 0x14cc4c080550336) (w 0x444419802b0136 0x2e0ea800b0352 0x4e40281d90fcd 0x4c30e80fb0671)) (q (w 0xbc005814b0462 0x13e02783168057 0x8ec3c187610fc1 0x17a400d8b111af6) (w 0x53c25d881109fe 0x6c202ac3bf165a 0x183429f8249009a 0x187411880730672)))) (q (q (q (w 0x35402840738fc6 0x120c417801b0362 0x8cc1aa87df0196 0x15a409c40518462) (w 0x1874118853f08de 0x23401683468197 0xaac0e281bb0382 0x2e0c09c826f0772)) (q (w 0x1d4c11980510196 0x1543ef8073028a 0x2cb43e581db0f5a 0xac0ea83bf0462) (w 0xbc00580130c3a 0xce4306824880a3 0x14143fd40558462 0x212c3ff804d1dfe))) (q (q (w 0x38400d80010836 0x1ce400861d0ffa 0x8ec05d87610ffd 0x1540d1801b1af6) (w 0x53c25d84ff0bd2 0x1440ec87ed00e6 0x2c01580130c3a 0x984000400b805e)) (q (w 0xbe31f81868057 0x1682028c5631a31 0x2b442254055829e 0x2ee2e2889a80e7) (w 0x382004c00900c9 0x2b2422540658976 0x3865bf844a8197 0x1d3a088c4b71759)))))))) (q (q (q (q (q (q (q (w 0x141c067413590c2 0x4e64ec844a819f 0x2b120a2c365038d 0x18c4509418786ca) (w 0x68e0f889928337 0x2532052c0a5084d 0x181417941a981d6 0x2c343228d5e835b)) (q (w 0x4026858b123a 0x39dc469858f0546 0x129c67e87390eae 0x2026c3ff0896) (w 0xb6c00041b985b2 0x70616f80008377 0x20e2c2d50001 0x1f400041c784ae))) (q (q (w 0x1ee03d800080fb 0x203ac0750001 0x91400041c98486 0x7b6117800083a7) (w 0x20f8c2590001 0x994000420b84be 0x8361b289ce8003 0xccc1ed81c90711)) (q (w 0xc6c0a783b51386 0x1ffc00487c28427 0x57400f83088013 0x1ec05f401f81ce) (w 0x19fa046c08d0376 0x229a073c0e917c6 0x12bc4d240e98aba 0x1f1c40b8ada842b)))) (q (q (q (w 0x8b624e87c68457 0x9da117c33310ed 0x90e3e3822b1866 0x91620d824b0e01) (w 0xcca123c1c51855 0x1a6a124c0fb1de6 0x1f4707424b8a42 0x5cc09f8018849f)) (q (w 0x3e400c413f9bfa 0x96603f817284af 0x5cc0b78c7504ad 0x1f5212bcb350286) (w 0x2bc549425d853a 0x9860578a8684bf 0x2192131cc771929 0x103455d4265998e))) (q (q (w 0x240c007878084cf 0x2bc312426f935a 0xa760208914851b 0x2a242a7823b1811) (w 0xa7e4d6890316e2 0x2482155c07909dd 0xad6481866717ea 0x188a012c36b0049)) (q (w 0x385409f410b8216 0xaf60578d54827f 0x112a131c4af04c5 0xafe1d280ab8156) (w 0x5f40bf82070031 0x221a0e6c1cd03a2 0x81e5058c411696 0x62160c35d10d5))))) (q (q (q (q (w 0x10403e81f101e2 0x1b5c1fb8e1c83e3 0x1e9c47989db14aa 0x26b43b38a010ee6) (w 0x106c67487d30ed2 0x82a16ac6d30aa6 0x24fa16cc33511e2 0x8742cb42db874e)) (q (w 0xdb42ee8aef0bba 0x36e06d887e843b 0xb7e00a834f0e4d 0x5a170c22902a5) (w 0xa92179c2170abe 0xa96114808f0376 0xbde020807d0031 0xbf607d807502a5))) (q (q (w 0x110a027c315009d 0x37c2dd407180e2 0x7f2000c1530002 0x228c00c82e3001a) (w 0x1a4c090814d0646 0x22c03d80b685ff 0x24404e8016816f 0x5a04ec7d9017a)) (q (w 0x27405ec4a1093e 0xc2e11d820a8613 0x6212ec25d0fd1 0x7e44e8407b80f6) (w 0xa962f182a4862b 0xc9438f85d70ca1 0x7ec15d43278e86 0xcbc47881528577)))) (q (q (q (w 0xf8c02c8b8c865f 0xbdc0b943318402 0x7e60fc83da867b 0x32212dc3ff04b5) (w 0x6ec05f434185de 0x225a1a3c1e5011e 0xd362f885ef058e 0x24bc4a0897f09c5)) (q (w 0x19e4079434f91de 0xb14451823486a7 0x220c01d87e0846b 0x1d603a807a86eb) (w 0x10ac71680570001 0x15e57c84388003 0x294203dc6d914d5 0xe6c57541138226))) (q (q (w 0x436086801886ef 0xde62e286ff0be9 0x4d21c1ce470be5 0x4d60dc8059029e) (w 0xa8a1c1c39d0705 0x1732151c3790f3e 0xba41738af900e2 0xde64e582e78e3e)) (q (w 0x98e432811904c5 0xbd21c2c0af0c4d 0x95a17ac0110772 0x98a12bc1430a06) (w 0x12bc27d8c15198e 0x15741f942638c36 0x3ec16443878022 0x53c30a857f09de)))))) (q (q (q (q (q (w 0x21b407481e90593 0xe1c27f84d90536 0xe1e28d84bb0036 0xad2029c053024d) (w 0xe361d288eb07d6 0xa921c7c0af1a3d 0xddc21842a5872a 0x440f284b50ac2)) (q (w 0x2b8424b869a83cb 0x157416443779552 0x14c3db42c989fe 0xa6c3ea80ad017a) (w 0xb2427f855d0afe 0x41400c42c983d2 0xbdc0b981750282 0x13fc16481fb026e))) (q (q (w 0x146c1c38bf70036 0xb2625d801a826f 0x53c11280391151 0x13fc0ec897710da) (w 0x186c16487fb0fba 0x1064490438784c6 0x8dc1e5871d0e02 0x89401c87fe846f)) (q (w 0x149c14d87f3029e 0x146c1c384ff0592 0x320201cc1370c36 0x3f400c856d05ee) (w 0xfcc60a8cc71ab6 0x44281861b095e 0x2b5414d886c870f 0xe4e25d801b070e)))) (q (q (q (w 0x1b3c0388b850791 0x1d8c3d18bdf13b6 0xe564db87030e26 0x132c36e8c7d0e39) (w 0x148c40087ff0b16 0x6c3c385270a3a 0x1f341c9825f0976 0x136409b803902aa)) (q (w 0x14f42a640398a36 0x4de45781d511f2 0x1c040c787c7085e 0x2d1c43b838d074a) (w 0x146c32184410e1e 0x13e43f3818b118a 0xc0a1c9c039115e 0x6420588770c3e))) (q (q (w 0x2a3c5f6821501a2 0x1bec38185d11182 0x1f1c0ee82cf04ee 0x146c3188673056e) (w 0x13e425787e7077e 0xe4c4668365115e 0x172400c41dd8072 0x28405280b717a2)) (q (w 0x23414040a183fe 0x6cc0be817f023a 0x24412383810d3a 0x14f44c080a1002e) (w 0x62050c01103fe 0x7fc38c83090116 0x24400b408b80ea 0x7fc4c0808b017e))))) (q (q (q (q (w 0x1574050401780ea 0x12f4029c0530f8e 0xe428d81dd0fce 0x10c40dd81e48117) (w 0x19d43e388771302 0x15740f4858318ce 0x1f9c0ee80eb0a36 0x22c33988cd06ca)) (q (w 0x22e00883bf0072 0x12d46a88605028d 0x28655989be8123 0x2960fd85010f42) (w 0x21da045c51b0116 0x99426840b7968e 0x2d1c0c48876817f 0x20143f380e30026))) (q (q (w 0x15fc4c08cd0823b 0x1c1435381268313 0x6240f987c704ee 0x21dc30f814f1aa2) (w 0xd8c08e88af0f92 0x20143f380e30026 0xe428d808b0aba 0x196c6db82b8824f)) (q (w 0x12844c0863b005e 0xbd2017c1f30b06 0x26c0888019011a 0xe740e888e9013e) (w 0x227c46284d9046e 0x21dc0a781f30c3e 0xefc01785790f92 0x23343e3880506c6)))) (q (q (q (w 0x147c292852718ce 0xd8c09384f9115e 0x20143f380e30026 0xe428d808b0aba) (w 0x4840a18164805f 0x27e1018258811b 0x75416380290f8d 0x1dcc1e583c91a9a)) (q (w 0xe941c6805d0e02 0x5046bf887709de 0x22bc06785310b32 0x20142ae850106c6) (w 0x14040f780a08053 0xa4046850109de 0x22c402851b0aba 0x25da046c039005e))) (q (q (w 0x14c42c0887703aa 0x149c45786730aba 0xefc28d808d119a 0xbc280808b100a) (w 0x714742402f8072 0xb44054843a8073 0x1b6c24b8419090a 0x1e9c1bb868f12c2)) (q (w 0x22e49a87a513ba 0x176454f82850f25 0x234160808a811b 0x18c449a87ab0d22) (w 0x10ec03782188117 0x18c44fc808a8143 0x2a601384088117 0x88c476836d1ae9))))))) (q (q (q (q (q (q (w 0x23ac35989e2819f 0x1a94351898511de 0x33c06c8af902be 0xb94318866f173e) (w 0x79c10940cf8e3e 0x37b448f8ab281b3 0x134405f811909de 0x22bc27c84af0a36)) (q (w 0x37446688050a4e 0xcfa05fc02f1112 0x2fa088c5570ab6 0x51c59940bf8aba) (w 0x34c2058d37176a 0x12bc08984d1042a 0x18d4136411989f2 0x1dd434888ef14e2))) (q (q (w 0x14b43a285ef0efe 0x144465241278ba2 0x59627c8e08828f 0x2f445da80911665) (w 0x51c093845902ca 0x23145a388770d3e 0x125425e818b0c62 0x80428d84f90afe)) (q (w 0x222406e88cd0ba2 0x15fc08c88c1005e 0xbc44482010a36 0xa4a048c55d09f2) (w 0x1b4434881278d82 0x17bc1ae836d0efe 0x51e07586310cf6 0x1ddc20089dd1615)))) (q (q (q (w 0x8620a3c5ef028e 0x1de417d822b014e 0x1b7c37289030e2e 0x10640a3864711c6) (w 0x23144fc808b0e3a 0x14740758631113e 0x37446684d90a46 0x163c457802f1112)) (q (w 0x1c7404541478122 0x231426c8147092e 0x148c28e80eb113e 0x3744668091115e) (w 0x3a22045c02f1112 0x53c51c895f0372 0x804045887701b2 0x2fc008802f1112))) (q (q (w 0x33c43b408b8fce 0x1af40e081e101b2 0x11f465584430f8e 0x22241ff825b0e26) (w 0x22bc0c5889f118a 0x148c28e88c10ba2 0x222406e88cd115e 0x2fc048808b005e)) (q (w 0x2932045c55d0fce 0x10642aa40918802 0x13e40898bfe817f 0x4642bf40cf895e) (w 0x6e41d7411389f2 0x22a08cc0111636 0x6b41e3414795da 0x1ed4057855d0afa))))) (q (q (q (q (w 0x149c00d890f0386 0x186c13187f510fe 0x266a0b2c51b09fe 0x59427f801b121e) (w 0x596017808b028e 0x69a0c4c4ff071d 0x34943b18bdd105a 0x174412d868508fa)) (q (w 0x6244418a0d0b16 0x1474318887b110a 0x146c1f9887f0a46 0x51c0b2855d0022) (w 0x321c045c08b005e 0x21412780cc828f 0x4b403140858a02 0x149c40281051b86))) (q (q (w 0x14040a38085115e 0x22c10788cd040a 0x1d52031c02f1112 0x219c31c82e504de) (w 0x18c43fa8e8d04ae 0x21fc00d858b0a4e 0x97c1c384bb1106 0x10c28d85030c36)) (q (w 0xbe017808b00c6 0x21dc30f813501b1 0x2164e38cc280c7 0x22e0088e89012d) (w 0x25e1ae836d0da1 0x2de3188085016d 0xdbc3f380e3005e 0x33640280dd119a)))) (q (q (q (w 0x16bc63e841f0a29 0x1e443cb89ad126e 0x19f440240d98bfa 0x33445780dd119a) (w 0x44e0888112819b 0x23042e8887d11f1 0x233401785430226 0x44e066820101ba)) (q (w 0x132404b8401024d 0x1a8c4c2892f018e 0x18c407580850d4a 0x10040d58090812f) (w 0x12740ae812301da 0x3dc44f87c7102e 0x39a093c8af01d6 0x265c36a84c90802))) (q (q (w 0x3ac36f86e7018e 0x78435d86c2826b 0x3ac00f815b0526 0x31c13a401f85ca) (w 0x13240b0872b03c2 0x48c076840100da 0x3ac07b8135003e 0x7c0538126803f)) (q (w 0x104c04b80f7026a 0x3ac042835d06da 0x222406e88cd0c62 0x1f9c01788c5113e) (w 0x3340c58063115e 0xa0200fc8890226 0x441d840638022 0x29e0088a20812f)))))) (q (q (q (q (q (w 0xf3a063c0110721 0x441c440cd8022 0x3de008837e81db 0x214a089c0111071) (w 0x441dc41238022 0x4d60088688824f 0xdea0a3c011087d 0x4404941658022)) (q (w 0x68e00881a28127 0x23c20d3c0110765 0x441f941ab8022 0x2e600880b8835b) (w 0xd42084c0110211 0x440e641c38022 0x7460088330839b 0x6120eac011065d))) (q (q (w 0x4416c41858022 0x372408e88ae8023 0xd8c00987e7074a 0x476172801f100a) (w 0x8442cc8865091d 0x1e244c380e683bb 0x9a41e882cd0596 0x1a403684f70e06)) (q (w 0x13dc352816101cf 0x21dc30f81dd115e 0x227c462802f023a 0xd8c3f380e30026) (w 0x27220b0c01f100a 0x1b4436080230c62 0x2af41e582cb0686 0x1ad43818193032a)))) (q (q (q (w 0x233454686871062 0x2314017858f02c2 0xd8c3f380e30026 0x24ea011c01f100a) (w 0x12bc27c85990ee2 0x39c5a04161915e 0x21dc30f816107fe 0x227c462802f023a)) (q (w 0xd8c3f380e30026 0x39e460801f100a 0x233413c80b7115d 0xd8c01188c101ce) (w 0x7c017880501c6 0x2eec46840238fce 0x4dc0db83cb092a 0x1c043b9818f0f8e))) (q (q (w 0x34dc43b83a5071a 0x84408880d3019e 0x1f9c00f88af09f2 0x14c3f340b78a92) (w 0x7c25e80230a92 0x2de01180b700a7 0x16646b989250b8d 0x39c02988ae81cf)) (q (w 0x22ba029c0b70046 0x18c404240b78e5e 0x134406780d510ee 0x7c1b2802f0222) (w 0x33e2a184f9095e 0x9dc3e38673056d 0x1744732879d0e16 0x13e42a180cf1182))))) (q (q (q (q (w 0x14c4668365016e 0x7c1df802f0046 0x3f417b401f8fce 0x14e14f87728047) (w 0x153c3d0813d00f1 0x240c49f8935073a 0xbc318864d0f22 0x7c10788cd040a)) (q (w 0x2de0e0815280f3 0x83c466836f00f1 0xa203cc01f1112 0x1b7c21188af0a82) (w 0x201414d838d119a 0x201403c801f0a02 0xb3c02985f28053 0x27c3e3849d00f2))) (q (q (w 0x21dc00f85010286 0xf7a014c8050052 0x3e417b4053812e 0x370a03cc17302de) (w 0x4f40df816d00a2 0xa40fd8501014a 0x2a8417b4051803e 0x15743d0805100ba)) (q (w 0x7c01481fb027a 0x7340dc81f8803f 0x79c0dc80528053 0x13fc00f4051814e) (w 0x20406c8afa80a7 0x314202ec0eb06de 0x20600f80530c36 0x214068815713e9)))) (q (q (q (w 0xb94318820d074a 0x20b4626408586ca 0x220c052c5d1176e 0x12bc5768085014f) (w 0x10545a38bf0810b 0x240c49a854f14fa 0x29c1b28a0b0f22 0x186c1c7808515da)) (q (w 0x2d1c3ea40858036 0x21457687d70536 0xbc02980810036 0x4640e84085803e) (w 0xacc43640cf8402 0x3c2a7839d0642 0x240c49b8935127e 0xa6c3c88797135a))) (q (q (w 0x89405383651416 0xbc00d861b15da 0x21400f808100a6 0x14e56a886c801f) (w 0x21c43c88143053d 0xd94052829b1416 0x6c12f8043014e 0xbc281861b18a2)) (q (w 0x37aa007c00f003e 0x1c44485801f978e 0x2a9c28885530dbe 0x231444f841b0da6) (w 0x3c45c812b05ca 0x14405c81d0805f 0x233425e802e80a3 0x1acc394402f81ba))))))))) (q (q (q (q (q (q (q (q (w 0xcac3cd87a90dce 0x3ac29183ab0752 0x227c01788af0352 0x3744668631118a) (w 0x3c45c812b05ca 0x73a017c8890fce 0x2a402b40818836 0x1c3448587bd05d2)) (q (w 0x1c4400f85290e3e 0x14442a980810dbe 0x231444f841b0da6 0x374466800f1172) (w 0x68a00fc4bd0b1e 0x15fc40280bd0302 0x22bc28681c100e6 0x1cac00f822b076a))) (q (q (w 0x1b4c040854f0e22 0x3c28d88b90836 0x7e06e88cd0fce 0x2cc431a868b0779) (w 0x1e443aa87730f4e 0x20428885530ece 0x18c43698ce90b16 0x10cc48540578ba2)) (q (w 0x15c460407386de 0xbc43b891f003e 0x231444f80dd119a 0x7e00788891172) (w 0x119422e8715178d 0x3bcc0bf8e28805f 0xf6c0dc813500c6 0x200a042c3b501da)))) (q (q (q (w 0x3492054c4210aa6 0x2d2068c46108ba 0x36631884210aa6 0x39e6fa89df127d) (w 0x14442a98dc50a55 0x227c20d86d3005e 0x3e645c844b118a 0x3e2068c46501a1)) (q (w 0xb9c48540f9801e 0x4661b281d901c6 0x20146f581e902ed 0xbc2a785110232) (w 0x227c0c1841b0da6 0x22e41b2851b118a 0x190c33987e7001e 0xbe00f80f9077e))) (q (q (w 0x138402486010379 0x105c24b848509ce 0x2cc400788b9113e 0x1e9c47789d7143a) (w 0x60c49a87a30f4a 0xd94318802f0aa6 0x231444f801f01f2 0x7e00788b90fce)) (q (w 0xbe46680dd1111 0x764071837904d1 0x7b401f40498d9e 0x52c77980d3081a) (w 0x24a01fc98f00ea 0x201401fc03f054a 0x1c465387c70092 0x1ac43b854f13b6))))) (q (q (q (q (w 0x1b4c2a9802f0d1a 0x3c45c88cd0fce 0x4a024c89f118a 0x2774134822b007e) (w 0x1243d587a50e16 0x1ac43b854f0836 0x154c367802f0d1a 0x22e446687e70da6)) (q (w 0x12644f88c5001e 0x1c42f88a6f0ee5 0xd841ab876d170a 0x231444f86cf0092) (w 0x22e43698553005e 0x2c72024c8c1001e 0x26b450f87731cb6 0x1207cc4990ed2))) (q (q (w 0x49437382410d56 0x38c48683070252 0x22e444f88050026 0x2852002c7e7001e) (w 0x4c00280e3074e 0x21dc2a7803f100a 0x1f1c369868d00d6 0x3c45c87e7128a)) (q (w 0x16bc2ff803f0dd6 0x230402480f90b6a 0x1ac43b854f0836 0x25143e386d30d1a) (w 0x22e43f388cd005e 0x2e4c16a4005801e 0x227c20d800519d2 0x3c45c87e7118a)))) (q (q (q (w 0x3c45c88cf005e 0x154c6ba80e6800b 0xe74117403f86da 0x24fc090812b0476) (w 0x26b44818aa716b6 0x106c318864d0f22 0x3132024c00f1172 0x27e401f869b0932)) (q (w 0xd742a985510c62 0x153c153808481cf 0x1a5a08cc5430da6 0x25841d6869b0932) (w 0x46445c411d8c62 0xab449f4119801e 0x240439589ad1206 0x47408c88af01d6))) (q (q (w 0xdb440280e710ee 0x247c024836f06ba 0x1b4c20d85510aa6 0x3c45c88c5113e) (w 0x1400f88890fce 0x17fc11c8dd68093 0x31e44ed8a6d16b6 0x1de44d68691118a)) (q (w 0x1e44481819b0f32 0x1e7437a8d3f0e16 0x141b2801f1416 0x3c45c80490fce) (w 0xb3c00b87c6800b 0x20c34a4017858e 0x15442a98a0b0336 0x1a8c48188ef06ca)))))) (q (q (q (q (q (w 0x38c16086ab0e12 0x192a00fc6a5130a 0x1263188a0b1792 0x732031c1b900c5) (w 0x3f40864083812e 0x3f663d817501cf 0x39e14e80e702dd 0x93c28382051256)) (q (w 0x466002810d9112 0x3bc00780771171 0x22bc44480dd119a 0xac203bc8050232) (w 0x2e404b83d50332 0xb8205cc1970396 0x3b4014809707aa 0x1a5a014c05b0146))) (q (q (w 0x25c2e78273093a 0xa40cb80b9073a 0xa60828dc302c6 0x22a02dcef902a5) (w 0xf640da80950372 0x7b402d81c100b2 0xa40b581211256 0x131476b8a248053)) (q (w 0x1e5c39c89371ce6 0x17445e583b708fa 0x231444f88c107fe 0x16e00788b9094e) (w 0x15c439682f70051 0x81400788b90ad6 0x2334002863100a2 0xc52014c88901ba)))) (q (q (q (w 0x81403c892b00fa 0x30e2045c0051112 0x11f43ba87a30d16 0x104c12d835d06da) (w 0x230402d83ff0ba2 0x21dc462889f0052 0x22e408688af094e 0x23340028631001e)) (q (w 0x1dc045888901ba 0x20344c084a28053 0x16e2a085870412 0x1f1c44580bd1651) (w 0x25dc0c381db031a 0x7bc10b805b119a 0x1428383a5100a 0x17bc2318d8880b7))) (q (q (w 0x1dcc2bf8495163a 0x153c2a885530e22 0x12c2c7832914de 0x16c33986430a82) (w 0x227c05588af0a0e 0x22e40f78155118a 0xe94002800f077e 0x30ea02dc8770052)) (q (w 0x1de10b85870412 0x2a3c17b892b134d 0x1dc339804b0fd6 0xa41df8877001e) (w 0x47c2a1850703f6 0x22ba02dc00500b6 0x231444f805b057e 0xa443b81551172))))) (q (q (q (q (w 0x4fa014c005001e 0x141c0f78ee90046 0x1401488af0047 0x33c2b8807880b7) (w 0x32c2a78805010a 0xccc0e486310da6 0xa410283b50276 0x22e402d844b000a)) (q (w 0x3bc5204077801e 0x22241b28085894e 0x22e402d844b00ee 0x29bc593408b801e) (w 0x8a40a981bb0f8e 0x25416188c0812b 0x3ec199839d024e 0xd940b58ecd1b86))) (q (q (w 0x7ec00788b90896 0xa601480050276 0xa4033807f1329 0x2014002800f1172) (w 0x16c03b88890116 0x11fc19286ce800b 0x1e6439887a71da2 0x142407e402986ca)) (q (w 0x10c442405b80fe 0x10c44140778fc6 0x1cc459407f8fc2 0x22ec282862d015e) (w 0xb94002800f0006 0x229c293805c80e7 0xc45d88b500e6 0x1760028671001e)))) (q (q (q (w 0x229c46c83851165 0x174437861d05ae 0xc45d88810ce2 0x36a02ec005001e) (w 0x174225807388de 0xc7a045c0050036 0x330c36f89bd0836 0x21c204ac36f01c6)) (q (w 0x141431680af1342 0x38443640a38ce2 0xdbc04a88670146 0x22e02e80050116) (w 0x25622580730035 0xb5c1c280e105f1 0xdbc30e800f0ce2 0x15c05340ab800a))) (q (q (w 0x141431582251262 0x14442887b0c3a 0x2e4070887e8173 0x17404a836f0156) (w 0x1ca02ec08b000a 0x3c00d8003006a 0xc43ef4035800a 0x14a410e8d7480e7)) (q (w 0x162c06c82510aa2 0x18c403f80b5014a 0x1dc3e6862d015e 0x3c039841b06de) (w 0x1433880050a0a 0x22c2e587dc8117 0x1402187d505ca 0x17401a800f00e6))))))) (q (q (q (q (q (q (w 0x240c18f893e8117 0x8429489ea812b 0x1e44388864d0c96 0x16c3dc849d012a) (w 0x1b4c2a8855303de 0x1f3431884bd0836 0x3c039836f00ee 0x16e02e80050fae)) (q (w 0x219c02d808510fd 0xdbc00780730116 0x1fa01ac05d006a 0xb5c0d888d9070a) (w 0xc6c021867104ba 0x8c3eb405b8c3a 0x1dc04281b080ef 0x1f5c62d801b06de))) (q (q (w 0x174039803500b6 0x6a01ac005001e 0x3c001886f0536 0x2034179405b800a) (w 0x14142a085810b0e 0x4ac3db8b8b03e6 0x38c1b1890d18ce 0x6c002866b001e)) (q (w 0x176002803500b6 0x17fc06b824511e9 0x60c369890b003e 0x4a409281d906c6) (w 0xd8c3c28873121a 0x1741f381d901c6 0x29e200fc03500b6 0x14842948c7d0552)))) (q (q (q (w 0x132c12881590916 0xd8c052858b0ec2 0x141433e88a680b7 0x1400780030036) (w 0x16c15e88b280bb 0x3c00288b51122 0x3c001801b00ba 0x11bc17c405b800a)) (q (w 0x19ac30e838500bb 0x1fe00d844b00ef 0x21602d8005001e 0x1b7c1e586e11215) (w 0x2040ec83630e02 0x1430e890d0242 0xd400f808500b6 0x12c2858086803f))) (q (q (w 0x19ac2378b8b1706 0x16e00780050036 0x7bc5cb824d01cd 0x2fc43ea80af1522) (w 0x106c32183bf0536 0x32c43640858a0a 0x16c042829b0c62 0x7c0398035000a)) (q (w 0x1fc039405b801e 0x1f8203fc005001e 0x141415e884b0046 0x740d840238836) (w 0x3c03980050046 0x7c01a805b00fe 0x7e0cf8914803b 0x1ffa01ac2d305b9))))) (q (q (q (q (w 0x19c431680af1342 0x258202dc8070a0a 0xdb411e877d051e 0x148c28e864706ba) (w 0x309c27e8a1b0656 0x106c25382e50256 0x1ffc02b821e80ff 0x1fc3f9861d070a)) (q (w 0x1f2c33888010fee 0x16c3fd82890086 0x1ff40218035100e 0x6a01ac005001e) (w 0x10e00e800500ca 0x141415e884b0ffd 0x15c14d87f280af 0x1fd400787fd0836))) (q (q (w 0x1fd202bc005006a 0x1c4103405b8536 0x154c470808d0f22 0x18c436981830102) (w 0x1cbc6f285230a3a 0x1fec1b288010fee 0x2c2404f87ae80cb 0x1ffc02683ff0242)) (q (w 0x1943e5850b057a 0x15c02d87f30ff6 0x10c002800f0ffa 0x7600e80350fea) (w 0xaa001c0031175 0xd60578165038a 0x10e0f180f500f1 0x13602281a10789)))) (q (q (q (w 0x128c2d180750069 0x8242c3838b1352 0x74c30286091222 0x11440a3828d0342) (w 0x1fac3358549009a 0xd630c80d30a0a 0x136002801b003a 0x36c03b806b10d9)) (q (w 0xc225804d0036 0x6a026c00f000a 0x2bc0254035806a 0x14c285866b0c5a) (w 0x13401a80539706 0x3c001844b0036 0x27aa01ac01d000a 0x2c742f7802108ae))) (q (q (w 0x154c2a8841b0c62 0x1dcc38887910da6 0xfc6f5864c8043 0x2543c880210932) (w 0x154c2a8841b0c62 0x52c00c403f8da6 0x2043c88048809b 0xfa02bc5510aa6)) (q (w 0x3c54a8881110a 0x141425e80350316 0xf9c00e8543000a 0x19c4028403f8636) (w 0x74007888100b7 0x153c3698065800a 0x331c492403f807e 0x161c57286091352)))))) (q (q (q (q (q (w 0x150c28282010ce2 0x1de2828671010e 0xd405c803f10cd 0x7403b800f1102) (w 0x4243eb403f800a 0x1400e8077007e 0xfc14d8034807f 0xe9c1d08b1480ef)) (q (w 0x122c42582510ec2 0x22d443782bd1166 0x2161b28005001e 0xb6c4ed8ab71bad) (w 0x240c53687790b6a 0x1240108799135a 0x1b4c2a985510836 0x22f415e88728043))) (q (q (w 0x15fc24a8c2f0042 0x1b4c42581e90a9e 0xd94042841b0316 0x7425e8543007e) (w 0xd4002850500ee 0xa6c01187d48043 0xfc01080730212 0xd400e8005001e)) (q (w 0x19c4028801c8043 0x8e010887f000a 0xf9c39c829900fd 0x106c253831b1982) (w 0x16c433403f81d6 0x194002801d007e 0x78201fc0350046 0x29540ad815d00de)))) (q (q (q (w 0x20422186a30d7a 0x33a024c6310152 0x1b474d406f8ce2 0x129c04080490e22) (w 0x62c28e85230836 0x126037887b01d6 0x3ac48080810e55 0x1dc442804880ef)) (q (w 0x8c032803f00de 0x8e002801d006a 0x1e40218105033d 0x7a402d87d70a16) (w 0x8e0118005003a 0x10ea01fc0350536 0x1a44046404994be 0x2b8c2da8b850ed6))) (q (q (w 0x7b4099823b0c62 0xd1c33f809300aa 0x124033806900da 0x572024c4970832) (w 0x1c7457c89351786 0x148c07580490e86 0x5ea024c72f0a3a 0x276c76886af0956)) (q (w 0x1b7c34889030f3a 0x62c02482e9060e 0xd94397851d01d6 0x16241fc83948093) (w 0x6bc15080f30b5a 0xd1c03a817d0366 0x24c1418229011e 0x15ac2bc80490242))))) (q (q (q (q (w 0x21bc042861d070a 0x1f0405781ff007e 0x22cc28d85230a3a 0x7413c872f18ce) (w 0x22d4448803506ca 0x1f7c0758023000a 0x3c01088a70062 0x21b402b86d2801f)) (q (w 0x62c455888d0536 0x8c1b28021003a 0x381a010c00f006a 0x60c01483070ece) (w 0x18c405480eb06ca 0x16fc4d74029894e 0x26ba018c3e907de 0xa42e085c3028a))) (q (q (w 0x8407583650062 0xa600780350046 0x1e402181050499 0xc63ea850b03f6) (w 0xf3416585ed0609 0x1b243678b8515c6 0x77c05d803f864e 0x2f1c6a6881f0d7a)) (q (w 0x1dcc5058c41153e 0x20438087910e22 0x1b4c05485510062 0xd941df818b0836) (w 0x18c414d84a70f9a 0x8c00780290042 0x16002801d006a 0x1a941e58b3b02b5)))) (q (q (q (w 0x3244129400f8e06 0x7630e81ef0276 0x22c2010c7471101 0x18dc05f402381b6) (w 0x240c1d286ff1242 0x8601088ba8053 0x1c2018c05900c5 0xd62f785f1092e)) (q (w 0x204a021c1271741 0x43c06f88ad0a82 0xad2024c479000a 0x13340fe40558242) (w 0x6202bc0050cba 0x26413d88a50206 0x233202dc0050462 0x36e41c7406384c2))) (q (q (w 0x19626c80490fce 0x117a034c11704cd 0x173c2ce802b058e 0x1c02015c00501be) (w 0xd541e588d500aa 0xe94305802b00ae 0x22241818d3703b2 0x20146bf87f90816)) (q (w 0x95408188a10222 0x150413e84f91ae6 0x98443b82110b32 0x12bc06f805b00ca) (w 0x257a015c00500c6 0x7cc45280f71de6 0x153c43b82310632 0x2514369806b0f8e)))))))) (q (q (q (q (q (q (w 0x22e402487e7000a 0x37444488cd0056 0x12600d802b919a 0xae024846f0055) (w 0x1040a9805f02e1 0xe6420682950032 0x424078839705de 0x141c11388ad0202)) (q (w 0x37c0158643021e 0x1f9a024c7e7000a 0x12600280490076 0x21440a980590199) (w 0x140308d7f0ff2 0x15e002834a80ab 0x2d0c27781131185 0x1a202fc00509f2))) (q (q (w 0x18c45f54061800a 0x2014015836b0092 0x18e45c800504fa 0x4842ae805500bd) (w 0xaaa02ac4f9095e 0xe7448f855d17a2 0x1934125864a80bf 0xbac0648c7d06aa)) (q (w 0x1d9419182e30bfe 0x1e9411e86f511de 0x24fc42b87ab0f46 0x2224318805500be) (w 0x9f4030880500c6 0xf9c01588b909f2 0x15600280df0636 0x122030c0050f1d)))) (q (q (q (w 0x2da031c05500d6 0x1c440af822b00ce 0x46c11d80950d46 0x54a032c12b0836) (w 0x1f1c11d81c103d6 0x19420d81d70236 0x222402b8061100a 0xac06f805500c6)) (q (w 0x15fa02ac0050092 0x6ac0ce4057817a 0x18e07d820b0266 0x3340ce805902a5) (w 0x3ec18c80df034e 0x6ac17e4065800a 0x19444482430492 0x22e41aa88a10836))) (q (q (w 0x16c18c8061114a 0x15443b823101be 0x1eea024c0050092 0x181c06085a70816) (w 0x37c057822510a2 0x14024802b0c86 0x14ea015c0490a0a 0x89a024c0050a86)) (q (w 0x3ae428a405586a6 0x321441b801880b7 0x186002810703ee 0x19600282f10681) (w 0x2bc002802b00a9 0xa02ac00501be 0x1406440678896 0x1b6002810080d3))))) (q (q (q (q (w 0xc4a037c00502cd 0x1408a4071800a 0x1e6002810280ef 0x88203fc005022d) (w 0x141184085800a 0x22e0028310810f 0x13aa046c005062d 0x1419d408f800a)) (q (w 0x2ae002837c8127 0x33205ac005018d 0x1407b40b7800a 0x2ee002860c8173) (w 0x1a0205fc0050cf1 0x1434140c1800a 0x3260028692818f 0x1c8a01bc005006d))) (q (q (w 0x143f240cb800a 0x33e0028232819b 0x209a069c0051035 0x1441a40db800a) (w 0x38e002885081bb 0x48a073c0050ac9 0x141b940eb800a 0x3be002847481db)) (q (w 0x224a07bc00504f9 0x1445f40fd800a 0x40e00288ac8203 0x41a07fc00501fd) (w 0x140874105800a 0xf6002803c820f 0x228a084c0050589 0x14248410d800a)))) (q (q (q (w 0x4460028348821f 0x1c6a089c00502d1 0x140e14115800a 0x37e00280de822f) (w 0x3201dc0050075 0x14005400d800a 0x3c600280f08017 0xc6208cc00503e1)) (q (w 0x1413d411b800a 0x560028014823b 0xbfa08fc0050575 0x140274123800a) (w 0x49600282de809f 0x61204cc0050131 0x140854129800a 0x4ce00283748217))) (q (q (w 0x8d2000c0050001 0x3bc5584005800a 0x4d606f802b015e 0x9640280130049) (w 0x17846b6862f0dfd 0x42403841378116 0x50408580188277 0x16bc20a84ef1712)) (q (w 0x199c331854f0bee 0x27a085c9ad1206 0x35343e38115025a 0x97c078810b0ee6) (w 0x12ec3f380df0a02 0x95425d8889074a 0x1843e3409f88f2 0x1dcc4638d4d100a)))))) (q (q (w 0x22241d2810b0f22 0x140412f80f1115e 0x18c406f802b0076 0x18604f81890fce) (w 0xc941a78355017d 0x8fc176409f91de 0x11ec58785551272 0x35b43c680170b9e)) (q (w 0x22c29e81370192 0x199c46284d9100a 0x18dc2fc85f70c5e 0x95444483a50cc6) (w 0x18401588af119a 0xbc18907ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136353267900592),(1,136903559970902),(2,125907034677382),(4,1026901535856230416),(5,12281454625),(6,1351813),(7,8438091516933346884483795522887700),(8,74357498046830842310082724),(9,1116978479695929377),(10,12617719941),(11,945888957158274933245520306204),(12,9798992004),(13,16913473660),(14,9187528006180072210585),(15,7969858215092748845120),(16,117656066375744),(17,116556554731584),(18,74959156884873874753724471),(20,15238586916986243522615),(21,1876181),(23,16644014144),(24,12953534641),(25,37782843027611084172828734),(26,911156513822284586692232355898),(27,68916889244808477129572509),(28,788217905451991176),(29,1581209),(30,120960776315013),(31,156339406022156067025835260267918999970028380312487587115570659360),(32,10268778631),(33,968374537145385126),(34,9445872501803837989052),(35,1026907036435193956),(36,118761551708317),(37,139103523487799),(38,100615448576132),(39,16980041901),(40,17181450397),(41,9335174015266220310552),(42,16711983292),(43,8191345280506326679697),(44,12953460911),(45,8296347359160176065527446577029126),(46,9335174022962936733780),(47,9150557956285808508991),(48,125908510236696),(49,1044939029681045639),(50,12550701213),(51,136903559970901),(52,12617924772),(53,47833118335001),(54,11946721428),(55,11611119749),(56,12617924756),(57,14362001432),(58,9799082121),(59,14295474325),(60,14295408787),(61,435607954788752551008007783663477574541318),(62,10268778629),(63,14295408773),(64,227061433081943),(65,67102504206531478458384516),(66,160531650748420),(67,1499315),(68,284380816862834623372305323091904841439732316823035910),(69,16980091037),(70,12617965732),(71,136901949841558),(72,1477227412390617093),(73,135252212367508),(74,1860055371419795511),(75,12953575596),(76,14429905031),(78,539804727765020336780639010951),(79,15385615971956776722517),(80,7464738854849071939599551137431577),(81,9187437921543073538102),(82,8389435484),(83,1026926276546101312),(84,67076048437327),(85,864795043981426716),(86,16711901399),(87,16712016101),(88,391859901187727385),(89,1026942221612621924),(90,12685000861),(91,12953559214),(92,16980091054),(93,135252212572310),(94,14631444625),(96,15235055764),(97,1270064574820999191),(98,53881573171255),(99,136353871831094),(100,14429692051),(101,125358822826131),(102,1153046861885243408),(103,12617924741),(104,55531914633293),(105,125906028044421),(107,1002816059063645395572853194758),(108,68726255444047),(109,120960709206169),(110,972895727750684819),(111,1876133),(112,391859900852183065),(113,16577429668),(115,125906363555973),(116,122609774280788),(117,1139548706716352662),(118,32038895677780574146494492),(119,1112516666679001252),(120,11007107219),(121,8560320698774942154901),(122,972865490711142548),(123,14430150813),(124,24092794957),(125,12282290311),(126,14295728275),(127,10537312403),(128,13135396887104307363844),(129,14161313940),(130,10537345173),(131,14295441557),(132,12953559197),(134,10537312390),(135,229256563826773),(136,1032479775607034764196990779421),(137,8117414157133615865989),(139,1031430429822206102),(140,15637618825),(141,15369470135),(142,15369429140),(143,118757793144968),(145,93699683966848507889303607),(146,864794492816900160),(147,12819292332),(148,135252883775671),(151,15681344921747711213615),(152,67102467358088673363148942),(153,125351036977176),(154,16711983257),(156,391859902127546423),(157,106114818744468),(169,96768164659336),(188,14094924829706951254067),(196,16711983319),(199,1441187618577653777),(200,883921228310606449094791766041),(213,12819341489),(214,1121518367771648213),(220,12953460909),(224,12953460881),(227,15637815461),(228,12282355879),(234,7047507517102942773384),(264,139102651064468),(266,120960709206212),(274,136905708314840),(278,16644178001),(291,936844940499099788),(292,1116997173474549892),(296,68726255239228),(298,2072769),(309,32644908294248910180327486),(311,124830667646190452587905074),(312,14021182889409796472877),(319,27717525629),(327,24696946767),(328,1657500589095370797),(331,28991602750),(337,1026879544684617793),(343,563005484463005721),(356,16711868540),(380,9187505487084369928276),(381,25636069431),(384,59380406288420),(388,65892951143573497557614727),(389,127555161325607),(390,886397108278406668813215342636),(391,68726255444033),(404,16644751454),(406,1657520382720884781),(409,104465886920854),(414,972865490711134354),(418,1878034033922203674),(422,13577524293914598637676),(449,13577672936343143579711),(450,140754200477925),(465,122113314174702019078783005),(491,68726255444053),(499,1491011),(520,125358017388676),(545,15053020595190753755202),(549,8322211925),(550,8296451425309334873987295448899613),(554,32946955232168386186657838),(557,4612235513113841639501),(567,16980582613),(572,2064508),(574,228705666981956),(575,1711554783766814797),(582,247725469443760135),(585,37783433354946641343520793),(605,16980582615),(613,197370726621249),(621,196818957426771),(628,14832746653),(631,999917878962077846),(633,9482734457606637142166),(649,6896281737245057883437319374520340),(663,7822284264151601283133),(670,139102919516317),(691,1121515617112473664),(698,20771337604794015790745954374455230493),(699,9482621868161883078792),(713,20771337599837721755952508793843449885),(716,139102651064453),(722,292768062317445137),(724,67076987740207),(729,68726255288382),(762,7181353014),(784,4612109404625479065625),(810,562985691576197168),(834,59380406452272),(838,139104865665236),(839,1751958533056086060),(843,67077457707070),(845,37782953658532082238308398),(848,292764215704674336),(854,3547417),(856,3350811),(870,7220787912409933663549492291813412),(873,770135),(878,68726255501372),(881,125359291662422),(890,3547447),(891,1896082519909613618),(901,3547457),(907,3481929),(910,32040039506532928642973762),(914,954846144130785364),(921,1026920776303419446),(934,1580821747216007212),(939,3416421),(941,3481957),(944,68726255222822),(946,3449191),(947,3481959),(956,3481969),(961,55313964661118766353457176),(970,229259248238693),(975,3137893),(1004,7674638256168252833927),(1061,68726255304769),(1067,67074370494502),(1095,47834460373014),(1123,14020088513048594620445),(1130,19647258425742142872952854),(1141,3383607),(1143,3416445),(1153,3383679),(1154,3137917),(1167,16644317248),(1168,27716534334),(1170,125358352932996),(1175,3416405),(1178,25636610142),(1183,25636610110),(1186,47833118089233),(1200,262470492037476332793191841836),(1215,1031448570488528965),(1222,1261023840260243473),(1227,3514709),(1232,140750441390181),(1238,3383655),(1244,68726255239216),(1250,3121509),(1261,25636118587),(1262,3449161),(1273,1441187618577842208),(1282,8412404431376664789092),(1285,208915598639164),(1291,37783433354935644885319712),(1294,1711436586065338413),(1295,3514697),(1305,13134568224772870938629),(1309,1116978479696093205),(1335,27716673598),(1339,1441220604597878829),(1366,1108003718115508287),(1368,136905708339353),(1370,7707625171273014369665196663193646),(1379,9076798001593970188423),(1385,1126035162075381938),(1388,17181909207),(1390,12544348966810663755796),(1393,68724174864422),(1394,140754200477909),(1398,16711868609),(1402,1117010917370028164),(1408,47834259046422),(1414,195720318328917),(1435,229256563826756),(1441,1108007568553975958),(1443,14430150839),(1452,27918090278),(1462,24025800742),(1472,1531305793096966229),(1477,1139528367697477686),(1492,1396149973036507155),(1509,208915598712892),(1520,24025423879),(1525,4501298320949949734937),(1545,1616826354777866278),(1560,130307430326404),(1562,421967748591690496340042742049644080152580),(1564,2535563671855448907461402672087084),(1575,391858251719172118),(1576,139104933036248),(1578,24025980966),(1598,24025776207),(1602,972865490711117959),(1616,195721459179588),(1631,195720318328868),(1642,1396151622304153622),(1652,24025800791),(1656,140750441922748),(1669,136904768684225),(1691,1130525566757953671),(1693,11806208975238779346969),(1706,136904768684215),(1708,972863841443692692),(1721,139102651064516),(1742,5111741693517791455449574748192925),(1781,262471399174598936929398964252),(1795,24025686067),(1856,1603350193599184932),(1913,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695955 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x248438086a300f5 0x1234292871d0832 0x3940ec84c30d42 0x199c46284d9002e) (w 0x198c31b85f90bf6 0x233412a8889074a 0x624030802b115e 0xa443a6401787ce)) (q (w 0x26b40148779025e 0x1cac398870b0dea 0x199c2fd80170e6a 0x231426c82fb0cc6) (w 0x233412a8889074a 0x26c09840178312 0x1d400c83090053 0x14f406481130246))) (q (q (w 0x157412a85490116 0x35c1d1409b83e6 0x1f1c04d88050026 0x1d940c78ba917c2) (w 0x1e9438586f50d5a 0x22241d280170f56 0x23141f388cd04aa 0x5e0c4806102aa)) (q (w 0xd1435880c319a9 0x258422182eb06b6 0x10d42c4897e8137 0x125c20c8c7d051e) (w 0x1de43d2876513ba 0x147404440bf8f4e 0xa4423f80bf0136 0x1bd449788ef0ef2)))) (q (q (q (w 0x1e9c11e823f0e16 0x215c0c587ab0f46 0xf9c1d280250cc6 0x22bc31888c502aa) (w 0x6e404140898056 0x141ed8007029a 0x70411640838212 0x19341aa83db0706)) (q (w 0x1cc44cb87790f36 0x282061c39d0c62 0x1da44d68a1f0ee6 0x144c24b841918fa) (w 0x2b7426485fd07f6 0x201451d85270186 0xeac2a7891f0106 0xbec3318935073a))) (q (q (w 0x18c446284d907ce 0x22bc00b80891112 0x37c03081550056 0x1a6c13840a18312) (w 0xf5400040c39872 0x5340418ac709e6 0x8040c4855d00a2 0x1a430b80e3000a)) (q (w 0x149c40280df0212 0x11fc5f0844300b6 0x24bc477809f0eca 0x2843d187a5017e) (w 0x231400b80891112 0x37c1f3802b115e 0x3152000c0610312 0x1642b85fb1826))))) (q (q (q (q (w 0x5e43f8aed115d 0x16e23c80670d19 0x26a030c2c70615 0x1bd453b88c708fe) (w 0x1e4439587a3047a 0x24fc42b82970e02 0x4e420d8a6f0aa2 0x18c44448329074a)) (q (w 0x23143f384790076 0xac039868d115e 0x13a2033c00107ce 0x16142c087c7093e) (w 0x19cc2d281e90a9e 0xefc1d280250c42 0x11e409581550a1a 0x9645c88af0d1a))) (q (q (w 0x1dcc34d80c30c91 0x25411e83a90f22 0x106c4478c4f0aa2 0x129c31880a90da6) (w 0x22bc462812b08f2 0xac03388b90d1a 0x12000c00107ce 0x18632a83a500c2)) (q (w 0x1842b340678fae 0x1a6035887e80c3 0x2541d487911569 0x2a462782a70aa2) (w 0x1ac05586d30836 0x4ac03484a701c2 0x11e4318806700c2 0x894558866b0ce2)))) (q (q (q (w 0x1540778355070a 0xac06f8001015e 0xac6ce400187ce 0x91c0d280c080c3) (w 0x534014809c80cf 0x152405e81130032 0x32403a853d0116 0x21da014c1f30aba)) (q (w 0x1eda034c0010312 0x251405a806100ce 0x15e407088670fe6 0xd542bd85710ce2) (w 0x3bc3ea862b0c4e 0x37c09a80af00aa 0x21dc436886f1716 0x6000802b00d2))) (q (q (w 0x6202ac14f011d 0x406f80e701e2 0x34c07f801880c3 0x19e000811d010e) (w 0xcd457a802d03a9 0x233405c81c90176 0x47408d80df010e 0x231a016c0010c3e)) (q (w 0x24bc4778add0bf2 0xcd439281d480d3 0x21c01581c90176 0x408e811b01be) (w 0x22601588ae8107 0x2ab449f408b8312 0x21c50587911206 0xb440285270c3e)))))) (q (q (q (q (q (w 0x26403381890116 0xb6000811b06aa 0x2e4041861d115d 0x20e01580010236) (w 0xe8407c869b0069 0x1dcc2a98551074e 0x8ec2c48ae30b6e 0x3cc20d80810da6)) (q (w 0x22430e80af0022 0x223445380831162 0x37c043802b1156 0xb4000811d0236) (w 0xb4015805a806b 0x6ac0a9405b806a 0x18402080fb0492 0x408d80df01ce))) (q (q (w 0x4341dd82488107 0x2c440280d3016a 0xd408d811d010e 0x1f9c01688b90002) (w 0x1a45ac40838106 0xe7404740698ffa 0x106c5808ae30242 0x3cc2c48069094e)) (q (w 0x18c00880670476 0x16c041861d015e 0x21c015802d006a 0x47406a811b01be) (w 0x1c9408b40118002 0x2dc02c81c902a6 0x46c06f802b10fe 0xae0088001023a)))) (q (q (q (w 0x22e43f380e11009 0xd54444803b0212 0xb400880010236 0x3843fa40358056) (w 0x220403080670fae 0x1874057812900c6 0x44016802b006a 0x406f811b06aa)) (q (w 0x3f406780188003 0x1e403f80188023 0x1fc006806c8057 0x3ec05c8010801b) (w 0x13c09383330392 0x1bc0934011810e 0x53c06483370032 0x26430f802d810e))) (q (q (w 0x187c0438aac806b 0x79c04b83da80b3 0x1dc09d405b8212 0x249423887d880c3) (w 0x1e00080070822 0xb630d80990059 0x24c19c80fb0055 0x1561ce805480c7)) (q (w 0x1f9a033c51b0359 0x21c03140698076 0x7bc07a816e80c7 0xcf2036c1070a0e) (w 0x14040f7813d01ba 0x1e60828d5880df 0x12dc0a480eb15a5 0x26402780cf0032))))) (q (q (q (q (w 0x6600080870c3e 0x6402181c90171 0x219a00cc087009e 0x2faa021c87f168e) (w 0x21dc402863106d6 0x41c2bb80da809f 0x20e025887680ff 0x21c0068ef30021)) (q (w 0x11e4346804b10ee 0xda008c00109b2 0xec3fa40378c2e 0x12c5c5403b8f96) (w 0x2222044c01b0002 0xdc030406980d2 0xde00081090a86 0x3403180cb0099))) (q (q (w 0x3630e80870a0a 0x21c285801d1561 0x4025404d8c3a 0x18603780728097) (w 0x200413540638fce 0x17441df836b0a5e 0x1e8c2168b3680df 0x1744425893f0d2e)) (q (w 0x12ec00d808b8c62 0x1843f087d5074a 0x186000806300e6 0x13fc6aa80870039) (w 0x5443c18250803b 0x8ec19a8339073a 0x743f084cb16da 0x1840438c510036)))) (q (q (q (w 0x18c039861b09fe 0x2414463401d8002 0x1ffc45483a5127e 0x186000863110e2) (w 0x1c32e856d1a6d 0x13e40158c31008a 0x8442a085991ae6 0x1c5c04840078002)) (q (w 0x1ec2f681010d52 0x22bc1ff826b0322 0x1a3c16380070d7e 0xd9c1ac89f306aa) (w 0xa440280131a76 0x5541df818f0f8e 0x162c23c88c507ce 0x1411f823d1182))) (q (q (w 0x1e0008877074a 0x1b3422a8a331869 0x276c2fd8637065a 0x1de45d48c7d0cc6) (w 0x23ac4d689030eae 0x1c38087030e0e 0xf9c2c58005047a 0x21dc1d288c51182)) (q (w 0x72002c01d0002 0x23141354007809e 0x22bc1d288c10ba2 0x21dc003800101ee) (w 0x64002c3e7000a 0xd4402400788f2 0x2c02c8a1706d6 0x446085d10c62))))))) (q (q (q (q (q (q (w 0x3282002c005000e 0x415140078f3e 0xdac09088d48027 0x1b8c3ff8b4303b2) (w 0x407b801d10e2 0x2942ae80668033 0x1430d82c90032 0x1f0c05980568033)) (q (w 0x7a43d5870b031e 0x1b8c03083a5127e 0xa6000801d10e2 0xd5427786f50245) (w 0x94403784150f56 0x13fc074884b127e 0xae1d280050592 0xac00983a50065))) (q (q (w 0x30e2009c0050592 0x31f41d383a1059a 0x132c13580a50d0a 0x17d443687330b16) (w 0x6401485d10026 0x1416484ff015a 0x3a009c00107ce 0xdac46380e511de)) (q (w 0x2c04388a90ffe 0x1fdc135400f8002 0xefc50b836b0a5e 0x3c02a85d10c62) (w 0x18c430d8b47005a 0xc6c2fa800b0592 0x1600e80050026 0x22c002804b1175)))) (q (q (q (w 0x41d280051166 0x22e2007c00510de 0xc32001c0050006 0x285c4dc835b06d2) (w 0x2db411d8335073a 0x22e430e858b0996 0x22cc00186310ba2 0x21c18d8005116a)) (q (w 0xe000800f0016 0x1634786bf0109 0x841648003005d 0x149c00b400f8006) (w 0x29408f807f0076 0x2b6431587d70232 0x1a457685670c36 0x4e00080030266))) (q (q (w 0x44608aed1105 0xfe400389348033 0x1e0d682150a9e 0x26b4481817904dd) (w 0x1c00b8b0d0eaa 0x186c2c580a50a36 0x18c444488670ace 0x1e00180190ba2)) (q (w 0xf41fc805f0b65 0x13e4052851b042a 0xbec061401d8032 0x11f43ba87a30f32) (w 0xffc087851d0eb6 0x7400b80a5161a 0x642e886310b52 0x21dc57688c50006))))) (q (q (q (q (w 0x3c1f3800715da 0xb415787f4800f 0x6418d88890086 0x5c57680c6802f) (w 0x1c001831b0026 0x80401b4007801e 0x5e33889a08027 0x220445c88b3001e)) (q (w 0xe00080070006 0x3352002c0270009 0x1b43f0812b1c0e 0x1eac3d286f50eca) (w 0xe94237801b127e 0x400188c110e2 0x13642378082800f 0xa007c0010006))) (q (q (w 0x11e40038019861e 0x27145e54007801e 0x1c410d83551d02 0x135c30b810307f2) (w 0x14142a180770092 0x11e402988ae801f 0x6e00184d90896 0x22bc46283e704d5)) (q (w 0x23042e88877074a 0x7600080070036 0x1e4642807d1409 0x142c08281fb023e) (w 0x6c00c80010fc2 0x6a00ec01d000e 0x6c00e80610032 0x9443b401b800e)))) (q (q (q (w 0x6c003800309b2 0xc26c8088803b 0x9603580028043 0xc012830f10e1) (w 0x1c00e80210036 0x11bc01140078002 0xc2258479005e 0x1a1400283008037)) (q (w 0x116c2c98110800b 0xe7449f86970f46 0x247c00282c707b6 0xf9c1aa835f06e2) (w 0x3642e88889118a 0x23042d4858b0006 0x21dc003801b0c62 0x136c37b40058002))) (q (q (w 0x1e443cb831d135a 0x2f2c12886dd0ec2 0xc2c58005003b 0x6c46088770c62) (w 0x4c4028001000e 0x942002c0071112 0xf6c141839d01da 0x8608481f500b6)) (q (w 0xc4180821b00c9 0x16a40628021058e 0x6c2e886310b16 0x22bc2538493100a) (w 0x21dc46085d1000a 0xc0348889118a 0x4003801b0c62 0x1b400b87d6800b)))))) (q (q (q (q (q (w 0x86000801b0266 0x162c318801d0005 0x29c2ba86d2803b 0x16a400e835f06e2) (w 0x220c442800f0fea 0x6c31883e70006 0x3e0008007000a 0x25406686a31319)) (q (w 0xc09587ff0836 0x9fc3aa40238002 0x86c0e38cbf07ba 0x174400e835501c6) (w 0x4c6858ae50046 0x141400d800f0ce2 0x3e00380050042 0x6c00780a310cd))) (q (q (w 0x7a007c005000e 0x49428580150082 0x4cc00e83550fae 0x4cc00b80010036) (w 0xc02009c0010036 0x124c07682870516 0x7425385a9018a 0x221443f85d10b16)) (q (w 0x431880031106 0x26840288022802b 0x6c00980150ce2 0x219c00b88708027) (w 0x6c002800f0026 0xa002c001000e 0x1e5404640078022 0x1b7433083550f46)))) (q (q (q (w 0x1c2e88631000a 0x2f2a007c0011182 0x1e9c2218deb089a 0x3442a888ef0ee6) (w 0x3c3b189ad0ece 0x3642c58ce9014a 0x18c444f88c50006 0x446080070ba2)) (q (w 0xf5c457400f897a 0x1c4608003001e 0x17423c40078002 0x1c00184d90896) (w 0x64007c001000a 0x1400680068023 0x134002400d8002 0x443f04013800e))) (q (q (w 0x1c2009c0010026 0xfc05a86471702 0x11fc50e834d0072 0x1cac3b9804700ea) (w 0x1f0c38087910e22 0x2040f485510012 0x1ffc36989450836 0x440548895117a)) (q (w 0x3c31880870636 0xbe4058800b094e 0x1c00684d9000a 0x2600080130006) (w 0x19c409483b519e1 0x2e00280070c3a 0x2400583d71105 0xc26c800d05f2))))) (q (w 0x40078005000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h44 h51 h56 h58 h59 h63 h64 h79 h92 h100 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u112 Z819 112),(R u36 Z1727 36),(R u57 Z2928 57)⟩,⟨⟨(R Z190 u100 100),Z4069,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),Z3327⟩,⟨Z492,Z1296,(R u112 Z2256 112),Z3614⟩,⟨(R u79 Z648 79),Z1536,(R u112 Z2484 112),Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z904 u20 20),(R u51 Z1782 51),Z3084⟩,⟨⟨(R u79 Z335 79),(R Z4098 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1111 85),(R u112 Z2052 112),Z3424⟩,⟨Z512,(R (R Z1363 u28 28) u59 59),Z2339,Z3666⟩,⟨Z709,(R u63 Z1557 63),Z2583,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4021 u20 20),Z88,Z88⟩,(R Z957 u20 20),(R u37 Z1875 37),(R Z3155 u127 127)⟩,⟨⟨(R u1 Z408 1),(R Z4145 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1169 85),(R (R Z2138 u44 44) u58 58),Z3491⟩,⟨Z547,(R u21 Z1449 21),(R u112 Z2367 112),Z3724⟩,⟨(R u79 Z767 79),Z1608,(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u37 Z1910 37),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨Z470,(R Z1230 u120 120),(R (R Z2191 u44 44) u59 59),Z3564⟩,⟨(R (R Z591 u28 28) u44 44),Z1511,(R u79 Z2421 79),Z3784⟩,⟨(R (R Z801 u15 15) u48 48),Z1656,Z2796,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3981 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z830,Z1737,(R u121 Z2937 121)⟩,⟨⟨(R Z271 u5 5),(R Z4076 u60 60),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1080 21),(R u101 Z1986 101),Z3333⟩,⟨Z498,(R (R Z1312 u28 28) u58 58),Z2265,Z3618⟩,⟨(R Z669 u69 69),Z1540,Z2488,Z3854⟩⟩,⟨⟨⟨Z61,Z4002,Z61,Z61⟩,Z922,(R (R Z1812 u100 100) u115 115),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z359,Z4116,Z359,Z359⟩,(R u21 Z1130 21),(R u57 Z2070 57),Z3436⟩,⟨Z521,(R Z1367 u59 59),Z2349,Z3684⟩,⟨Z716,(R u63 Z1566 63),(R Z2591 u122 122),Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4028 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z985 u115 115),(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,(R (R Z2143 u44 44) u58 58),Z3501⟩,⟨Z554,(R u85 Z1478 85),(R u112 Z2371 112),Z3749⟩,⟨(R u79 Z771 79),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3916⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4051,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u63 (R (R Z3237 u55 55) u59 59) 63)⟩,⟨Z474,(R u57 Z1245 57),(R Z2196 u59 59),Z3570⟩,⟨Z606,Z1515,(R u112 Z2466 112),Z3791⟩,⟨(R u112 (R u79 Z807 79) 112),(R u37 (R u1 Z1666 1) 37),(R Z2803 u120 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z849 1) 21),(R Z1761 u100 100),(R u121 Z2941 121)⟩,⟨⟨Z288,Z4083,Z288,Z288⟩,(R u21 Z1085 21),(R u101 Z1997 101),Z3339⟩,⟨Z502,(R (R Z1336 u92 92) u122 122),(R u37 Z2278 37),Z3652⟩,⟨Z690,Z1544,Z2548,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4011 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u36 Z1825 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z392,Z4122,Z392,Z392⟩,(R u21 Z1143 21),(R u121 Z2096 121),Z3449⟩,⟨(R Z533 u15 15),Z1385,(R Z2353 u48 48),Z3712⟩,⟨Z720,(R u79 Z1582 79),(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3899⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1022,(R u101 Z1896 101),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z447 65),(R Z1203 u20 20),(R Z2166 u122 122),Z3521⟩,⟨Z558,(R u85 Z1488 85),(R u63 Z2394 63),Z3757⟩,⟨(R u79 Z775 79),(R (R Z1632 u28 28) u64 64),(R u56 Z2764 56),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4057,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1061 85),(R u101 Z1938 101),(R u112 Z3309 112)⟩,⟨Z479,(R u121 Z1268 121),Z2219,Z3577⟩,⟨(R Z615 u92 92),Z1520,(R u112 Z2473 112),Z3823⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1692 65) 101),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z875 65) 85),(R u51 (R u36 Z1771 36) 51),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4092,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u56 (R u36 Z2023 36) 56),Z3401⟩,⟨Z506,(R (R Z1340 u92 92) u122 122),Z2325,Z3658⟩,⟨Z702,Z1550,(R (R Z2565 u52 52) u58 58),Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4017 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z402,(R Z4130 u60 60),Z402,Z402⟩,(R u85 Z1158 85),(R u121 Z2109 121),Z3471⟩,⟨(R u79 Z543 79),(R Z1391 u92 92),(R u112 Z2359 112),Z3718⟩,⟨(R u79 Z761 79),(R u79 Z1591 79),Z2688,Z3903⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1031,Z1905,(R Z3206 u122 122)⟩,⟨Z462,Z1219,Z2170,Z3540⟩,⟨Z567,Z1503,(R u112 (R u79 Z2412 79) 112),Z3778⟩,⟨Z789,Z1647,(R u56 Z2768 56),Z3926⟩⟩,⟨⟨⟨Z178,Z4063,Z178,Z178⟩,(R u85 Z1066 85),Z1957,Z3319⟩,⟨Z486,(R u121 Z1280 121),(R u112 Z2250 112),Z3598⟩,⟨(R (R Z640 u5 5) u15 15),Z1529,(R u112 Z2478 112),Z3829⟩,⟨Z815,Z1712,(R u57 Z2924 57),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3956,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u112 Z821 112),(R u36 Z1728 36),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z191 u100 100),Z4071,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1076,(R u37 Z1971 37),Z3328⟩,⟨Z495,Z1305,Z2259,Z3615⟩,⟨Z651,Z1537,(R u112 Z2485 112),Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3997,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z906 u20 20),Z1783,Z3095⟩,⟨⟨(R u79 Z343 79),Z4099,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1112 85),(R (R Z2060 u100 100) u120 120),Z3432⟩,⟨Z515,(R (R Z1364 u28 28) u59 59),Z2346,Z3668⟩,⟨Z713,Z1558,Z2586,Z3882⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4023 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,(R u37 (R Z1888 u5 5) 37),Z3158⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),(R (R Z2140 u44 44) u58 58),Z3495⟩,⟨Z548,(R u21 Z1461 21),(R u112 Z2368 112),Z3742⟩,⟨(R u79 Z768 79),Z1609,(R u37 (R u21 Z2719 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4047 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1039 u92 92),(R u37 Z1911 37),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨Z471,Z1235,(R (R Z2193 u44 44) u59 59),Z3566⟩,⟨Z595,Z1512,(R u79 Z2426 79),Z3786⟩,⟨(R u79 Z804 79),(R Z1657 u92 92),Z2797,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z836 1) 21),Z1755,(R u121 Z2938 121)⟩,⟨⟨Z284,Z4077,Z284,Z284⟩,(R u21 Z1081 21),(R u101 Z1987 101),Z3335⟩,⟨Z499,(R Z1313 u58 58),(R u112 Z2268 112),Z3619⟩,⟨Z671,Z1541,(R u57 (R u51 Z2490 51) 57),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,Z923,(R (R Z1814 u100 100) u115 115),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z370,Z4118,Z370,Z370⟩,(R u21 Z1131 21),(R u57 Z2074 57),Z3437⟩,⟨Z522,Z1379,(R Z2350 u48 48),Z3707⟩,⟨Z717,(R u63 Z1571 63),(R Z2592 u122 122),Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4029 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z988 u115 115),(R u101 Z1892 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u56 Z1191 56),Z2147,Z3505⟩,⟨(R u79 Z555 79),(R u85 Z1482 85),Z2374,Z3752⟩,⟨(R u79 Z772 79),(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3918⟩⟩,⟨⟨⟨Z152,Z4052,Z152,Z152⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u112 Z3302 112)⟩,⟨Z475,(R u57 Z1248 57),Z2211,Z3572⟩,⟨(R Z612 u92 92),Z1516,(R u112 Z2467 112),Z3792⟩,⟨(R u79 Z808 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2854 u115 115) u120 120) u127 127),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z862 65) 85),(R Z1762 u100 100),(R u121 Z2942 121)⟩,⟨⟨Z290,Z4084,Z290,Z290⟩,(R u85 Z1103 85),Z2009,Z3341⟩,⟨Z503,(R (R Z1337 u92 92) u122 122),(R u37 Z2287 37),Z3653⟩,⟨Z694,Z1545,Z2560,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4012 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z927,(R u36 Z1831 36),(R u57 Z3111 57)⟩,⟨⟨Z395,Z4125,Z395,Z395⟩,(R Z1154 u55 55),(R u121 Z2100 121),Z3454⟩,⟨(R u79 Z539 79),(R Z1388 u92 92),(R Z2355 u48 48),Z3713⟩,⟨Z721,Z1584,(R (R (R u51 Z2618 51) u52 52) u59 59),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,(R u101 Z1898 101),Z3192⟩,⟨Z455,Z1213,(R Z2167 u122 122),Z3522⟩,⟨Z562,Z1496,(R u63 Z2399 63),Z3763⟩,⟨(R u79 Z776 79),Z1636,(R u56 Z2765 56),Z3923⟩⟩,⟨⟨⟨Z172,Z4059,Z172,Z172⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R (R Z3312 u120 120) u127 127)⟩,⟨Z480,(R u121 Z1271 121),Z2220,Z3578⟩,⟨(R Z616 u92 92),Z1521,(R u112 Z2474 112),Z3826⟩,⟨(R u112 (R u79 Z812 79) 112),(R u101 (R u65 Z1698 65) 101),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,Z883,(R u51 (R u36 Z1773 36) 51),(R u121 Z3028 121)⟩,⟨⟨(R u79 Z331 79),Z4093,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1108 85),(R u36 Z2024 36),Z3410⟩,⟨Z507,Z1341,Z2329,Z3661⟩,⟨Z703,Z1551,(R (R Z2567 u52 52) u58 58),Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4018 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3137 121)⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,(R u85 Z1159 85),Z2112,Z3473⟩,⟨(R u79 Z544 79),(R Z1392 u92 92),Z2362,Z3719⟩,⟨(R u79 Z762 79),(R u79 Z1596 79),(R (R (R Z2694 u100 100) u115 115) u120 120),Z3904⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1034,(R u37 Z1906 37),(R Z3207 u122 122)⟩,⟨Z463,Z1220,Z2181,Z3545⟩,⟨(R (R Z588 u28 28) u44 44),Z1504,(R u112 Z2413 112),Z3780⟩,⟨Z791,(R Z1653 u92 92),Z2770,Z3927⟩⟩,⟨⟨⟨Z179,Z4065,Z179,Z179⟩,(R u85 Z1068 85),Z1958,Z3321⟩,⟨Z488,Z1282,Z2252,Z3602⟩,⟨(R (R Z642 u5 5) u15 15),Z1530,(R u112 Z2480 112),Z3830⟩,⟨(R u112 Z816 112),(R u36 Z1723 36),(R u57 Z2925 57),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3958 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u112 Z822 112),Z1729,(R u121 Z2935 121)⟩,⟨⟨Z247,Z4073,Z247,Z247⟩,(R u21 Z1077 21),(R Z1983 u55 55),Z3329⟩,⟨Z496,(R (R Z1310 u28 28) u58 58),(R u112 Z2261 112),Z3616⟩,⟨(R u79 Z656 79),Z1538,(R u112 Z2486 112),Z3837⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,(R u51 Z1785 51),(R Z3099 u122 122)⟩,⟨⟨(R u79 Z344 79),Z4100,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1128,Z2064,Z3433⟩,⟨Z516,(R (R Z1365 u28 28) u59 59),Z2347,Z3670⟩,⟨Z714,(R u63 Z1560 63),(R Z2588 u122 122),Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4024 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,(R u101 Z1889 101),Z3166⟩,⟨⟨Z429,(R Z4156 u60 60),Z429,Z429⟩,Z1180,(R (R Z2141 u44 44) u58 58),Z3496⟩,⟨(R u79 Z550 79),Z1470,(R u112 Z2369 112),Z3746⟩,⟨(R u79 Z769 79),Z1614,(R u37 (R u21 Z2720 21) 37),Z3913⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R Z1040 u92 92),(R u37 Z1913 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z472,(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),Z3568⟩,⟨Z600,Z1513,(R u112 Z2462 112),Z3787⟩,⟨(R u79 Z805 79),(R Z1658 u92 92),Z2799,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z842 1) 21),Z1758,(R u121 Z2939 121)⟩,⟨⟨Z285,Z4081,Z285,Z285⟩,(R u21 Z1082 21),(R u101 Z1988 101),Z3337⟩,⟨Z500,(R (R Z1314 u28 28) u58 58),(R Z2273 u100 100),Z3620⟩,⟨Z684,Z1542,(R Z2537 u115 115),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,(R u36 Z1819 36),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z383,Z4119,Z383,Z383⟩,(R u21 Z1140 21),(R u57 Z2080 57),Z3439⟩,⟨Z528,Z1381,(R Z2351 u48 48),Z3708⟩,⟨Z718,(R Z1574 u15 15),(R Z2593 u122 122),Z3895⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4031 u20 20) u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R u101 Z1894 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4165 u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 Z1197 56),Z2161,Z3517⟩,⟨(R u79 Z556 79),(R u85 Z1484 85),Z2375,Z3754⟩,⟨(R u79 Z773 79),(R Z1630 u64 64),(R u101 (R u85 Z2746 85) 101),Z3920⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4054,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),Z3303⟩,⟨Z477,(R u57 Z1251 57),Z2217,Z3574⟩,⟨Z613,Z1518,(R u112 Z2471 112),Z3816⟩,⟨(R u79 Z809 79),(R u37 (R u1 Z1677 1) 37),(R u56 Z2875 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z868 65) 85),Z1765,(R u121 Z2943 121)⟩,⟨⟨Z291,Z4087,Z291,Z291⟩,(R u85 Z1104 85),Z2011,Z3351⟩,⟨Z504,(R (R Z1338 u92 92) u122 122),(R u37 Z2290 37),Z3654⟩,⟨Z697,Z1546,(R (R Z2562 u52 52) u58 58),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,Z929,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z3112 57)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R u85 Z1156 85),(R u121 Z2102 121),Z3456⟩,⟨Z541,(R Z1389 u92 92),(R u112 Z2356 112),Z3715⟩,⟨Z723,(R u79 Z1585 79),(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,(R u101 Z1901 101),Z3200⟩,⟨Z459,Z1214,(R Z2168 u122 122),Z3524⟩,⟨Z565,Z1500,(R (R Z2404 u15 15) u48 48),Z3775⟩,⟨Z777,Z1641,(R u56 Z2766 56),Z3924⟩⟩,⟨⟨⟨Z173,Z4060,Z173,Z173⟩,(R u85 Z1064 85),(R u101 Z1940 101),Z3317⟩,⟨Z481,(R u121 Z1274 121),Z2221,Z3579⟩,⟨(R Z617 u92 92),Z1524,(R u112 Z2475 112),Z3827⟩,⟨(R u112 (R u79 Z813 79) 112),(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,(R u36 Z1774 36),(R u121 Z3029 121)⟩,⟨⟨Z333,Z4094,Z333,Z333⟩,(R u85 Z1109 85),(R u56 (R u36 Z2030 36) 56),Z3412⟩,⟨Z509,Z1352,Z2335,Z3663⟩,⟨Z705,Z1553,Z2579,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4019 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u51 Z954 51),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z3138 121)⟩,⟨⟨Z404,Z4142,Z404,Z404⟩,(R u85 Z1166 85),Z2117,Z3475⟩,⟨(R u79 Z545 79),Z1393,Z2365,Z3721⟩,⟨(R u79 Z764 79),(R Z1601 u127 127),(R (R (R Z2696 u100 100) u115 115) u120 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1036 u92 92),(R u37 Z1907 37),(R Z3209 u122 122)⟩,⟨Z466,Z1222,Z2183,Z3546⟩,⟨(R (R Z589 u28 28) u44 44),Z1507,(R u112 (R u79 Z2415 79) 112),Z3782⟩,⟨Z794,(R Z1654 u92 92),Z2771,Z3929⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,(R u85 Z1069 85),(R u37 Z1959 37),Z3322⟩,⟨Z489,Z1288,Z2253,Z3608⟩,⟨(R u79 Z645 79),Z1532,(R u112 Z2482 112),Z3831⟩,⟨Z817,(R u36 Z1724 36),(R u57 Z2926 57),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3959,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u112 Z823 112),Z1732,(R u121 Z2936 121)⟩,⟨⟨Z262,Z4074,Z262,Z262⟩,(R u21 Z1078 21),(R u101 Z1985 101),Z3331⟩,⟨Z497,(R (R Z1311 u28 28) u58 58),(R u112 Z2262 112),Z3617⟩,⟨(R u79 Z660 79),Z1539,(R u112 Z2487 112),Z3841⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,Z920,Z1809,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,Z1129,(R u57 Z2067 57),Z3434⟩,⟨Z520,(R (R Z1366 u28 28) u59 59),Z2348,Z3680⟩,⟨Z715,(R u63 Z1562 63),(R Z2589 u122 122),Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4026 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,(R u101 Z1890 101),Z3178⟩,⟨⟨(R u65 Z434 65),(R Z4157 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,(R Z2142 u58 58),Z3500⟩,⟨(R u79 Z551 79),(R u85 Z1475 85),(R u112 Z2370 112),Z3747⟩,⟨(R u79 Z770 79),Z1620,(R u101 (R u85 Z2736 85) 101),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,(R Z1041 u92 92),(R u101 Z1932 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨Z473,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),Z3569⟩,⟨Z604,Z1514,(R u112 Z2464 112),Z3789⟩,⟨(R u79 Z806 79),Z1659,(R Z2802 u120 120),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1760 u100 100),(R u121 Z2940 121)⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z3338⟩,⟨Z501,Z1331,Z2276,Z3635⟩,⟨Z687,Z1543,Z2541,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,(R u36 Z1822 36),Z3105⟩,⟨⟨Z386,(R Z4121 u60 60),Z386,Z386⟩,(R u21 Z1141 21),(R u121 Z2093 121),Z3447⟩,⟨Z532,Z1384,(R Z2352 u48 48),Z3710⟩,⟨Z719,Z1580,(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1019,(R u101 Z1895 101),(R Z3183 u58 58)⟩,⟨(R u65 Z443 65),(R u56 Z1202 56),(R Z2164 u122 122),Z3519⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),Z2382,Z3756⟩,⟨(R u79 Z774 79),(R (R Z1631 u28 28) u64 64),Z2753,Z3921⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4055,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R u112 Z3306 112)⟩,⟨Z478,(R u121 Z1265 121),Z2218,Z3575⟩,⟨(R Z614 u92 92),Z1519,(R u112 Z2472 112),Z3817⟩,⟨(R u112 (R u79 Z810 79) 112),(R u37 (R u1 Z1678 1) 37),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),(R u121 Z2944 121)⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),(R u56 (R u36 Z2017 36) 56),Z3378⟩,⟨Z505,(R Z1339 u122 122),(R u101 Z2304 101),Z3656⟩,⟨Z698,Z1547,(R (R Z2563 u52 52) u58 58),Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R u65 Z68 65),(R u65 Z68 65)⟩,Z930,(R (R u36 Z1840 36) u44 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R u85 Z1157 85),(R u121 Z2106 121),Z3458⟩,⟨Z542,(R Z1390 u92 92),(R u112 Z2358 112),Z3716⟩,⟨(R u79 Z756 79),(R u79 Z1587 79),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1028,(R u101 (R Z1904 u69 69) 101),(R Z3205 u122 122)⟩,⟨Z460,Z1216,(R Z2169 u122 122),Z3525⟩,⟨Z566,Z1501,(R u112 Z2409 112),Z3776⟩,⟨Z788,Z1646,(R u56 Z2767 56),Z3925⟩⟩,⟨⟨⟨Z175,(R Z4062 u60 60),Z175,Z175⟩,(R u85 Z1065 85),(R u101 Z1941 101),Z3318⟩,⟨Z484,(R u121 Z1277 121),Z2222,Z3591⟩,⟨Z618,Z1527,(R u112 Z2477 112),Z3828⟩,⟨Z814,(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3995,(R u1 Z38 1),(R u1 Z38 1)⟩,Z903,(R u51 (R u36 Z1775 36) 51),(R u121 Z3041 121)⟩,⟨⟨(R u79 Z334 79),(R Z4097 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1110 85),(R u112 Z2046 112),Z3417⟩,⟨Z510,Z1358,Z2336,Z3665⟩,⟨Z708,Z1554,Z2580,Z3880⟩⟩,⟨⟨⟨Z87,(R Z4020 u20 20),Z87,Z87⟩,(R u51 Z956 51),(R u37 Z1873 37),(R u121 Z3150 121)⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,(R u85 Z1167 85),Z2124,Z3488⟩,⟨Z546,Z1447,(R u112 Z2366 112),Z3722⟩,⟨(R u79 Z766 79),Z1606,Z2700,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1037 u92 92),(R u37 Z1908 37),(R Z3210 u122 122)⟩,⟨Z469,Z1225,Z2188,Z3563⟩,⟨(R (R Z590 u28 28) u44 44),Z1510,(R u112 (R u79 Z2417 79) 112),Z3783⟩,⟨(R (R Z799 u15 15) u48 48),(R Z1655 u92 92),Z2778,Z3930⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,(R u85 Z1073 85),(R u37 Z1960 37),Z3325⟩,⟨Z491,Z1293,(R u112 Z2255 112),Z3613⟩,⟨(R u79 Z647 79),Z1533,(R u112 Z2483 112),Z3832⟩,⟨(R u112 Z818 112),(R u36 Z1726 36),(R u57 Z2927 57),Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
