import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2712893 : Store4 := (node (node (node (node (node (lf 155655) (lf 15906513101) (lf 2056315) (lf 155655)) (node (lf 10805797015) (lf 9076798002144061571222) (lf 3195179) (lf 10805797015)) (node (lf 1450033) (lf 53332622934096) (lf 126458870415456) (lf 1450033)) (node (lf 140200686117039) (lf 140203773452463) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 2617434119) (lf 16040714383) (lf 1153055660864929980) (lf 2617434119)) (node (lf 12148121765) (lf 8255152219) (lf 3178833) (lf 12148121765)) (node (lf 132504104607889) (lf 1099008066820260036) (lf 132504104607889) (lf 132504104607889)) (node (lf 1613893) (lf 1153054011731607728) (lf 1613893) (lf 1613893))) (node (node (lf 6493974569610265067656) (lf 16175079633) (lf 17249067233) (lf 6493974569610265067656)) (node (lf 96768164659336) (lf 123709890928845) (lf 1474612) (lf 96768164659336)) (node (lf 1098981675319459988) (lf 1108016365720617126) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1468220762757849094) (lf 2023635) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 117110136283269) (lf 46734747664404) (lf 3195139) (lf 117110136283269)) (node (lf 15906349229) (lf 140202833862875) (lf 123158187999296) (lf 15906349229)) (node (lf 106115557187765) (lf 1080994217999302828) (lf 106115557187765) (lf 106115557187765)) (node (lf 118760544960648) (lf 16443547861) (lf 118760544960648) (lf 118760544960648)))) (node (node (node (lf 1204359) (lf 15906611405) (lf 1702429936633724986) (lf 1204359)) (node (lf 6509830161) (lf 123709622509781) (lf 3211569) (lf 6509830161)) (node (lf 62126769446929) (lf 9445746397716005191888) (lf 139653278580836) (lf 62126769446929)) (node (lf 1581121) (lf 1080995317645164718) (lf 1581121) (lf 1581121))) (node (node (lf 13355786375) (lf 62128917192781) (lf 69827176546398) (lf 13355786375)) (node (lf 125906229436549) (lf 9224371956933029675162) (lf 3244397) (lf 125906229436549)) (node (lf 417811) (lf 9003074083391570215076) (lf 417811) (lf 417811)) (node (lf 1459221259950268420) (lf 1007667) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 3025491222364862709779) (lf 5704933395) (lf 141304358904001) (lf 3025491222364862709779)) (node (lf 163831125229612) (lf 1008927827197329612) (lf 1835104) (lf 163831125229612)) (node (lf 3355754518) (lf 66528037642343) (lf 3355754518) (lf 3355754518)) (node (lf 15503909063) (lf 2056371) (lf 15503909063) (lf 15503909063))) (node (node (lf 5838659591) (lf 9003002018649834406036) (lf 3293443) (lf 5838659591)) (node (lf 7449485359) (lf 15101321431) (lf 123159530176596) (lf 7449485359)) (node (lf 12953559213) (lf 69826572574799) (lf 12953559213) (lf 12953559213)) (node (lf 745549) (lf 16712130791) (lf 745549) (lf 745549)))) (node (node (node (lf 4630683653) (lf 7449747535) (lf 17114816699) (lf 4630683653)) (node (lf 15100813457) (lf 16711885015) (lf 3227975) (lf 15100813457)) (node (lf 11879702673) (lf 9445746396616225063072) (lf 11879702673) (lf 11879702673)) (node (lf 35738289045536) (lf 508967238281003088) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 9731907719) (lf 15101206735) (lf 9445881521099734106334) (lf 9731907719)) (node (lf 1324114368627269638) (lf 6241869909) (lf 3285391) (lf 1324114368627269638)) (node (lf 32988906012708) (lf 61029808136231) (lf 32988906012708) (lf 32988906012708)) (node (lf 14295801989) (lf 67076786634802) (lf 14295801989) (lf 14295801989))) (node (node (lf 3556941843) (lf 14698586323) (lf 17249018049) (lf 3556941843)) (node (lf 1417261) (lf 53332690001999) (lf 2031736) (lf 1417261)) (node (lf 8254873627) (lf 62129722662957) (lf 8254873627) (lf 8254873627)) (node (lf 127008023044231) (lf 9224480056518695862450) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1270064576834265106) (lf 1761367) (lf 3277079) (lf 1270064576834265106)) (node (lf 4228243471) (lf 140202699612375) (lf 139652204838996) (lf 4228243471)) (node (lf 4362592315) (lf 13503521126143398363182) (lf 4362592315) (lf 4362592315)) (node (lf 1794255) (lf 16577781975) (lf 1794255) (lf 1794255)))) (node (node (node (lf 13221568645) (lf 14027448519) (lf 1153058959936815292) (lf 13221568645)) (node (lf 55528894341157) (lf 16711950553) (lf 3195211) (lf 55528894341157)) (node (lf 16174686381) (lf 1876069) (lf 16174686381) (lf 16174686381)) (node (lf 1153027620231151776) (lf 132507057660081) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 112161729912964) (lf 15101206733) (lf 9445881518900173848766) (lf 112161729912964)) (node (lf 127005338427527) (lf 6241820749) (lf 3342715) (lf 127005338427527)) (node (lf 1098981675319574692) (lf 1108016365720846534) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1026937276964839556) (lf 2007251) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 5704425477) (lf 1744981) (lf 141303956250849) (lf 5704425477)) (node (lf 3020201997) (lf 69825364418639) (lf 126455917625396) (lf 3020201997)) (node (lf 4094124085) (lf 16175177901) (lf 4094124085) (lf 4094124085)) (node (lf 14027366537) (lf 16712114357) (lf 14027366537) (lf 14027366537))) (node (node (lf 4093911061) (lf 47834259308566) (lf 3309861) (lf 4093911061)) (node (lf 16040468655) (lf 14967038159) (lf 131955757547606) (lf 16040468655)) (node (lf 8523341871) (lf 140203907735759) (lf 8523341871) (lf 8523341871)) (node (lf 6241755205) (lf 1153058410315284696) (lf 6241755205) (lf 6241755205))))) (node (node (node (node (lf 141838207991812) (lf 14832738501) (lf 8523833435) (lf 141838207991812)) (node (lf 12819112087) (lf 9076770979996205891734) (lf 3244331) (lf 12819112087)) (node (lf 62126769446959) (lf 53332622934048) (lf 131956428636256) (lf 62126769446959)) (node (lf 17114341567) (lf 131407143362735) (lf 17114341567) (lf 17114341567))) (node (node (lf 4764917767) (lf 1712209) (lf 2089087) (lf 4764917767)) (node (lf 15369347237) (lf 8255168603) (lf 3211615) (lf 15369347237)) (node (lf 1466419) (lf 1099008066820260004) (lf 1466419) (lf 1466419)) (node (lf 55531042086981) (lf 1153054011597390000) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 7674638256168252850312) (lf 16174948497) (lf 17249067201) (lf 7674638256168252850312)) (node (lf 11141415048) (lf 15101305045) (lf 1572928) (lf 11141415048)) (node (lf 4228177943) (lf 9076870067985174806694) (lf 4228177943) (lf 4228177943)) (node (lf 1468229558850871302) (lf 2023603) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 98966046916740) (lf 50583239688212) (lf 3227907) (lf 98966046916740)) (node (lf 1433647) (lf 15101321435) (lf 125357211287616) (lf 1433647)) (node (lf 12953559227) (lf 1957999) (lf 12953559227) (lf 12953559227)) (node (lf 118761216065672) (lf 16443547829) (lf 118761216065672) (lf 118761216065672)))) (node (node (node (lf 9798992004) (lf 1695823) (lf 2089211) (lf 9798992004)) (node (lf 6510092321) (lf 14564384981) (lf 3178821) (lf 6510092321)) (node (lf 11215908654132681342992) (lf 8302034753247350751392) (lf 139653412798566) (lf 11215908654132681342992)) (node (lf 35738289143856) (lf 1144046262788145326) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 13355901063) (lf 53331750395921) (lf 69827176546366) (lf 13355901063)) (node (lf 1368103) (lf 1810525) (lf 3309933) (lf 1368103)) (node (lf 12550840499) (lf 1099008066820014244) (lf 12550840499) (lf 12550840499)) (node (lf 14295867589) (lf 811091) (lf 14295867589) (lf 14295867589))) (node (node (lf 10134659219) (lf 6107619411) (lf 141304358772929) (lf 10134659219)) (node (lf 1433773) (lf 1826911) (lf 1867876) (lf 1433773)) (node (lf 4161060886) (lf 66528037642341) (lf 4161060886) (lf 4161060886)) (node (lf 14430036103) (lf 1859795) (lf 14430036103) (lf 14430036103))) (node (node (lf 1252047976952643590) (lf 9002984002601856041108) (lf 3326211) (lf 1252047976952643590)) (node (lf 4228243495) (lf 140202833862863) (lf 126458065109076) (lf 4228243495)) (node (lf 12685058221) (lf 69826572574767) (lf 12685058221) (lf 12685058221)) (node (lf 181425459019852) (lf 16712130775) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 4630814725) (lf 6375989319) (lf 17248788669) (lf 4630814725)) (node (lf 15101075617) (lf 15101272277) (lf 3293511) (lf 15101075617)) (node (lf 16174686383) (lf 1859683) (lf 16174686383) (lf 16174686383)) (node (lf 35738154827808) (lf 508967238281003056) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 1122439) (lf 16174948559) (lf 9445881521099734106302) (lf 1122439)) (node (lf 11745419399) (lf 53332555767885) (lf 3252619) (lf 11745419399)) (node (lf 32988906012692) (lf 495453140528414790) (lf 32988906012692) (lf 32988906012692)) (node (lf 15369543813) (lf 2023669) (lf 15369543813) (lf 15369543813))) (node (node (lf 5704425491) (lf 14295916691) (lf 17248952545) (lf 5704425491)) (node (lf 3288703013) (lf 69825498701911) (lf 2080894) (lf 3288703013)) (node (lf 12819341499) (lf 1639370194458083372) (lf 12819341499) (lf 12819341499)) (node (lf 1035945575865442438) (lf 2040053) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 14698111123) (lf 52232641372183) (lf 3244315) (lf 14698111123)) (node (lf 4058562945784431820814) (lf 14967070935) (lf 123159664394326) (lf 4058562945784431820814)) (node (lf 4362592303) (lf 140203907735783) (lf 4362592303) (lf 4362592303)) (node (lf 14631420108) (lf 2039929) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 13221601413) (lf 16040730831) (lf 1153058959936684220) (lf 13221601413)) (node (lf 55528894275589) (lf 1117015867454570708) (lf 3244363) (lf 55528894275589)) (node (lf 132504104607917) (lf 55531981545509) (lf 132504104607917) (lf 132504104607917)) (node (lf 9445602264933595480224) (lf 1153054011731837136) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 11745239183) (lf 16174948557) (lf 9408965512754617893054) (lf 11745239183)) (node (lf 126455515504774) (lf 123709890978005) (lf 1179664) (lf 126455515504774)) (node (lf 1098981675319574676) (lf 1108016365720846502) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1630279) (lf 2007219) (lf 1630279) (lf 1630279))) (node (node (lf 5704687637) (lf 51132995510293) (lf 141303956250817) (lf 5704687637)) (node (lf 11879686309) (lf 12913288357932669026382) (lf 131953475846196) (lf 11879686309)) (node (lf 4362575925) (lf 15906676941) (lf 4362575925) (lf 4362575925)) (node (lf 118761216065732) (lf 2007269) (lf 118761216065732) (lf 118761216065732))) (node (node (lf 6241394709) (lf 51682885550102) (lf 3227943) (lf 6241394709)) (node (lf 16040452263) (lf 17114587351) (lf 136353804124246) (lf 16040452263)) (node (lf 12953575611) (lf 140203907735727) (lf 12953575611) (lf 12953575611)) (node (lf 7315497029) (lf 136905708437720) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 1106053) (lf 15906480325) (lf 8523833403) (lf 1106053)) (node (lf 999903581619536014) (lf 9076798002144061472918) (lf 3309867) (lf 999903581619536014)) (node (lf 35737416605713) (lf 53332622835744) (lf 136354475212896) (lf 35737416605713)) (node (lf 17114325179) (lf 140203773255855) (lf 17114325179) (lf 17114325179))) (node (node (lf 4765048839) (lf 62128917192783) (lf 69827243532351) (lf 4765048839)) (node (lf 12148056197) (lf 8255135771) (lf 3244383) (lf 12148056197)) (node (lf 434227) (lf 1062975421309026468) (lf 434227) (lf 434227)) (node (lf 55531042021381) (lf 1007715) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 1204243) (lf 5839167571) (lf 141304358969569) (lf 1204243)) (node (lf 11812520072) (lf 15101305037) (lf 1736788) (lf 11812520072)) (node (lf 4161159206) (lf 62129454243941) (lf 4161159206) (lf 4161159206)) (node (lf 14430101703) (lf 2056419) (lf 14430101703) (lf 14430101703))) (node (node (lf 1237015) (lf 9003002018649834406084) (lf 3252619) (lf 1237015)) (node (lf 3288719399) (lf 123710025162959) (lf 131954281152576) (lf 3288719399)) (node (lf 12685107381) (lf 69826572574823) (lf 12685107381) (lf 12685107381)) (node (lf 118761216049288) (lf 16443416757) (lf 118761216049288) (lf 118761216049288)))) (node (node (node (lf 2483134469) (lf 5436465223) (lf 2056411) (lf 2483134469)) (node (lf 53330676293649) (lf 15101272279) (lf 3227973) (lf 53330676293649)) (node (lf 11216124826914795126800) (lf 9445746397716005191840) (lf 139654083887216) (lf 11216124826914795126800)) (node (lf 35738289143840) (lf 1974385) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 13356032135) (lf 62128917192721) (lf 69827176415294) (lf 13356032135)) (node (lf 6912598055) (lf 53332555817045) (lf 3342701) (lf 6912598055)) (node (lf 12148170899) (lf 1892455) (lf 12148170899) (lf 12148170899)) (node (lf 15369609413) (lf 811059) (lf 15369609413) (lf 15369609413))) (node (node (lf 10403094675) (lf 5839151123) (lf 17249018097) (lf 10403094675)) (node (lf 1532079) (lf 53332690034775) (lf 1884262) (lf 1532079)) (node (lf 4228358203) (lf 1941613) (lf 4228358203) (lf 4228358203)) (node (lf 15503777927) (lf 1859763) (lf 15503777927) (lf 15503777927))) (node (node (lf 14429642899) (lf 9003002017000365523092) (lf 3350935) (lf 14429642899)) (node (lf 3154436111) (lf 15101321423) (lf 131955623329876) (lf 3154436111)) (node (lf 864795044787683500) (lf 69826438291535) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1695949) (lf 17114783975) (lf 1695949) (lf 1695949)))) (node (node (node (lf 10000343173) (lf 7449731143) (lf 15906611389) (lf 10000343173)) (node (lf 1351717) (lf 136904298930389) (lf 3342663) (lf 1351717)) (node (lf 132504104607919) (lf 6913040483) (lf 132504104607919) (lf 132504104607919)) (node (lf 869299194305052832) (lf 508967238012370992) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 1122437) (lf 14027448465) (lf 9445881521099733975230) (lf 1122437)) (node (lf 15503581351) (lf 6510321749) (lf 3187075) (lf 15503581351)) (node (lf 29140413874196) (lf 495453140528414758) (lf 29140413874196) (lf 29140413874196)) (node (lf 125908377247941) (lf 2056437) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 46732801122323) (lf 14698602707) (lf 17248952513) (lf 46732801122323)) (node (lf 7315267629) (lf 69825498701903) (lf 116560312827956) (lf 7315267629)) (node (lf 1548349) (lf 16175177957) (lf 1548349) (lf 1548349)) (node (lf 14027382981) (lf 16712114405) (lf 14027382981) (lf 14027382981))) (node (node (lf 14698373275) (lf 51682885648454) (lf 3178789) (lf 14698373275)) (node (lf 11879702695) (lf 17114587355) (lf 125358687682646) (lf 11879702695)) (node (lf 8523358271) (lf 132507192058063) (lf 8523358271) (lf 8523358271)) (node (lf 5436448837) (lf 1153058410315284696) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 11074183301) (lf 16040714439) (lf 1153058959399813308) (lf 11074183301)) (node (lf 1315079681447600132) (lf 1794139) (lf 3293515) (lf 1315079681447600132)) (node (lf 12953460881) (lf 486445941139456068) (lf 12953460881) (lf 12953460881)) (node (lf 1153027620231053472) (lf 1153054011731837104) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 13892722831) (lf 14027432081) (lf 17249067257) (lf 13892722831)) (node (lf 96768164659336) (lf 15101305051) (lf 116557896908816) (lf 96768164659336)) (node (lf 1098977826827436180) (lf 1071983720075411622) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 56630687948871) (lf 2056439) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 46732801122309) (lf 50583239802948) (lf 3162371) (lf 46732801122309)) (node (lf 15906250925) (lf 12913288357382577635406) (lf 116561118134336) (lf 15906250925)) (node (lf 4362575917) (lf 15906676909) (lf 4362575917) (lf 4362575917)) (node (lf 972891882010476680) (lf 2007253) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 6241624085) (lf 9076798002144061571270) (lf 3309863) (lf 6241624085)) (node (lf 16040583343) (lf 17114587343) (lf 139652339056726) (lf 16040583343)) (node (lf 140200686117051) (lf 132507191861423) (lf 140200686117051) (lf 140200686117051)) (node (lf 3984911095072614285324) (lf 140754200477912) (lf 3984911095072614285324) (lf 3984911095072614285324))))) (node (node (node (node (lf 1204357) (lf 13758931085) (lf 8255135803) (lf 1204357)) (node (lf 1318945) (lf 9076798001593970114710) (lf 3326251) (lf 1318945)) (node (lf 62126769446957) (lf 53332488618016) (lf 139653010145376) (lf 62126769446957)) (node (lf 17114325167) (lf 1144046262788341966) (lf 17114325167) (lf 17114325167))) (node (node (lf 11208302727) (lf 53331750412305) (lf 69826438225983) (lf 11208302727)) (node (lf 15369412773) (lf 14967087323) (lf 3318163) (lf 15369412773)) (node (lf 483379) (lf 1099004218327990436) (lf 483379) (lf 483379)) (node (lf 1459212463857246212) (lf 1007699) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 1543675923) (lf 6107603027) (lf 141304358904033) (lf 1543675923)) (node (lf 11812503688) (lf 14832804045) (lf 1753174) (lf 11812503688)) (node (lf 4161159190) (lf 66527500755045) (lf 4161159190) (lf 4161159190)) (node (lf 15503843527) (lf 2056403) (lf 15503843527) (lf 15503843527))) (node (node (lf 5838659603) (lf 8117540287063797563540) (lf 3260675) (lf 5838659603)) (node (lf 4228259887) (lf 140202833862871) (lf 139650862661696) (lf 4228259887)) (node (lf 12953559221) (lf 62129856897071) (lf 12953559221) (lf 12953559221)) (node (lf 647245) (lf 17114800375) (lf 647245) (lf 647245)))) (node (node (node (lf 2483200005) (lf 6376005711) (lf 2056379) (lf 2483200005)) (node (lf 12953329809) (lf 136904298930391) (lf 3211591) (lf 12953329809)) (node (lf 12953460911) (lf 9445746397715736690848) (lf 12953460911) (lf 12953460911)) (node (lf 292768064666468384) (lf 62129856716849) (lf 292768064666468384) (lf 292768064666468384))) (node (node (lf 7305658333200028598407) (lf 12396716465226540220432) (lf 69826371108926) (lf 7305658333200028598407)) (node (lf 6912532487) (lf 6510321755) (lf 3244399) (lf 6912532487)) (node (lf 1482805) (lf 56631493189671) (lf 1482805) (lf 1482805)) (node (lf 15369674949) (lf 679987) (lf 15369674949) (lf 15369674949))) (node (node (lf 1220629) (lf 14430150867) (lf 17249018081) (lf 1220629)) (node (lf 12483674284) (lf 69825498701915) (lf 1966192) (lf 12483674284)) (node (lf 8254890043) (lf 62129722662989) (lf 8254890043) (lf 8254890043)) (node (lf 127007486173319) (lf 1728691) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 14429642887) (lf 9003002018649834291348) (lf 3211543) (lf 14429642887)) (node (lf 7449468967) (lf 17114603743) (lf 136353669906516) (lf 7449468967)) (node (lf 1564735) (lf 69826438291503) (lf 1564735) (lf 1564735)) (node (lf 1794253) (lf 17114783959) (lf 1794253) (lf 1794253)))) (node (node (node (lf 11074084997) (lf 7449862223) (lf 1153058959936815324) (lf 11074084997)) (node (lf 29140078338053) (lf 16711885013) (lf 3162443) (lf 29140078338053)) (node (lf 12953460909) (lf 15504023779) (lf 12953460909) (lf 12953460909)) (node (lf 1153027620231151792) (lf 508966138500743216) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 1187977) (lf 132506252353743) (lf 9445881521099197104318) (lf 1187977)) (node (lf 15503515783) (lf 6510321741) (lf 3219847) (lf 15503515783)) (node (lf 846776247694688404) (lf 468430992672604198) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 125908377182341) (lf 2007267) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 3556941829) (lf 14430134419) (lf 17248821441) (lf 3556941829)) (node (lf 4094009381) (lf 69825364451415) (lf 117659824472116) (lf 4094009381)) (node (lf 4362575931) (lf 16175177933) (lf 4362575931) (lf 4362575931)) (node (lf 14027382921) (lf 16712114389) (lf 14027382921) (lf 14027382921))) (node (node (lf 6241624091) (lf 51682885648406) (lf 3227941) (lf 6241624091)) (node (lf 12819243183) (lf 140202699579599) (lf 126458199326806) (lf 12819243183)) (node (lf 8523341883) (lf 132507192058031) (lf 8523341883) (lf 8523341883)) (node (lf 6241787981) (lf 140754200477940) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 13221666949) (lf 16040845519) (lf 1126034063100707004) (lf 13221666949)) (node (lf 1315106069726666756) (lf 6376104027) (lf 3342667) (lf 1315106069726666756)) (node (lf 16174817457) (lf 486445941139456036) (lf 16174817457) (lf 16174817457)) (node (lf 1153027620096835744) (lf 9445818464107209818288) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 11745222791) (lf 132506252353741) (lf 17249067249) (lf 11745222791)) (node (lf 11812520100) (lf 14832853205) (lf 117657408552976) (lf 11812520100)) (node (lf 9002857884217955877012) (lf 1108012517094375590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 56630687883271) (lf 2023651) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 117110136283283) (lf 50583239802900) (lf 3187075) (lf 117110136283283)) (node (lf 15906218149) (lf 123710025195735) (lf 117660629778496) (lf 15906218149)) (node (lf 4094074925) (lf 15906480301) (lf 4094074925) (lf 4094074925)) (node (lf 114362498449544) (lf 2007221) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 414364153214615564) (lf 8191327264458147414166) (lf 3162411) (lf 414364153214615564)) (node (lf 16040452239) (lf 1843297) (lf 125359358771296) (lf 16040452239)) (node (lf 12953575599) (lf 140203773452495) (lf 12953575599) (lf 12953575599)) (node (lf 14832771277) (lf 140754200461528) (lf 14832771277) (lf 14832771277))))))
set_option maxRecDepth 65536 in
private def p2712893 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f60de82d104e9 0x4de09b83bb0281 0x33a0a0c24504ed 0x10b20bec17d0302) (w 0xed420e4181874e 0xbdc13e43b58842 0xedc19543bb87de 0x11d404f4325864a)) (q (w 0x10761b2842a8657 0x10861e083c70861 0x9da287c3a9028d 0xee41334511875e) (w 0x4940a3426784de 0xf74205841684df 0x1456122825e8a27 0x9fe13f83c10509))) (q (q (w 0x9aa142c2e5038a 0x144a28bc0610362 0x134c26284c30886 0x114422784e08a33) (w 0x5ec0bf80ce8a37 0x147618a833282f7 0x147e26882970989 0x148626882990991)) (q (w 0x148e20584430835 0xff61ff83b307f9 0x106a1ffc4b70931 0xf7c29145258816) (w 0x91413a452782ce 0x14ae1e983f48a53 0x106a296c43d07f9 0x14be220840b02d6)))) (q (q (q (w 0x1c2298c1c9067d 0xa0a038c2a502a2 0xe9c21441518392 0x14ce0d58264854b) (w 0x106229ac24504c1 0x72c13f45378816 0x14ee22085248a73 0x33a29ec34709fd)) (q (w 0x49409a453f822e 0x3c407681448a83 0x3c608f819e81db 0x13f22a1c16f0321) (w 0x13ba2a2c3e707d6 0x13522a3c3d307ba 0x127226ac3df07ba 0x3240f58485094e))) (q (q (w 0x17c096813a8a93 0x153608f81968a97 0x153e1ef81670835 0x121e064846d090d) (w 0x10ba2a8c40f019d 0x72c141455386ca 0x15561a584ca8507 0x10f41fb4557899e)) (q (w 0x100c216455987ce 0x157620682a88ab7 0x3222afc2c50611 0xf9c1fc4485890a) (w 0x158e05b80c48ac3 0x15961ac81190745 0x3122b3c18104ed 0x6bc1934569823e))))) (q (q (q (q (w 0x15b614b83fa8ad7 0xebc099456f87ae 0xf5c1f4856c8ae3 0x15b6205843087af) (w 0x15ce0b2816b019d 0x126a2bac1250261 0xb4c13a45778966 0x15ee1ad83208af3)) (q (w 0x5121d6c3ad0289 0x11b4235457d824a 0xf4620683d088d7 0xad4236c05b04bd) (w 0x16061ec83f68aff 0x33a2c1c3d307ed 0x8b418244118822 0x161e11183068b0b))) (q (q (w 0x118e23284630005 0x119609a83af04bd 0x32205ac0b5019d 0x126c0f544838906) (w 0x162615a82628937 0x10b22c5c35d0645 0x1174001458d8752 0xad412f445d88be)) (q (w 0x163e15a830288bf 0x52a2c8c40b0865 0xfa41fd459382de 0x6dc193459587a6) (w 0x16c15a85148b2f 0x7ac1ff84a28b33 0x4240c742dd85ba 0xffe0848192831f)))) (q (q (q (w 0x10641e480db0271 0xec02140db81ba 0x16761b284288b37 0x167e12a82df04f9) (w 0xcda2d0c3150669 0xe9419945a38756 0xb1411c83108b4b 0x168e2d182788623)) (q (w 0x5e00a8017026d 0xcfa2d3c3550831 0xf3409c45a98052 0xf3409e45ab876e) (w 0x9041d043cd876e 0x11ae23580028b5b 0x78a2d7c2410745 0xd941c945b1839a))) (q (q (w 0x16d618a83368b67 0x6722dbc24103c5 0x9a22dcc09302f6 0x58c06745bb8586) (w 0xa641fe45bd82d2 0x16de0e685b68b7f 0x6a40f585770919 0x33c0c28434891b)) (q (w 0xef421c44118822 0xa341424437886e 0x10e622c85be850b 0x158a22cc3df0a5d) (w 0xf842b5452f8066 0x15ae1ed858a8ac7 0x36a2bbc3e10b2d 0x11a400140db82d6)))))) (q (q (q (q (q (w 0x1186230800288d3 0x322001c4670005 0x1204064446788fe 0x11fe24b81ea8193) (w 0x7aa240c49903d5 0x127c0f54497893a 0x102625c840883d7 0x11fa233c4b508cd)) (q (w 0x12dc230447f896a 0x32625b80c888c3 0x11da240c4b70901 0x12cc23d44778966) (w 0x1246259849088f7 0x124a001c4b10005 0x129c2344493894e 0x125e253849688d3))) (q (q (w 0x2a06dc3df01b5 0x9a413382530362 0x64a24cc3dd0586 0xbac0f9449d82b6) (w 0x38420d42e185c2 0x4ca24fc36105d7 0x4240c844a7824a 0x127e24f84168963)) (q (w 0x127a259c2370611 0x144c2058265040a 0xd82102c2c307ba 0x4e410480df81be) (w 0xef41e184190836 0x106c06e8550896b 0x102c21a44b7876a 0x1546167855a8973)))) (q (q (q (w 0x156e112822903d5 0x12ae24b84ab06a5 0x9722c5c129028d 0xb3c18142ad855a) (w 0x165e1f784b8859f 0x165a2e0c40f0835 0x170e22182fb0306 0xe2167c2af059d)) (q (w 0xa2c1344039840e 0x171615f81f2840f 0x7ca299c2c70a65 0x172617c85c785e6) (w 0xc542e5c3650665 0x173e1d481448b9b 0xc1a2e8c34d0721 0xd941c845d38452))) (q (q (w 0x14e603785388bab 0x10ea037c06f0505 0xf9428b428387de 0x39c074842a8877) (w 0x175e22185368a2f 0x39c07285cf0a2d 0x8bc23f84a081cb 0xfc40e4827c845f)) (q (w 0x128621f856c88ff 0xc7a19bc023066d 0x85c1994517862a 0x8419b45cf8426) (w 0x176618a831c866f 0x5ea103c24f040d 0x110c27245db86b2 0x115428644e5887e))))) (q (q (q (q (w 0xce2272c4e509ce 0xc5419b44e78392 0xc1410884288a1b 0xa2c0a845dd85aa) (w 0xb2c13f4151849e 0x101421545df8376 0x5ac1ac85368bc3 0x10fc29245e387be)) (q (w 0x176c1d1452587be 0x10fc2f145e58336 0x17a60c184368bcf 0x484121808f0bc9) (w 0x93c23f412188aa 0x103c20c447f8516 0x15b407e84108bcb 0x10622f5c5e30b2e))) (q (q (w 0x17b6067857306b2 0x33a156c2470559 0x5f208ac11b022a 0x7140f9411b8bc6) (w 0x17be0fa831c8bc7 0x76a2f8c24f0875 0x76a00cc1e30032 0x17c13541b98372)) (q (w 0x17d607e83888be7 0x2a2cbc5970ada 0xb1c28945f784ae 0x61c21945f986ae) (w 0x173c18245fb86f6 0x17f601281c08b9f 0x17fe0b980ad0289 0xcca300c0af0291)))) (q (q (q (w 0x173c301c211041a 0x181614b83fc8b9f 0xc3a2c7c08b0b1d 0x14aa303c2ed0462) (w 0x11142b0452b889e 0x15862298416888b 0x105a304c2c304cd 0x9c2d4460b86aa)) (q (w 0xc761a6831c8b53 0xfe2306c4430b21 0xfe2307c3d308a2 0xc9a308c3d3089a) (w 0x122c0d44613879a 0x10142a441a988ba 0x10bc216821506d6 0x944136461584ea))) (q (q (w 0xfde22683f684db 0xfea2c1c4510b05 0x161c0ef43fb8522 0xa4c0d7826483bf) (w 0xc541a2831e8c2f 0x99400f82688c33 0x12c60ba84b08c37 0x10da30ec2d30b1d)) (q (w 0x3fc042461f86f6 0xa341844621886e 0x71c19c46238482 0x10c2312c3ed06fe) (w 0x4ca313c3ed06e6 0x49402d862982b6 0x18b60d7826a8c57 0x18be1bc82fd086d))))))) (q (q (q (q (q (q (w 0x27a0dcc0190371 0xc5c2b1447788ee 0x18ce0d783248c63 0x17ea2ddc3dd0b75) (w 0xfa41fa46358816 0x18de0ba818c87eb 0xa02086c4890219 0xfea015c27d0056)) (q (w 0xd54191463987d6 0x18ee17683088647 0xf9c21885f50869 0x17d61f0862c8863) (w 0xa2c299c3dd0a65 0xbe429c462d849e 0x182e1ed860a8c7b 0x14e231fc15b094d))) (q (q (w 0xe8a320c2e9051a 0x6bc1334643823e 0x191e17383088c8b 0xc9a2f2c3550bc9) (w 0xbb41854649862e 0xc2e16f855c85db 0x51a2aec3db0b4d 0xff22d3c12502ea)) (q (w 0x86c1ce464b889a 0x10fc31a464d8746 0x17ae21f85ea8c6b 0x71411981af03b5) (w 0x19461be839c8c9f 0xa02329c08b0319 0xf2c190465584aa 0xd5421f84168caf)))) (q (q (q (w 0xfda32cc3db0816 0x110428943f787a6 0x7442fb465b8586 0x7461f8827f0502) (w 0x4e22fbc0f90715 0x14fa32ec0a70256 0x91413c453f821e 0x5461f881508cbf)) (q (w 0x19860bb81790a91 0xc2e15e82550615 0x198e118823903e5 0x105c0708153019d) (w 0x96c25346658836 0x11de23b84828ccf 0x3fe07f82210711 0x1a40a4802504f1))) (q (q (w 0x19a610681c28443 0x159e0ba82d30acd 0xfe2222c2990889 0x5bc0c643f98532) (w 0x17c614585f08cd7 0x9da257c491095d 0xd8420c42a5854a 0xa2c2fa466d858a)) (q (w 0xf2c2b1466f849e 0xdcc1f685908ac7 0xd340aa841e8ce3 0xc1c1cb81930556) (w 0x236084822d011a 0xff21cbc31709cd 0x58432e4295852a 0x73419f44e787c6))))) (q (q (q (q (w 0xacc2e94673816e 0x174e11181da8567 0xc0a088c1110b35 0xe9c2bc459b85a6) (w 0xff2106c5dd041a 0xf541fd45dd8522 0xd5c11f83a287f7 0x19c621f86708ceb)) (q (w 0x16822dac3470b69 0xd1c28645a1868e 0x185e1f086168a1b 0x193a2f2c3db0bc9) (w 0xf8c32e464f8516 0x126614984988cbb 0x145a2e6c3450b99 0x11041024517868e))) (q (q (w 0x12d61d984b4840b 0x46a2cbc3ef0b2d 0xf7c2f6411b8892 0xcf41df83408893) (w 0xd061f785ea867b 0x4d22f5c0330015 0x11042b6409b8136 0x19de22686048bdb)) (q (w 0x3a407383ad0669 0xd640b583b481cf 0x120425182da81d3 0xfbc12a828682d7) (w 0x19c0948148850f 0x514010806a8253 0x1b40e8406b828e 0x167a003c00705d2)))) (q (q (q (w 0x10aa0e8c3f10392 0x12540e143598a1e 0x127c1ae8416875b 0xc140fb8302892b) (w 0x143e1f5861083ef 0x15222cfc4690909 0x12ea082c22f020a 0x11a423c422f806e)) (q (w 0xa3e147852a88f3 0xe6a2a4c2d3085d 0x7aa308c3570476 0x4b4005467988d6) (w 0x7ca00bc139002e 0x153233dc2a7043e 0x46e0b384430236 0x12e41bf82a703e5))) (q (q (w 0x82422183ed0c1a 0x59c1ef85d70a4e 0x183433d84b88cfb 0x175c29382090886) (w 0x123233dc16707be 0xc1c12e81bd0452 0x66c02c8319010e 0x32c07c851506c2)) (q (w 0xa7426684cf0712 0x1324262824503e6 0x59c0f982bd057e 0x33a0dec2090556) (w 0x65c06e836109ce 0x82422181bd070a 0x131c0b383df0bae 0x19ec08d852707de)))))) (q (q (q (q (q (w 0xbf40f940dd8cfa 0x37421b82a70237 0x175c29382090886 0x3760c1816707be) (w 0x32e06580cd02d9 0x6c4133801503b9 0x3361f583fa802b 0x9da0dec46b0759)) (q (w 0xfb430641dd80ce 0x9de15583068413 0x7e00f804d0015 0x186a026c58d0289) (w 0xc6616183dd049e 0x15221b0c2ab04b9 0x1a42d143ad86ca 0x5540c943fb837e))) (q (q (w 0xb541b684288a4f 0x175e28684688b47 0x14d2103c3dd040d 0x169420e45358342) (w 0x1436286865e883b 0x16742d2c3a50669 0x2bc1fd459d86ca 0x1ac001847087f7)) (q (w 0x85c10783948007 0x64403c818a88e3 0x1836034846a80f3 0x143230dc4410971) (w 0x19a413a450d837e 0x19a60fc81a88cbf 0x5d41ac83310295 0x11840de84a305b6)))) (q (q (q (w 0x7d418344a38426 0x59c22b819e8cf7 0x130406e84d28cfb 0xac415c867881bb) (w 0x100c0f542b180b2 0x100e217842d042a 0x536202814d0859 0x982202c3550649)) (q (w 0x1022216c25f0cd2 0x12a20a7c2a1029e 0x19c02442a188c6 0x12a61e283208093) (w 0x17b2158c0530561 0x162a334c3ed0702 0x1ec0c6458b80ce 0x19ec0f5407d80fa))) (q (q (w 0x19ee008846b0116 0x121233fc0930991 0x58429f468182e6 0x60c225819d0332) (w 0x130c26984c90cfe 0x886092822082c3 0x1302225c2b30919 0x16c06e448d80b6)) (q (w 0x103c33646838a2a 0x36c29f84b709ce 0x59c33e80f1021e 0x1a0c26140db87be) (w 0x17ee2fd8410821f 0x15cc30fc1870c3d 0x17ec1e1813b0cdb 0x179e1ef840b0bce))))) (q (q (q (q (w 0x9e402380690cf5 0x128e0df84a2808f 0xc1a2fdc32f0161 0x6840dd808b0ba6) (w 0xb44166829b008e 0x11e1f9827105fe 0xe041a685730a6d 0xfb426785ed0722)) (q (w 0x85c28e84cd0bce 0xf7c1658213041e 0xd44241429b8882 0x15cc04a80e3063e) (w 0x48c093813b027a 0xc5428683b108c6 0x7ca093c3df048a 0xdfc332813d858a))) (q (q (w 0xfb42f684b90702 0x133c09384cd063f 0x5ac14e82a30bce 0x102c1ef82cb0536) (w 0x13242208011009e 0x68c023805309a6 0x43c12f825904ba 0x38c2b94047848a)) (q (w 0xd341a88537090a 0x164c25c40e387be 0x13340de83ed004a 0x1104205831e8537) (w 0x11c045844a8547 0x91412e825f0022 0xc7e08782cd05a2 0x4416584a30535)))) (q (q (q (w 0x43c122825d04be 0x9cc26984c90882 0x13340df81a88537 0xa6c0f4829d0546) (w 0x97c00884d30596 0x6a6264824504ba 0x7cc2f683850821 0x106416283c306ba)) (q (w 0x102c1ef853b027e 0xd6c0f941bf8882 0x10dc1df83850652 0x6fc2b981870972) (w 0x118c25282db053a 0xb2c0d4827900d2 0x1104008804f07be 0xc7c02984d30992))) (q (q (w 0x9740d08405099e 0x97c02384cb014e 0xa841a941a9848a 0x9e41c8810700d2) (w 0x84c107821708e2 0x133c02981a903ce 0x97400881a1080a 0x91426580a704be)) (q (w 0x30a023c047021e 0x3fc04240538166 0x33c1f68185086e 0x61c31040858822) (w 0x6a60538612821f 0x914023848d04bd 0x2160878084808f 0x43e183822d0975)))))))) (q (q (q (q (q (q (q (w 0x14920dfc2b5008d 0x105a0f3c43f0cda 0x79c22084cf0ba2 0x5ac10782170992) (w 0xa7c15582cb0572 0x6fc1ef840b008e 0xf8c053864882d7 0x5ae0b584c0837f)) (q (w 0x7a60898119019d 0x17ec1d840c18182 0xec418d809e8427 0x11ac22e840908ea) (w 0x56403b815f0092 0x150409982610026 0x5ac110812500b6 0x134c023829f048a))) (q (q (w 0x12606e84c2808f 0x11c2c782450afe 0xc6c0a783b080ef 0x3e42b940dd88d6) (w 0x8ec30884190746 0x46a07cc3df06ae 0xdec1cf411b85ea 0x53e0b2857303d2)) (q (w 0xd5c20b841903fe 0x3720b2c3df0816 0x98409a81330136 0x1dc0b084c081bb) (w 0x64c08484ba8267 0x2140aa80870122 0xf7c17784590a76 0x1fa0b0c4cf0882)))) (q (q (q (w 0x57406c8085010e 0x38c241851701a2 0xea420380710bfe 0x9740d181270936) (w 0x97c02785e700b2 0x132a038c473048a 0x133410580710352 0xaf416282a303e6)) (q (w 0x118c23484cf02c2 0x13c02c81a10bce 0xbbc122825f04ba 0x58202cc44107be) (w 0x130402c82ab03ce 0xbbc034806700ca 0x11c26481330282 0x4c216405980ee))) (q (q (w 0x98412f813501ba 0x8840a08067091a 0x4bc0238245024a 0x642023c4d300b2) (w 0x127202cc1730206 0x3ac05840718212 0x133a03bc1290b16 0x115425d80870b0a)) (q (w 0x2cc0178031032a 0x2c0bd8197007e 0x284052853f019e 0x4ec09b812b025a) (w 0x130426183df02ce 0xb4c0a08065009e 0x91402385790376 0x36a017c24508be))))) (q (q (q (q (w 0xbc33f84c908ae 0x84a017c4c10986 0x51c0a4842502f2 0xfe08b817a8063) (w 0x5a40b1853f0b71 0x11f424981c280ff 0x3bc01280858162 0x9e41ac814b0662)) (q (w 0x11c0ba82d9048a 0xcc40778084814b 0x5d4217804d042a 0x50412282750046) (w 0x17542664023808e 0xc9c2028317099e 0x7d40fd84cb014e 0x4423581eb0346))) (q (q (w 0x972042c3df0342 0xb5c12280850562 0x1a40ba858b05b2 0x21601780a5008e) (w 0xc5c26785cb0999 0x29c19384050626 0x7ac23581a50996 0x145413081a103f2)) (q (w 0x9cc03483df010a 0x9140ba858b014a 0x11c16c82d7005e 0x8e260802f0046) (w 0x4bc122848d04c1 0x2161b58392805f 0x182c1aa83db0951 0x2c626784cb014b)))) (q (q (q (w 0x70a059c455032d 0x109424983b1065e 0xc40a4814708fa 0x19e2018c2d904e6) (w 0x98409a81f90026 0x120c0bc840281b3 0x4c06b846b08c6 0x7e43338135029a)) (q (w 0x123406c40db84b6 0xb64018827900ce 0x494097804705ae 0xc601182450442) (w 0x50403380db005d 0x88409280310a52 0x11b40118047048a 0x120a011c023048a))) (q (q (w 0x28c2b5402f82ee 0x11e01184d08063 0x19e089837d073d 0x182a051c573082a) (w 0x15ac06740d988a6 0x3d42b9865d0b56 0xc0a061c0c3018e 0x17ac02940db810e)) (q (w 0x30a029c00b019e 0x113c2df40c3814e 0x36a071c04701bb 0x12d420d80f10556) (w 0x59c2288581077a 0xf64169861d0986 0xf9c21e858081b7 0x132406d84d301eb)))))) (q (q (q (q (q (w 0xcd206dc0e3008e 0x1322071c367015a 0x59c26181038c3a 0x37405384d3002e) (w 0x36c06180f50066 0x1562061c04707b2 0x30c26040db87a6 0x45e077842a8187)) (q (w 0x1062051c2370145 0x59c093c1970bb6 0xfdc261811f077a 0xaf409e412987b2) (w 0x79410c81d28267 0xd8c19e413783c2 0xecc1df83268277 0x50632f8300827b))) (q (q (w 0x167a0a5c52107f9 0x6ec09d40af815e 0xf601e80428277 0x16420b0c1710d01) (w 0x5ae1f68381030e 0xf6c06c83c50645 0x65e1ae853681b3 0x494314805b0185)) (q (w 0x15fc023851b0186 0xfd20d1c2450186 0x166406141a58532 0x30c1f9814a8187) (w 0xfc0cc40c38346 0x12da01fc093033e 0x87c25c41a381ee 0x10420d4c40b0866)))) (q (q (q (w 0x12e40c38573032e 0x6ee2c184c2832f 0x13320f4c0370221 0x4a426041f987d2) (w 0x7e41a28599099e 0x52c22881bb0186 0x12ea061c45107e6 0x21c044819d023a)) (q (w 0xc415a817b0606 0xefc26984cb05a6 0x30c0dd845107ce 0x130c22883f30296) (w 0x4a61ba83a08187 0xc9a023c0c3008d 0x13420a5c1b30152 0x1fc01f40c38186))) (q (q (w 0x1fe2cc84c9007f 0x4540d6864d03e5 0xc8a08ac321081a 0xf1408a419d87b6) (w 0xd541ed855d0bca 0x6ce1c08208822b 0x153a0ddc2b50b35 0x33c0f9840f057a)) (q (w 0x16b42b2837506ee 0x6ec26482410cea 0x130408f80f1010e 0x2d405f40f180fe) (w 0x139c05380310a7e 0x13042ab81bb862e 0x11c03f80c301e2 0x7e60b384c081e3))))) (q (q (q (q (w 0x124266807f01e2 0x1664260407f80fe 0x6ec03f84570992 0x1fc22a80c30aae) (w 0x132a023c4cd008e 0x133a03fc4cf022a 0xd241a3807f08aa 0x3c602380c30046)) (q (w 0xd542d785990991 0x58c26784cb0a7e 0x8c1a3834901e2 0x59c26080470186) (w 0x15fc28141bb81e2 0x6ec22a845709b6 0x59c06180230692 0x11e023824501e2))) (q (q (w 0x16f40b4817d0365 0x3c61bb85ac8187 0x15ea023c0470985 0x8cc094417d835a) (w 0x4ee055813a8253 0x18ea0d6c0870cd5 0xbd40f941b38462 0x7ee100849e8377)) (q (w 0x105a0a9c15302d9 0x6c01c41fb83f6 0xe614681d08037 0xa3a0e8c2f1050d) (w 0xfc41cb420187d6 0x84e14483188413 0x52a10bc3d507f1 0xbec1a0414b87c6)))) (q (q (q (w 0x96e1a485b28443 0x39a0b2c43f02c9 0x403b40e7815a 0x1de0bb85e08003) (w 0xa52051c4530145 0x19a43324177889e 0x61422442618972 0x61e205818704f3)) (q (w 0x65e26482ef032d 0xa1e17182bd0611 0x132204ec4790139 0xa3e29083fd089e) (w 0x141a14ac4c10b32 0x91407a80dd08be 0x18740234295852a 0x134414a828f0537))) (q (q (w 0xa562578370851f 0x102c0b582790ce1 0xa9c21b416b887e 0x3e41ce82c901ee) (w 0x15cc1bd860b06aa 0x3de21f840b0aba 0x7a207cc48d051d 0x187426941e98486)) (q (w 0x3e402380f50992 0x10ba07ac4d101ba 0xb4c2bc804d0276 0xf6c1b0841e81f3) (w 0x9040a7413b86aa 0x102c21f80f70aba 0xb8c18640f786aa 0x8c4176414f857a))))))) (q (q (q (q (q (q (w 0xa3e0ba80f88487 0xd1c285429d848a 0x14f4280429f8a12 0xa8e31580468543) (w 0x64c08085870745 0xa8e15184c0854f 0x1332158c4d302d6 0xac415cc4cb068e)) (q (w 0x1322158c0f50046 0xa7602382b1053a 0x3d4011829b0541 0x134a14dc29d0562) (w 0xefc09d85730c6a 0x6741e284050342 0xa6c1518245014e 0x33a081c0470206))) (q (q (w 0x33e1ef85730b82 0x33e067811301e1 0x97c15580e981d2 0x40c22982a3048a) (w 0x189c0b282e081e3 0x44e22984d30816 0x7cc094810100f1 0x33c22982bd058a)) (q (w 0x44c0ba82410aca 0x40c22982a301e2 0x3d401182b9008e 0x157405181f280f3) (w 0x67415e82c5078a 0x114c03c80a701b2 0x106a03cc2a30206 0x155a051c3c5076e)))) (q (q (q (w 0x33e07a802300f2 0x33c1518535037d 0x40e03c84ce81e3 0x40c089c3490999) (w 0x97415a84c88207 0x33c0df81a1048a 0x44c26741298546 0x3d409480230227)) (q (w 0x5d403e407980f2 0x684122804704ba 0x33c15180f1037e 0x11041f68196808f) (w 0x11c17f83db09a6 0x40c06782a300f2 0x12ea023c0f50046 0x30c29140798112))) (q (q (w 0x15dc00e826680fb 0xbac289401d836e 0x156a061c3dd0816 0x6f42bc824b08d6) (w 0x33e1698305044a 0x156a078c20d0609 0x40e18081410496 0x4a615f82c703e5)) (q (w 0x4ee0cc81a3033d 0x5060ab815d0909 0x5960ac815f0909 0xd5c29983c70ac1) (w 0x11041778260832f 0x130a0ccc40b07da 0x67e26084a702b6 0x129c33f81550275))))) (q (q (q (q (w 0x130402384c507ba 0x53c18881f28277 0x115c17f867f0c0e 0x115c161813a829f) (w 0x67c02384c505fe 0x2d41af81f28277 0xd8c19c833b038e 0x1004207840d0852)) (q (w 0x106c1da80a3077a 0x47401b803c8147 0x21c04482230976 0xb1c181830103e6) (w 0xf7405182ab057e 0x13241698047098a 0x129c0aa819f007b 0x4a2051c4c10276))) (q (q (w 0x1f60c1807d0352 0xf7405184d307da 0x28e0cf8047098a 0x3e6169818101f1) (w 0x1a40a4802504f5 0x11a423d8000804b 0x3e40bc84850906 0x18c4265809b004a)) (q (w 0x110c26982d3029a 0x25425380d70146 0x67c09d84c90a82 0x49402384c5065a) (w 0xa4c32240018982 0x35e0da81f28147 0x12ea09dc2c30331 0x90c043809100e2)))) (q (q (q (w 0x130c12881ab03e6 0xa4c0a782690c12 0x1304000804f099e 0x131426482c307ba) (w 0xf2c2d44071808e 0x126413485b70782 0x402780710526 0x131426482c307ba)) (q (w 0x9340ee4071808e 0x123c03d8102829b 0x15c230846b019e 0xcb40928025029a) (w 0x134c03884cf05a6 0x302000c0010982 0x2541d0833d03ae 0x16f409880b506ee))) (q (q (w 0xf40aa816902c6 0x5d42618455023e 0xbfc000812501f2 0x626084d300e2) (w 0x11c26283dd0275 0x8bc063403d8002 0x64c04a81010212 0x13040ad808b0262)) (q (w 0x49401e84c9099e 0x110c03e40718982 0xfb402384c507ba 0x56c0b7865280f7) (w 0x1ec26180710ce2 0x4260803d0992 0x14402b8468807b 0x195c2fa407182ca)))))) (q (q (q (q (q (w 0x1ee1ee8355035e 0x99203ec0570135 0x26e1ee82bf04a2 0x129a006c00d013d) (w 0x6ec30f40b5809e 0x3060c1862f0b7a 0xf7406085c50a45 0x3060c1862f0bf2)) (q (w 0x5ec1e480a10271 0x59c08f854d024e 0x7cc0c2862e819f 0xf142ae41038892) (w 0x29420680d6824f 0xbf430f40a58c16 0x47c32885bc81af 0x2e40e783428277))) (q (q (w 0xe2421b40b98706 0x18a065c0cb02a6 0x8e418441538096 0xafc08141638526) (w 0x136408d81e70c3e 0x79a081c5f90816 0x18bc0f982bf05ea 0xadc1834185830e)) (q (w 0x17e408d81e6830f 0x6162fc81848237 0x102c31780d704f1 0x85414a81c281af) (w 0x5142bc833101de 0x1a40c0842f0b1a 0x1a6169856702ea 0x3be26785850975)))) (q (q (q (w 0x58205cc0b903e5 0x41e0c9818d020e 0x18320c3c229030d 0x14440124193829a) (w 0x960a6846b0326 0x53611482b70601 0xc0a0a1c1430549 0x41a0c9c2cd055e)) (q (w 0x60430a41998282 0xabc2ad419f8aa2 0x2120d1c3050606 0x25c0b284ab01ca) (w 0x15c03e8541094e 0xb3c0d18497004a 0x2160fb80f1024a 0x125c08380590281))) (q (q (w 0x41e22a8642812f 0x5060ad8057094d 0x18520b2c0d1033d 0x5bc0bd818101a2) (w 0x86c13b80a481a3 0x47c083839d0446 0xa9a052c35508aa 0x10fc2ae82ab02aa)) (q (w 0x67e1aa840b0cb2 0x4320d1c4430bd1 0x41608280c90456 0x130a086c187012d) (w 0x108c27284cf0182 0xdc08885bc8183 0x130c25d8523011e 0xc0c111822d0556))))) (q (q (q (q (w 0xd3428c4187860a 0x6a618383910556 0x23c08e80370085 0x6a4111822d0976) (w 0xb2c0d1836301fe 0xf7402384c3030e 0xe34097803d0846 0xafc13640438182)) (q (w 0x8d402081f30036 0x44401d804f047a 0x5540b485bd094e 0x60c08e80370336) (w 0xf7426180790886 0x108c0248043010e 0x34c1fd859e8037 0x1334028817302e2))) (q (q (w 0x56c253818d0262 0x494045849d0282 0xee00d812f007a 0x432020c43f0235) (w 0x133c11280438326 0xc1418182ab0082 0x10601d84c10036 0x17e40f380d70b89)) (q (w 0x10c26740c1887e 0x10416582d10182 0x22c01d801b0982 0x1f4265401b8036) (w 0x7ac2678025014a 0x7dc07882cf010a 0x49400d84d305a6 0xee22a80ce804b)))) (q (q (q (w 0x23c08e80d10329 0xb3c01d84cf01de 0x7dc01284c102ce 0x134c16984c307ba) (w 0x16f409040258036 0x106043807903d2 0x16741b281430aa5 0x42668041099e)) (q (w 0x6c26982d3025e 0x5bc0b2817a8003 0x1e40a6811d032a 0x13040b3803b099e) (w 0x9404383dd0002 0x6c26982d30986 0xcc414784cc8003 0x1340c0842f04ea))) (q (q (w 0x6c26982d302ea 0x29c31840018002 0x2c411d85c48037 0xd540d781070276) (w 0xcb422a82b900fe 0x9600083470692 0x130a021c349099d 0x960008043004a)) (q (w 0x94021c03d0999 0x40cf82b8804b 0xd24267832d004a 0xa7a03fc0430002) (w 0x2161a4832d00d2 0x41a4806909a5 0x142a012c07f004a 0x5d407c406980d2))))))))) (q (q (q (q (q (q (q (q (w 0x96012804280ff 0x1012021c43f0309 0x138a052c0a7035e 0xd1c1ee80a50076) (w 0x29404240b18002 0x9402180b10002 0xf7401d84c28087 0x10fc081403b804a)) (q (w 0x1a2042c12f02d6 0x1fc2694069871a 0x10c012808500d2 0x155c000403b8076) (w 0x18c408980008087 0x9401d8043014e 0x9402084c2804b 0xec04580248077))) (q (q (w 0xf400d8556804b 0x600080250226 0x6e31880a70079 0xa4c16183dd032d) (w 0xee14381f2804b 0x1060f2802903b5 0x53a000c0010991 0x10e00084c30526)) (q (w 0x154a034c27306b1 0x154a042c5cd04e6 0x1a61b285cd00d2 0xa4c12081b30075) (w 0x9622982c3004a 0xbbc24f81ed0195 0x102c220853b0186 0x169a01dc2c307ba)))) (q (q (q (w 0xec2698175010a 0x133c2658189025e 0xbbc0b1849e8077 0x5d4269840b0882) (w 0x272042c2c307ba 0x17640c580d30026 0x14ec1a681550c32 0x27616183dd0cb6)) (q (w 0x162c04e806909a5 0x94267803b010a 0x10c00083fb0996 0xee030800a804b) (w 0x18a012c2b90049 0x28c1e58253003a 0x416182930c2e 0x185a021c12f004a))) (q (q (w 0xb0c26080a70ac6 0x133401280430002 0x19ca01ec03d004b 0x4fa021c3cb0782) (w 0x15ca034c41f01be 0x6ac03484990172 0xf1c1e783cb04a2 0xf742dd86090782)) (q (w 0x3a2034c2930586 0x17dc297408588a6 0xcf40f182050462 0x73405b80330086) (w 0x1a402f80610016 0xb0c0128293010a 0x9400d803d0002 0x6e165842e8003))))) (q (q (q (q (w 0x97a012c3b904f9 0x11042cb403d8ae2 0x7ec0a5800a8087 0x7ea030c2410c82) (w 0xaf420682410c2e 0x1254030816c80d3 0x19541d983bf0836 0xc2c040807300ea)) (q (w 0xc34049840d03de 0x18615e83090482 0x13bc2a3825100d1 0x11c03084fa810b) (w 0x18615e8309010a 0x137c27c84b1097d 0x7ec10b83eb0a8a 0x103415e83d30482))) (q (q (w 0x13c40ba818e810b 0x1a426e84bd09da 0x10c40fd82170782 0x21407a81a50482) (w 0x1841e9841b02aa 0xc24043840d03e2 0xaf418680910126 0x1a6293841a80c3)) (q (w 0x424034849d09a9 0x137425e824109da 0xaf420680470002 0x2161ff84f880d3) (w 0x195409e80a90015 0x276320827f03aa 0x27426f8085097d 0x184034824103f6)))) (q (q (q (w 0x5541848091010e 0x1d40b6808100e6 0x105c070830d0126 0x1ce20682bd0836) (w 0x12fc03ac2410109 0x554039830b09be 0x184034840d0836 0xc3404880870126)) (q (w 0x1d2039c2bd0612 0x137c25f84d702b6 0xf7c15480810502 0x1a403983b30772) (w 0x1034049809100c2 0xaf418680870612 0x1a60e2827c80c3 0xa2410980630b75))) (q (q (w 0xa340344073849e 0x64005406985ca 0x1d61f785ec8033 0x129a030c2df00c1) (w 0xecc012408180b6 0x216320800a804b 0x21e1f782e70c35 0x24624384ad06a5)) (q (w 0x24e023800109d1 0x27617b82f103e5 0xd6203ac2e700e9 0x17400140a382ea) (w 0x1aa02ec12500aa 0x92412f40a58492 0x1224085405580aa 0x17f419940a98192)))))) (q (q (q (q (q (w 0xa4429640b1866a 0x30624880b08173 0xaa061c2e50055 0x87c13f402b85be) (w 0xf942f940cb843a 0xa4428740cf84a6 0x32c041830e81a3 0x30606084828107)) (q (w 0x1862002c00500c5 0x32e1a8825b01a6 0xc1a06bc1d904cd 0x10841dd40898112) (w 0x107206fc21b0432 0xcdc30040e186ca 0x184404e862681d3 0x3be205843f06e6))) (q (q (w 0x72418b80fb067d 0x3c61c3838b07e2 0x1282021c2e70085 0xebc05240f587de) (w 0xde417b80f4814b 0x16004800481eb 0x26132801f0551 0x10d433280fd0ad9)) (q (w 0x9541e8401f8816 0x3ee02384c681f3 0x11c27d40fd898a 0x17c01d40ff89de) (w 0x40e1f2854a8077 0xaa083c3db02f9 0xbdc06f402b84aa 0x42622a811481bf)))) (q (q (q (w 0xb9c2208025003d 0x137402384de803f 0xfc418b8530804b 0x11c00084ea821b) (w 0x45606f830e8223 0x46e0ed82030371 0x2ea09dc17308cd 0x3540544027804e)) (q (w 0x1982054c391072a 0x604214815f0422 0xe9c12381f5094e 0xc0402d857f04c6) (w 0x30c0f940bb856a 0x114c2af402b8056 0x35602384ec8187 0xff4148829709f2))) (q (q (w 0x177407e413f88a2 0x4fe09f845b0c0a 0xdbc05680e701e5 0x2ba056c17901da) (w 0x494137814901d6 0x39e0368284815f 0x13da075c20f060d 0x11c27940ed8222)) (q (w 0x44602384fc81e7 0x1720a0c3d70989 0x3ec0a0405d8042 0x5d400d827c8283) (w 0x51c02e81448037 0xa442ca405d824a 0x3cc27441418282 0x50e2d485b081e7))))) (q (q (q (q (w 0x10c03a80df0105 0x14cc24f408385ce 0x4ea06fc2c30c2e 0x24134413b82e2) (w 0x51620682bf07ba 0x9fa0a3c2210981 0x8fc061406d80da 0x4b609684c08187)) (q (w 0x15240c083310af1 0x28605084c0829b 0x18a09cc1390981 0x17c2604063825e) (w 0x53e1ef84c080bf 0x13020b1c3e30981 0x29c260412b8256 0x5962b984c0814f))) (q (q (w 0x13020b3c5ab0981 0x12d42604169879a 0x5b621d84c082d7 0x13020b7c5f10981) (w 0x52c2604017802e 0x3de07b84c08297 0x1ca0a9c12f02a5 0x33c2604073825e)) (q (w 0x40e08184c0819f 0x1201dc03b0981 0xd940584005825e 0x4cc00f412f862a) (w 0xfbc146837f0392 0xa34041401f80ea 0x51203ac0870882 0xb7c127828d0056)))) (q (q (q (w 0x9a432080088057 0xb7c01583b3077a 0x212004c24f051a 0x541d982690096) (w 0xa141188069038a 0x7ca00ac24f051a 0x2631680150012 0x1cc320816f0015)) (q (w 0xaec07381f2802b 0x2600a80090582 0x5615e82c50bc5 0xc92015c2e70229) (w 0x4ec195404b814e 0x7fc11985c480d3 0x7ca039c1af03b6 0x193c0d7862d0136))) (q (q (w 0x134400084c70107 0xd54226839a810b 0x4dc0e981d7043a 0x1cc04180850282) (w 0x1403d4073835e 0x74031400580e6 0x99413383cb04a6 0x160d783e1000a)) (q (w 0x760a583cb02d9 0xb402583990189 0x7400580410052 0xa60d78005019e) (w 0x2c014803303c1 0x6bc00280cf003a 0xa2c00084c6800b 0x19c0b2401d800a))))))) (q (q (q (q (q (q (w 0x96428f40298826 0x2a002c005003a 0x76337816f00be 0xb61f5844f042d) (w 0x862be802104dd 0x120423786610149 0x5d43294041848e 0x19e072810480c7)) (q (w 0x10041d2831d083d 0xfe22b803e80e7 0x15f203dc05b0989 0x3f2041c179022e) (w 0x13c2042c2710002 0x8b4044409b8222 0xf615a803c8113 0x93c31681450bc5))) (q (q (w 0x22c26440a58396 0x3962238646819f 0x37a073c00501ed 0x105401440df87ba) (w 0x3de1a2812e8053 0x4160b180a7064d 0x3c410d81430031 0x7241f88209062e)) (q (w 0x154c2ef80e08033 0x31608080c481c3 0x13a2078c119018d 0x442a04101808e) (w 0xb9425940118026 0xa4093819c8223 0x175c0574029814e 0x1a60b8816100d2)))) (q (q (q (w 0x10c04381ad0055 0x18ac261402b8882 0x21e07a81328087 0x1a2057c15b09b9) (w 0x1274329805101a6 0x129c2ba800f0116 0x13ac27484dd015e 0xa34015400f8086)) (q (w 0x56c02184dd001e 0x392015c04309ba 0xa340158241010e 0x3e26280fb001e) (w 0xa0a015c0a101e1 0x2c41b1838f0a86 0xad40cc83070926 0x1662e780590046))) (q (q (w 0xc4c15681a10209 0x164183820f05ba 0x108c26582b50b1e 0x33c17d82b30046) (w 0x33c02c40698816 0x102c034831505f6 0x16626684c9001e 0x3c02c8147099d)) (q (w 0x8c26340598986 0x1d202cc0590047 0x8c02c800f028e 0x51c02cc1130047) (w 0xd1c27a4069801e 0x16402380ed01ce 0x13140348023001e 0xdc063400f8b86))))) (q (q (q (q (w 0x1e40874023823a 0x131400780fa80b3 0x48c0328148801f 0xf6c0f980f903a2) (w 0x43431280ab020e 0x1a60e483ed062e 0x7e007801f01f5 0x10e07d85c30085)) (q (w 0x12ec15a803703bd 0x3ac04b40378342 0x1d615982b50b1e 0x7240458037055a) (w 0x3c0a7840b011a 0x3c03485550086 0x10c2118049099e 0x3ec00780ef0992))) (q (q (w 0x9f2007c4c5003e 0xfbc316809d014a 0x7e007828b049e 0xd40ff815301ad) (w 0x7240a881e103b6 0x118201bc1ab0516 0x17423782630022 0x154092802100d6)) (q (w 0x18408881f28043 0x302021c4530186 0x5408d404981c6 0x57c0ac8476802b) (w 0x16c04081350106 0x15c0014055824a 0x18da001c12500a2 0x130a02dc08b02b6)))) (q (q (q (w 0x17614883eb0c1e 0x18626881410999 0x14cc00d85c90149 0xd9414883eb049e) (w 0x6c03d863e8037 0x17403084d309a2 0x134405c84cf09a2 0x2fc01380c68037)) (q (w 0x1344068801a804f 0x4c403881348037 0x18600d84c680bb 0x147c1fe84510985) (w 0x134a034c4d1008e 0x16e030806900b6 0x11c268851f0a59 0x16e264806100b6))) (q (q (w 0xef41e080df01f9 0x113c00d82990a56 0x17aa02dc05b09a2 0x10e40794035806a) (w 0x1426540618cee 0x1344325805a80d3 0x6c26380470a3e 0xda416a84288037)) (q (w 0xa24161804280b7 0xd3c2f783908087 0x1224116810a80d7 0x24406483910726) (w 0x78c12b803480e3 0xe433182e904fa 0xe60e483f1051a 0xbe4179803703e5)))))) (q (q (q (q (q (w 0xdb40e0403788fe 0x1e00380188103 0x26004807b094d 0x6601f84c302b6) (w 0xf6262807b0079 0x118c0018099005d 0x1440748575015a 0xae418a84a700ae)) (q (w 0x1a40028037099a 0x6c263801f09a6 0x64264803d024a 0x16d2001c4c7099e) (w 0x2f405585a10102 0x123c2318045006a 0x1740648483012a 0xc54074807d015a))) (q (q (w 0x134c01b84cd0572 0x47c00d84c7003e 0x15fa002c1250996 0xc1c113822b0082) (w 0x1e400284c5056a 0x132426981210976 0x4240af81590032 0x56c2618155099e)) (q (w 0x6c263801f0006 0x1601b81128007 0xbe431e806d0015 0xafc09481b10bc6) (w 0x93c145820704d6 0x18b405a801987ba 0x131c00484c9007a 0x131c002801a8013)))) (q (q (q (w 0x1ca002c003071a 0x69c10585a30252 0x1f418a806b01ee 0xbe1b283dd04b2) (w 0xadc008834d03f9 0x27c00686330452 0x123c01784cb00e2 0x119c06484750916)) (q (w 0xdc2668365015a 0x4940028541012a 0x134c3168019009e 0xc00d84c7003e) (w 0x16261803f0992 0x104213834b00d5 0x16c01080bb00aa 0x98c1d383ab0026))) (q (q (w 0x1ec15a846508be 0xfc2648005098a 0x5640ad815f0986 0x7c269800902aa) (w 0x214001801b098e 0xa3400340038036 0x1e0a6804c800b 0x1ba004c62d0031)) (q (w 0x6bc00e828b027a 0x3600180a7049e 0x5d4051806501c1 0x34263401186ca) (w 0x29c06c400d8002 0x3426840138006 0x6bc09e856e801b 0x360068003014e))))) (q (q (q (q (w 0x68402785890989 0xd540ce804b02d2 0x6600180a7001a 0x5d42a8808b00e9) (w 0x133c00784d30037 0x3400c84d1098a 0xc40a580528033 0x4e40b3812d0256)) (q (w 0xc053816303f2 0x131200cc0190986 0x334263401d801a 0x6600c801d008e) (w 0x4c09982370051 0xc00c84c908a6 0x76001805e8027 0x58a010c003029d))) (q (q (w 0xc0fc40298006 0xc6001816a805f 0x5a01bc00302dd 0xc08140178006) (w 0xee001803a807b 0xaa020c0030141 0x4c26740038006 0x6600c84c88027)) (q (w 0xa3426681130021 0xfc009838d0986 0x4c1c680050032 0x1342002c0190846) (w 0x1600c8005005a 0x3f2009c5a50855 0x134a002c005001a 0x14268800d001e)))) (q (q (q (w 0xb4222809a801f 0x34014800f0032 0x14e40054005800a 0x171a005c0370516) (w 0x7401d800b0c7a 0x1314004828b0c5a 0x19a005c4c70013 0x6440ae815705aa)) (q (w 0x22c031858f060e 0x2c0ba8551056a 0x1324005801b0992 0x47c059400b8986) (w 0x1040bd400d805e 0x5ec0208026801f 0x2dc2b4401982fe 0x64006401b8066))) (q (q (w 0x180c0544019823e 0x32c04480770092 0x64267836501c6 0x132c2668315056a) (w 0xa00cc0050312 0x6c0bd8041002e 0xe0178021001a 0x474011800f0329)) (q (w 0x133c15a8059011e 0x3601780190006 0x342ab80030571 0x1324002800b0012) (w 0x18e2001c4d1098e 0xe263800307a6 0x9c40128175000d 0x1342003c00305a6)))))))) (q (q (q (q (w 0xc00380018002 0x9403f84ea800f 0x1c000800304e2 0x192a000c003008e) (w 0x3ec26783f30a3e 0x1e00182710002 0xc004c08509a1 0x1e003813f0017)) (q (w 0x5d400383ad0005 0x42618141099a 0x36018856e8003 0x141c6802f08a2) (w 0x600080070016 0x400180470989 0x141413880608003 0x140c00080030126))) (q (q (w 0xd406240078002 0x2ac0aa803d0322 0xd940ba80130c6e 0x50428084ff068a) (w 0x24c2828007019e 0x2e00280010006 0x138428d802f0019 0x1414003838d0016)) (q (w 0x1400080030126 0x600080030202 0xa3412080150c45 0xba4002804308a6) (w 0xe2638001099e 0x10e4003c4d1010a 0x5dc003400b8002 0xc00580d50002)))) (q (q (w 0x1e14684c68007 0xd2c00880390999 0x1c26384cb09a2 0xe00280030002) (w 0x40018201098d 0x401f84c28007 0x1604280038006 0x4002817709a1)) (q (w 0xc13880fe800f 0x2001c007000a 0x134a000c00301ba 0x134400084c7003e) (w 0x426940038012 0x406d80028003 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2712893 : (runProg 5 (evenMask 217) (s2712893,get4 s2712893 0) p2712893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h62 h64 h76 h78 h79 h91 h92 h100 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2712893 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1934 101),Z3105,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z2219,Z3519,(R u79 Z751 79)⟩,⟨Z1182,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4134,Z1182⟩,⟨Z1588,Z2850,Z1588,Z1588⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z2000 101),(R u126 Z3210 126),(R u1 Z102 1)⟩,⟨(R u84 Z920 84),(R u37 Z2284 37),Z3689,(R u84 Z920 84)⟩,⟨Z1228,(R Z2588 u116 116),Z1228,Z1228⟩,⟨Z1712,(R Z2910 u116 116),Z1712,Z1712⟩⟩,⟨⟨Z400,(R u100 Z2054 100),(R u126 Z3293 126),Z400⟩,⟨(R (R u84 Z1038 84) u116 116),Z2366,(R (R Z3923 u12 12) u76 76),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1340 u92 92),(R Z2645 u116 116),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z1787 u33 33) u36 36),(R u121 Z2937 121),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨Z505,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319,Z505⟩,⟨(R u85 Z1111 85),Z2411,Z4070,(R u85 Z1111 85)⟩,⟨Z1527,(R Z2802 u117 117),Z1527,Z1527⟩,⟨(R (R u100 Z1868 100) u116 116),(R u121 Z2980 121),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1939 101),(R (R Z3129 u53 53) u62 62),(R u65 Z25 65)⟩,⟨(R u14 Z792 14),Z2250,Z3546,(R u14 Z792 14)⟩,⟨Z1202,Z2482,Z4147,Z1202⟩,⟨Z1606,(R Z2855 u117 117),Z1606,Z1606⟩⟩,⟨⟨(R u65 Z118 65),Z2025,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z118 65)⟩,⟨Z929,Z2325,Z3813,Z929⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2592,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R Z1735 u33 33) u36 36),(R u57 Z2925 57),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R Z429 u137 137),(R u57 Z2074 57),Z3299,(R Z429 u137 137)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2377 u78 78),(R (R Z3931 u12 12) u76 76),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2652,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1799 100),(R u121 Z2941 121),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u27 Z532 27),Z2166,Z3325,(R u27 Z532 27)⟩,⟨(R u21 Z1133 21),(R u79 Z2415 79),Z4115,(R u21 Z1133 21)⟩,⟨(R u126 Z1541 126),Z2814,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u37 Z1875 37),(R u121 Z3027 121),(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1961 37),(R u121 Z3144 121),(R u1 Z44 1)⟩,⟨(R u79 Z812 79),(R u100 Z2257 100),Z3645,(R u79 Z812 79)⟩,⟨(R u84 Z1214 84),Z2487,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2880 u64 64) u184 184),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u84 Z173 84),(R u100 Z2042 100),Z3258,(R u84 Z173 84)⟩,⟨(R (R Z959 u17 17) u20 20),(R u14 Z2336 14),Z3823,(R (R Z959 u17 17) u20 20)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2613,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1753 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨(R u14 Z465 14),(R u121 Z2096 121),(R u126 Z3303 126),(R u14 Z465 14)⟩,⟨Z1076,Z2387,(R (R Z3937 u12 12) u76 76),Z1076⟩,⟨(R u21 Z1467 21),Z2766,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z1811,(R u121 Z2945 121),Z1811,Z1811⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z2170,Z3427,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1143 21),Z2420,Z4123,(R u21 Z1143 21)⟩,⟨(R u27 Z1554 27),(R Z2829 u53 53),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z1895 101),(R u121 Z3039 121),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1985 101),(R u126 Z3206 126),(R u65 Z65 65)⟩,⟨Z901,(R u100 Z2266 100),Z3663,Z901⟩,⟨(R u84 Z1221 84),Z2541,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1655 u92 92),Z2901,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u100 Z2048 100),Z3262,(R (R Z298 u69 69) u78 78)⟩,⟨Z981,(R u14 Z2347 14),Z3872,Z981⟩,⟨(R Z1336 u92 92),(R Z2641 u116 116),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z1763 u97 97),(R u121 Z2933 121),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R u14 Z477 14),Z2117,Z3307,(R u14 Z477 14)⟩,⟨(R u21 Z1082 21),Z2399,Z4043,(R u21 Z1082 21)⟩,⟨(R u14 Z1506 14),(R u126 Z2794 126),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u100 Z1857 100),(R u121 Z2976 121),(R u100 Z1857 100),(R u100 Z1857 100)⟩⟩,⟨⟨(R u14 Z683 14),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495,(R u14 Z683 14)⟩,⟨(R u85 Z1159 85),(R u79 Z2426 79),Z4129,(R u85 Z1159 85)⟩,⟨(R u27 Z1571 27),Z2840,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z1910 37),(R Z3101 u92 92),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1936 101),(R u57 Z3117 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z756 79),Z2220,Z3521,(R u79 Z756 79)⟩,⟨Z1191,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4137,Z1191⟩,⟨(R u79 Z1589 79),Z2851,(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R u1 Z103 1),Z2011,Z3211,(R u1 Z103 1)⟩,⟨(R u84 Z922 84),(R u37 Z2290 37),Z3752,(R u84 Z922 84)⟩,⟨Z1235,(R Z2589 u116 116),Z1235,Z1235⟩,⟨Z1729,(R Z2911 u116 116),Z1729,Z1729⟩⟩,⟨⟨Z404,(R u100 Z2056 100),(R u126 Z3294 126),Z404⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u126 Z2367 126),(R (R Z3925 u12 12) u76 76),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u27 Z1358 27),Z2646,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u121 Z2938 121),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321,(R (R Z506 u76 76) u78 78)⟩,⟨Z1129,(R u79 Z2412 79),Z4071,Z1129⟩,⟨(R u126 Z1530 126),Z2806,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R u100 Z1869 100) u116 116),(R u121 Z2981 121),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1958,(R u126 (R u121 Z3132 121) 126),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u14 Z793 14),(R u100 Z2251 100),Z3632,(R u14 Z793 14)⟩,⟨(R Z1203 u20 20),Z2483,Z4153,(R Z1203 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2856 u117 117),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z129 65),Z2026,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z129 65)⟩,⟨Z936,Z2329,Z3816,Z936⟩,⟨(R u121 Z1268 121),(R Z2593 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z1749 100),(R u57 Z2926 57),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u65 Z434 65),(R u57 Z2076 57),Z3300,(R u65 Z434 65)⟩,⟨(R u85 Z1060 85),Z2382,(R (R Z3932 u12 12) u76 76),(R u85 Z1060 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2658,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1800 100),(R u121 Z2942 121),(R u100 Z1800 100),(R u100 Z1800 100)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z2167,Z3327,(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1140 21),Z2416,Z4117,(R u21 Z1140 21)⟩,⟨(R u126 Z1544 126),Z2815,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3028 121),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1969 37),(R u126 Z3200 126),(R u1 Z45 1)⟩,⟨(R u79 Z813 79),(R u100 Z2260 100),Z3649,(R u79 Z813 79)⟩,⟨(R u84 Z1215 84),Z2488,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u100 Z2043 100),Z3259,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z968 84),Z2340,Z3854,(R u84 Z968 84)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1754 100),(R u121 Z2930 121),(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R u14 Z466 14),(R u121 Z2100 121),(R u126 Z3304 126),(R u14 Z466 14)⟩,⟨(R u21 Z1077 21),Z2388,(R (R Z3939 u12 12) u76 76),(R u21 Z1077 21)⟩,⟨(R u85 Z1475 85),(R (R Z2778 u53 53) u62 62),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z1817 u97 97),(R u126 (R u121 Z2973 121) 126),(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨(R u79 Z657 79),Z2188,Z3445,(R u79 Z657 79)⟩,⟨(R Z1154 u151 151),(R u79 Z2421 79),Z4124,(R Z1154 u151 151)⟩,⟨(R u27 Z1558 27),Z2837,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3052,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1987 101),(R u126 Z3207 126),(R u65 Z68 65)⟩,⟨Z903,(R Z2272 u76 76),Z3665,Z903⟩,⟨Z1223,Z2551,Z1223,Z1223⟩,⟨Z1656,(R Z2906 u116 116),Z1656,Z1656⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z2049 100),Z3263,(R u79 Z334 79)⟩,⟨(R (R Z988 u81 81) u91 91),Z2356,(R (R Z3895 u12 12) u76 76),(R (R Z988 u81 81) u91 91)⟩,⟨(R Z1337 u92 92),(R Z2642 u116 116),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z1765,(R u121 Z2934 121),Z1765,Z1765⟩⟩,⟨⟨(R u14 Z478 14),Z2135,Z3308,(R u14 Z478 14)⟩,⟨(R u85 Z1103 85),(R Z2406 u15 15),Z4046,(R u85 Z1103 85)⟩,⟨(R u14 Z1512 14),(R u126 Z2796 126),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R (R u100 Z1865 100) u116 116),(R u126 (R u121 Z2977 121) 126),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩⟩,⟨⟨(R u14 Z684 14),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501,(R u14 Z684 14)⟩,⟨(R u85 Z1168 85),(R u79 Z2427 79),Z4130,(R u85 Z1168 85)⟩,⟨(R u79 Z1582 79),Z2841,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u37 Z1911 37),(R (R Z3102 u92 92) u116 116),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1937 101),(R u57 Z3118 57),(R u65 Z19 65)⟩,⟨(R u79 Z775 79),Z2221,Z3524,(R u79 Z775 79)⟩,⟨Z1196,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4138,Z1196⟩,⟨(R u79 Z1595 79),Z2852,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u1 Z104 1),Z2019,Z3227,(R u1 Z104 1)⟩,⟨(R u84 Z923 84),(R u37 Z2296 37),Z3753,(R u84 Z923 84)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2590 u116 116),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1732,(R u57 Z2923 57),Z1732,Z1732⟩⟩,⟨⟨Z406,(R u57 Z2067 57),Z3296,Z406⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u126 Z2369 126),(R (R Z3929 u12 12) u76 76),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2648,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1796 100),(R u121 Z2939 121),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨Z512,Z2164,Z3322,Z512⟩,⟨(R u21 Z1130 21),Z2413,Z4075,(R u21 Z1130 21)⟩,⟨(R u126 Z1533 126),Z2811,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R u100 Z1870 100) u116 116),(R u121 Z2982 121),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u37 Z1959 37),(R u126 (R u121 Z3137 121) 126),(R u1 Z41 1)⟩,⟨Z797,(R u100 Z2254 100),Z3635,Z797⟩,⟨(R Z1205 u20 20),Z2484,Z4164,(R Z1205 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z2859,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z130 65),Z2031,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z130 65)⟩,⟨(R u27 Z954 27),Z2330,Z3817,(R u27 Z954 27)⟩,⟨(R u121 Z1271 121),Z2594,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z1750 100),(R u57 Z2927 57),(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u65 Z437 65),(R u57 Z2080 57),(R u126 Z3301 126),(R u65 Z437 65)⟩,⟨(R u85 Z1066 85),Z2383,(R (R Z3933 u12 12) u76 76),(R u85 Z1066 85)⟩,⟨(R u21 Z1449 21),Z2753,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u100 Z1801 100),(R u121 Z2943 121),(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩,⟨⟨(R u79 Z551 79),Z2168,Z3328,(R u79 Z551 79)⟩,⟨(R u21 Z1141 21),(R u79 Z2417 79),Z4120,(R u21 Z1141 21)⟩,⟨(R Z1547 u78 78),Z2823,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u101 Z1889 101),(R u121 Z3036 121),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1970 37),(R u126 Z3204 126),(R u65 Z63 65)⟩,⟨Z883,Z2261,Z3651,Z883⟩,⟨Z1217,(R u57 Z2490 57),Z1217,Z1217⟩,⟨(R Z1653 u92 92),(R (R Z2884 u64 64) u184 184),(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u100 Z2044 100),Z3260,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z969 84),(R u14 Z2342 14),Z3866,(R u84 Z969 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1755,(R u121 Z2931 121),Z1755,Z1755⟩⟩,⟨⟨Z469,(R u121 Z2102 121),(R u126 Z3305 126),Z469⟩,⟨(R u21 Z1080 21),Z2390,Z4039,(R u21 Z1080 21)⟩,⟨Z1500,(R u126 Z2790 126),Z1500,Z1500⟩,⟨(R u100 Z1845 100),(R u121 Z2974 121),(R u100 Z1845 100),(R u100 Z1845 100)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488,(R u79 Z660 79)⟩,⟨(R u85 Z1156 85),(R u79 Z2424 79),Z4125,(R u85 Z1156 85)⟩,⟨(R u27 Z1560 27),Z2838,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z1906 37),(R Z3099 u116 116),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1996 101),(R u126 Z3208 126),(R u65 Z69 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z2276,Z3668,(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1225 84),(R (R Z2562 u58 58) u178 178),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1657 u92 92),(R Z2907 u116 116),(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z2050 100),(R u126 Z3291 126),(R u79 Z335 79)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u126 Z2358 126),Z3907,(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1338 u92 92),(R Z2643 u116 116),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z1782,(R u121 Z2935 121),Z1782,Z1782⟩⟩,⟨⟨Z479,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317,Z479⟩,⟨(R u85 Z1106 85),(R Z2408 u15 15),Z4068,(R u85 Z1106 85)⟩,⟨(R u14 Z1514 14),(R u126 Z2797 126),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u100 Z1866 100),(R u126 (R u121 Z2978 121) 126),(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u14 Z690 14),Z2217,Z3505,(R u14 Z690 14)⟩,⟨(R u85 Z1170 85),(R u79 Z2428 79),Z4132,(R u85 Z1170 85)⟩,⟨Z1583,Z2842,Z1583,Z1583⟩,⟨(R Z1931 u166 166),(R (R Z3103 u92 92) u116 116),(R Z1931 u166 166),(R Z1931 u166 166)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1938 101),(R u57 Z3124 57),(R u65 Z21 65)⟩,⟨Z777,Z2222,Z3525,Z777⟩,⟨Z1197,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4140,Z1197⟩,⟨(R u79 Z1599 79),(R Z2853 u117 117),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u65 Z117 65),Z2020,Z3231,(R u65 Z117 65)⟩,⟨(R u84 Z924 84),(R u101 Z2304 101),Z3756,(R u84 Z924 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2591 u116 116),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z1734 u33 33) u36 36),(R u57 Z2924 57),(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨(R u1 Z408 1),(R u57 Z2070 57),Z3298,(R u1 Z408 1)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u126 Z2372 126),(R (R Z3930 u12 12) u76 76),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2649,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z1797 100),(R u121 Z2940 121),(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u27 Z528 27),Z2165,Z3323,(R u27 Z528 27)⟩,⟨(R u21 Z1131 21),Z2414,Z4078,(R u21 Z1131 21)⟩,⟨(R u126 Z1539 126),Z2813,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u37 Z1873 37),(R u121 Z3026 121),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1960 37),(R u126 (R u121 Z3138 121) 126),(R u1 Z43 1)⟩,⟨(R u79 Z811 79),Z2255,Z3644,(R u79 Z811 79)⟩,⟨(R u84 Z1213 84),Z2486,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1630 u64 64) u160 160),Z2869,(R (R Z1630 u64 64) u160 160),(R (R Z1630 u64 64) u160 160)⟩⟩,⟨⟨Z139,(R Z2034 u36 36),(R (R (R Z3236 u59 59) u64 64) u191 191),Z139⟩,⟨(R u27 Z956 27),(R u14 Z2333 14),Z3821,(R u27 Z956 27)⟩,⟨Z1288,Z2610,Z1288,Z1288⟩,⟨(R u100 Z1752 100),(R u57 Z2928 57),(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨Z459,(R u121 Z2093 121),(R u126 Z3302 126),Z459⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2385,(R (R Z3936 u12 12) u76 76),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1456 21),Z2765,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z1810,(R u121 Z2944 121),Z1810,Z1810⟩⟩,⟨⟨(R u79 Z556 79),Z2169,Z3424,(R u79 Z556 79)⟩,⟨(R u21 Z1142 21),(R u79 Z2418 79),Z4121,(R u21 Z1142 21)⟩,⟨Z1553,Z2824,Z1553,Z1553⟩,⟨(R u101 Z1891 101),(R u121 Z3037 121),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1972 37),(R u126 Z3205 126),(R u65 Z64 65)⟩,⟨Z900,(R u100 Z2263 100),Z3661,Z900⟩,⟨(R u84 Z1219 84),(R u121 Z2516 121),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1654 u92 92),(R (R Z2885 u64 64) u184 184),(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z2045,Z3261,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z972 84),(R u14 Z2344 14),Z3868,(R u84 Z972 84)⟩,⟨(R Z1335 u92 92),(R (R Z2618 u59 59) u179 179),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z1758,(R u121 Z2932 121),Z1758,Z1758⟩⟩,⟨⟨(R u14 Z476 14),(R u121 Z2106 121),(R u126 Z3306 126),(R u14 Z476 14)⟩,⟨(R u21 Z1081 21),Z2394,Z4040,(R u21 Z1081 21)⟩,⟨(R u14 Z1503 14),(R u126 Z2793 126),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u100 Z1851 100),(R u121 Z2975 121),(R u100 Z1851 100),(R u100 Z1851 100)⟩⟩,⟨⟨(R u14 Z681 14),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491,(R u14 Z681 14)⟩,⟨(R u85 Z1157 85),Z2425,Z4126,(R u85 Z1157 85)⟩,⟨(R u27 Z1566 27),Z2839,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z1907 37),(R (R Z3100 u92 92) u116 116),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1998 101),(R u126 Z3209 126),(R u65 Z70 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z2278 37),Z3670,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1226 84),(R (R Z2563 u58 58) u178 178),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1658 u92 92),Z2909,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨(R u79 Z343 79),Z2051,(R u126 Z3292 126),(R u79 Z343 79)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u126 Z2361 126),Z3908,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1339,(R Z2644 u116 116),Z1339,Z1339⟩,⟨Z1785,(R u121 Z2936 121),Z1785,Z1785⟩⟩,⟨⟨Z495,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318,Z495⟩,⟨(R u85 Z1109 85),Z2409,Z4069,(R u85 Z1109 85)⟩,⟨(R u14 Z1517 14),(R u126 Z2799 126),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R u100 Z1867 100) u116 116),(R u126 (R u121 Z2979 121) 126),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨(R (R u14 Z695 14) u142 142),Z2218,Z3517,(R (R u14 Z695 14) u142 142)⟩,⟨(R u85 Z1171 85),Z2435,Z4133,(R u85 Z1171 85)⟩,⟨(R u79 Z1587 79),Z2849,(R u79 Z1587 79),(R u79 Z1587 79)⟩,⟨(R u101 Z1933 101),(R (R Z3104 u92 92) u116 116),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2712893 ok2712893)
