import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644276252) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 62128917192783) (lf 16712130775)) (node (node (lf 110511187370117) (lf 15033958496) (lf 110511187370117) (lf 110511187370117)) (lf 1387141674136125460) (lf 14967070931) (lf 3490067)) (node (node (lf 1677910035) (lf 131956831289446) (lf 1677910035) (lf 1677910035)) (lf 11732696719070832476190) (lf 1062977070778040516) (lf 3342663)) (node (lf 53328528793625) (lf 40136939708425) (lf 1957999) (lf 3449251))) (node (node (node (lf 1409392645) (lf 16912449566) (lf 1409392645) (lf 1409392645)) (lf 15906250925) (lf 114912724066449) (lf 17114816731)) (node (node (lf 1171471) (lf 15302418532) (lf 1171471) (lf 1171471)) (lf 12953493657) (lf 69825498701915) (lf 3408159)) (node (node (lf 83573018345606) (lf 17047683198) (lf 83573018345606) (lf 83573018345606)) (lf 581699) (lf 9076843046387410583718) (lf 3359063)) (node (lf 303139) (lf 1044949476249731208) (lf 140203773452495) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 15302156388) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 1761491) (lf 1720444884831944766)) (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 140202833862875) (lf 3260715)) (node (lf 17044376608787) (lf 125907571875973) (lf 1117024664621449416) (lf 3539297)) (node (lf 125906229502117) (lf 12249124497688531337228) (lf 13577312605488510795824) (lf 10200834072))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 139101174472885) (lf 15101321377) (lf 3473719)) (node (lf 10478020867438799912972) (lf 98531217821735768159698950) (lf 68726792429645) (lf 3244399)) (node (lf 95668720124038) (lf 7449731087) (lf 811059) (lf 139648178307096)))) (node (node (node (node (lf 1597573) (lf 12080021534) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 62128917192777) (lf 16712130793)) (node (node (lf 1155085) (lf 1925312) (lf 1155085) (lf 1155085)) (lf 12685058227) (lf 2072795) (lf 3408153)) (node (node (lf 47830836387863) (lf 16107044971) (lf 47830836387863) (lf 47830836387863)) (lf 139650796044462) (lf 1062977070777794724) (lf 3457353)) (node (lf 53328528777233) (lf 1477224663142154248) (lf 69826572574799) (lf 3391869))) (node (node (node (lf 4630814725) (lf 1572899) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 132506252353737) (lf 68727732019261)) (node (node (lf 9961593105863934074886) (lf 1597547) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12886376600) (lf 53332690001951) (lf 3211553)) (node (lf 18143619768341) (lf 1630403) (lf 136904835916005) (lf 3490135)) (node (lf 1351843) (lf 1794253) (lf 9372026984762366017742) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 1335403) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 14430134419) (lf 1148555360443678910)) (node (node (lf 12013707411) (lf 16644636744) (lf 12013707411) (lf 12013707411)) (lf 33538661785629) (lf 140202699612375) (lf 3211569)) (node (lf 50031738740763) (lf 1630279) (lf 876643) (lf 3424613)) (node (lf 1026919682631049378) (lf 1679557) (lf 132507192107217) (lf 10201096216))) (node (node (node (lf 1677795333) (lf 125356405981236) (lf 1677795333) (lf 1677795333)) (lf 434227) (lf 999917328870719638) (lf 3482023)) (node (node (lf 10537312403) (lf 16644833376) (lf 10537312403) (lf 10537312403)) (lf 103915996946589) (lf 6913040483) (lf 3211583)) (node (lf 12684861581) (lf 127008023060679) (lf 132507057823949) (lf 3375473)) (node (lf 2617548809) (lf 16040730831) (lf 2023651) (lf 98966515908636)))) (node (node (node (node (lf 1335443) (lf 13422362654) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 101553901283135817486237712) (lf 8389615707)) (node (node (lf 9887797121270329483268) (lf 17047224446) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148056213) (lf 1843357) (lf 3522841)) (node (node (lf 47830836371475) (lf 16912449643) (lf 47830836371475) (lf 47830836371475)) (lf 106115691323553) (lf 1612349146651181094) (lf 3244363)) (node (lf 123705863938201) (lf 128106595147913) (lf 110620845065368920025317422) (lf 3506557))) (node (node (node (lf 13221568645) (lf 1597603) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 8855446076609906966728) (lf 1711436586065690684)) (node (node (lf 82209907429036952849055752) (lf 2031811) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228358203) (lf 69825364451415) (lf 3408169)) (node (lf 1261025489527685140) (lf 55530505183301) (lf 136904835915977) (lf 3211615)) (node (lf 1351717) (lf 1925327) (lf 1974385) (lf 125353990062096))) (node (node (node (lf 11208302727) (lf 2031651) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 14094467220) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11658617006051033448476) (lf 1843297) (lf 3391797)) (node (lf 119859250954395) (lf 56630687899719) (lf 1925347) (lf 3359079)) (node (lf 385063) (lf 15906480269) (lf 8892402629997261095088) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 131953475846196) (lf 40133852274697) (lf 40133852274697)) (lf 417811) (lf 9076798001593970114710) (lf 3490055)) (node (node (lf 10268876933) (lf 15301697636) (lf 10268876933) (lf 10268876933)) (lf 1564735) (lf 1876069) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 118211393151111) (lf 132507057627309) (lf 3482023)) (node (lf 162730271342600) (lf 13893165199) (lf 2056403) (lf 109961632350236)))) (node (node (node (node (lf 872488965) (lf 15435874334) (lf 872488965) (lf 872488965)) (lf 7315234853) (lf 132506252353743) (lf 8255135803)) (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (lf 170428463464470) (lf 2072733) (lf 3391773)) (node (node (lf 5838725143) (lf 16644964464) (lf 5838725143) (lf 5838725143)) (lf 12953460897) (lf 128108608413863) (lf 3391821)) (node (lf 123708011454617) (lf 936859236700815496) (lf 132507192058063) (lf 3408255))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 6107619411) (lf 2089087)) (node (node (lf 7674638256168252850316) (lf 17047249022) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8254873627) (lf 52232641437727) (lf 3522857)) (node (lf 10805780631) (lf 13758963909) (lf 136905372803273) (lf 3440993)) (node (lf 6778429477) (lf 1679437) (lf 62129722499121) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 17046683683) (lf 11208417415) (lf 11208417415)) (lf 11216124826914795126800) (lf 52232641372183) (lf 3227907)) (node (node (lf 29139004465171) (lf 131955757547606) (lf 29139004465171) (lf 29139004465171)) (lf 103916399665309) (lf 193520556818464) (lf 3522869)) (node (lf 15944730714125) (lf 56630151012359) (lf 62129722662989) (lf 3506535)) (node (lf 6912532487) (lf 7449747535) (lf 1007715) (lf 15771828248))) (node (node (node (lf 110510650499207) (lf 1572931) (lf 110510650499207) (lf 110510650499207)) (lf 837768498751226002) (lf 12765696389844703002650) (lf 3293455)) (node (node (lf 12147925125) (lf 138553766936676) (lf 12147925125) (lf 12147925125)) (lf 4228243487) (lf 1603336999258325028) (lf 3342661)) (node (lf 18144022470681) (lf 8486430125394151096454) (lf 9298240007368016167116) (lf 3391859)) (node (lf 483375) (lf 8781650092566125265038) (lf 1728691) (lf 126454307012636))))) (node (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 53331750395977) (lf 17114783975)) (node (node (lf 110511187435657) (lf 15302393956) (lf 110511187435657) (lf 110511187435657)) (lf 1387137825643986964) (lf 16846151899) (lf 3178773)) (node (node (lf 47830433718291) (lf 16644882534) (lf 47830433718291) (lf 47830433718291)) (lf 140200686117051) (lf 1062977070778040484) (lf 3375433)) (node (lf 53328528793617) (lf 1477224663142154308) (lf 69826572574823) (lf 3187075))) (node (node (node (lf 2483134469) (lf 17046683678) (lf 2483134469) (lf 2483134469)) (lf 12684992677) (lf 132506252353741) (lf 17114816699)) (node (node (lf 17043571204103) (lf 15435874371) (lf 17043571204103) (lf 17043571204103)) (lf 16711688373) (lf 53332690034719) (lf 3440927)) (node (node (lf 117657945956498) (lf 139654889193596) (lf 117657945956498) (lf 117657945956498)) (lf 680003) (lf 9076870068535266164902) (lf 3408215)) (node (lf 319523) (lf 12175328519692063703106) (lf 140203773452463) (lf 10939924496))) (node (node (node (lf 2617368583) (lf 15435874339) (lf 2617368583) (lf 2617368583)) (lf 12819243183) (lf 1794259) (lf 1720444884026638398)) (node (node (lf 5570207763) (lf 13422649416) (lf 5570207763) (lf 5570207763)) (lf 33539064504349) (lf 123710025162959) (lf 3309867)) (node (lf 32437673631771) (lf 15369609413) (lf 1925227) (lf 3309923)) (node (lf 125905692565637) (lf 14027432133) (lf 1657386792661942320) (lf 10939990040))) (node (node (node (lf 1677795335) (lf 109963242962996) (lf 1677795335) (lf 1677795335)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3350935)) (node (node (lf 10182728842672787832836) (lf 126458870415456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115557073053) (lf 15101206689) (lf 3506487)) (node (lf 10805813389) (lf 118211393167559) (lf 68726792429613) (lf 3285391)) (node (lf 126455515504802) (lf 100949364644900102929432590) (lf 679987) (lf 10469228572)))) (node (node (node (node (lf 1204359) (lf 1572894) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 53331750363153) (lf 16712122600)) (node (node (lf 15944059559941) (lf 16107700336) (lf 15944059559941) (lf 15944059559941)) (lf 12148170917) (lf 1794205) (lf 3424537)) (node (node (lf 1677910023) (lf 16108052592) (lf 1677910023) (lf 1677910023)) (lf 12953575613) (lf 1892455) (lf 3490121)) (node (lf 53328528744465) (lf 1477224663142137864) (lf 69826572574767) (lf 3416479))) (node (node (node (lf 9463472261) (lf 1573027) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 123709085524113) (lf 208915598884972)) (node (node (lf 113809185431687) (lf 16107044931) (lf 113809185431687) (lf 113809185431687)) (lf 16644571316) (lf 69825498701903) (lf 3178789)) (node (lf 13745439023113) (lf 1728707) (lf 128108608659657) (lf 3539287)) (node (lf 1368227) (lf 1925325) (lf 8855513644349823500462) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 1925283) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 1728709) (lf 1148555360443547838)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 68723570810925) (lf 140202699579599) (lf 3309873)) (node (lf 10404369013426501156891) (lf 47834058006599) (lf 1007723) (lf 3457381)) (node (lf 1026915284114751620) (lf 15906480325) (lf 132507192107185) (lf 13087473688))) (node (node (node (lf 40133852209157) (lf 126455917625396) (lf 40133852209157) (lf 40133852209157)) (lf 3959857203) (lf 1108007568553951382) (lf 3514795)) (node (node (lf 12147925139) (lf 138553498501216) (lf 12147925139) (lf 12147925139)) (lf 139100905971885) (lf 106993846205060452603936802) (lf 3277119)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 132507057823917) (lf 3408241)) (node (lf 3288653833) (lf 14027448463) (lf 2023635) (lf 12886179868)))) (node (node (node (node (lf 1597587) (lf 14362001438) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 123709085573321) (lf 8389615675)) (node (node (lf 86321394720901) (lf 13422362691) (lf 86321394720901) (lf 86321394720901)) (lf 846776247694688404) (lf 15101173917) (lf 3244315)) (node (node (lf 5838659603) (lf 16913358972) (lf 5838659603) (lf 5838659603)) (lf 12953559217) (lf 1612345298024710182) (lf 3260747)) (node (lf 106113677893777) (lf 128107132035269) (lf 110621361578709332567638062) (lf 3539325))) (node (node (node (lf 10000375941) (lf 13422362659) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 8855378520966094717072) (lf 208915598770236)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094124083) (lf 52232909938719) (lf 3424553)) (node (lf 1261021641035644936) (lf 55530236715013) (lf 136905372803301) (lf 3318163)) (node (lf 3557138469) (lf 1794243) (lf 62129856946257) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 2031779) (lf 13355786375) (lf 13355786375)) (lf 7583703087) (lf 1761367) (lf 3162371)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 106115557187765) (lf 53332689952801) (lf 3424565)) (node (lf 119859250946194) (lf 47833655336967) (lf 2056427) (lf 3408231)) (node (lf 6912598055) (lf 1695823) (lf 1085498367919390896) (lf 125354526933016))) (node (node (node (lf 4899086345) (lf 16644472884) (lf 4899086345) (lf 4899086345)) (lf 3959840787) (lf 6376087635) (lf 3178761)) (node (node (lf 12147957909) (lf 15772450916) (lf 12147957909) (lf 12147957909)) (lf 4228341791) (lf 55531981545509) (lf 3178821)) (node (lf 86441664369572614550765582) (lf 127007486173319) (lf 139104127590605) (lf 3506545)) (node (lf 162730942447624) (lf 16040845519) (lf 2056371) (lf 117658213859356)))) (node (node (node (node (lf 1409359877) (lf 1925150) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 123709085573265) (lf 17114833147)) (node (node (lf 918820095555379332) (lf 15033172035) (lf 918820095555379332) (lf 918820095555379332)) (lf 170427658059798) (lf 1135030266031079580) (lf 3490077)) (node (node (lf 5838659591) (lf 138554572243056) (lf 5838659591) (lf 5838659591)) (lf 869299194305052832) (lf 9076870068535266394310) (lf 3359055)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 132507192058031) (lf 3441023))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 5839151123) (lf 69826438225983)) (node (node (lf 7674638256168252850312) (lf 117661166649416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819341499) (lf 69825364418591) (lf 3162411)) (node (lf 10268893321) (lf 125907840344261) (lf 1117024664621465828) (lf 3473761)) (node (lf 6778298373) (lf 5436448837) (lf 1657386792662171728) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 17046986878) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 1540282755446358086) (lf 3252619)) (node (node (lf 15944596496389) (lf 16644751446) (lf 15944596496389) (lf 15944596496389)) (lf 139100906021045) (lf 1585320401457250336) (lf 3359031)) (node (lf 33537051025429) (lf 56630687883271) (lf 62129722662957) (lf 3539303)) (node (lf 6912598055) (lf 6375989319) (lf 1007699) (lf 131951596797976))) (node (node (node (lf 110511187370119) (lf 1597632) (lf 110511187370119) (lf 110511187370119)) (lf 1482805) (lf 1827035) (lf 3457297)) (node (node (lf 6641530511650192507012) (lf 139653278580836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8523341871) (lf 13134568224772871192612) (lf 3211591)) (node (lf 18144022470673) (lf 8486466154191170060422) (lf 8855504637150434525356) (lf 3506547)) (node (lf 10994736881380318609442) (lf 1712209) (lf 1126035161941164210) (lf 10469859356))))) (node (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (lf 1433763) (lf 62127843418185) (lf 17114783959)) (node (node (lf 684626317392527492) (lf 15436611686) (lf 684626317392527492) (lf 684626317392527492)) (lf 11363464594523139899412) (lf 1843419) (lf 3277077)) (node (node (lf 17044108140551) (lf 138553901154406) (lf 17044108140551) (lf 17044108140551)) (lf 140200686117039) (lf 1044961022799544484) (lf 3408201)) (node (lf 18143888220177) (lf 12101424440460528091144) (lf 62129856897103) (lf 3219847))) (node (node (node (lf 2483200005) (lf 12080021539) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 123709085556881) (lf 9372081034554964132026)) (node (node (lf 25840603766799) (lf 15436636262) (lf 25840603766799) (lf 25840603766799)) (lf 16711590041) (lf 53332690001999) (lf 3490079)) (node (lf 117657945956486) (lf 811075) (lf 9076870067985174806694) (lf 3424599)) (node (lf 417827) (lf 1695949) (lf 131407143362735) (lf 98965710602256))) (node (node (node (lf 4764852231) (lf 15436374118) (lf 4764852231) (lf 4764852231)) (lf 16040468655) (lf 1728659) (lf 14093884496544365527102)) (node (node (lf 82814444134824463330082835) (lf 15772221512) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570860085) (lf 140202833862871) (lf 3326251)) (node (lf 50029859676187) (lf 15369543813) (lf 893035) (lf 3375461)) (node (lf 125906229436549) (lf 1712333) (lf 1657386792527724592) (lf 98966247473176))) (node (node (node (lf 4899020807) (lf 117659824472116) (lf 4899020807) (lf 4899020807)) (lf 132504104607889) (lf 122609976533143) (lf 3416479)) (node (node (lf 10182836931262867980292) (lf 15772418144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139101174472877) (lf 123709957996704) (lf 3522871)) (node (lf 12684894365) (lf 127007486189767) (lf 110016382146554406048989228) (lf 3309935)) (node (lf 126455045701766) (lf 14027448519) (lf 1666398938913718322) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 548894) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 62127843385361) (lf 2056315)) (node (node (lf 24740957921293) (lf 2031808) (lf 24740957921293) (lf 24740957921293)) (lf 12148170901) (lf 1843405) (lf 3473689)) (node (node (lf 47830433718279) (lf 2031723) (lf 47830433718279) (lf 47830433718279)) (lf 12953575601) (lf 61029808136231) (lf 3539273)) (node (lf 10625756950164884652048) (lf 128106595147973) (lf 69826438291535) (lf 3441021))) (node (node (node (lf 10000343173) (lf 1597475) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 132505178546321) (lf 1711436586065690684)) (node (node (lf 113811198713999) (lf 16107724912) (lf 113811198713999) (lf 113811198713999)) (lf 16644472984) (lf 53332689936415) (lf 3309861)) (node (lf 10330320810210796666888) (lf 1859779) (lf 136905372803303) (lf 3391835)) (node (lf 1466531) (lf 1695939) (lf 9372026984762365821102) (lf 109960827043856))) (node (node (node (lf 79187223900077411688054791) (lf 16107044899) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16040452239) (lf 1728661) (lf 1148555359906676926)) (node (node (lf 12013723795) (lf 139651399532616) (lf 12013723795) (lf 12013723795)) (lf 68723570810909) (lf 1008928926708973774) (lf 3326257)) (node (lf 10404369013426366930962) (lf 56630151028807) (lf 1941739) (lf 3506533)) (node (lf 1026919682161262724) (lf 1941709) (lf 1085498367919587536) (lf 109961363914776))) (node (node (node (lf 4899020805) (lf 12080472116) (lf 4899020805) (lf 4899020805)) (lf 3557187603) (lf 1108003719927611542) (lf 3547567)) (node (node (lf 86321931657349) (lf 139653010145376) (lf 86321931657349) (lf 86321931657349)) (lf 7084401006900703232156) (lf 15504023779) (lf 3309887)) (node (lf 34636696870935) (lf 127007083520135) (lf 139104396091597) (lf 3441009)) (node (lf 3288637449) (lf 14966972615) (lf 2023603) (lf 10469531676)))) (node (node (node (node (lf 873787397950718084) (lf 15033171998) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 132505178595529) (lf 8523833435)) (node (node (lf 95117487743109) (lf 13423370312) (lf 95117487743109) (lf 95117487743109)) (lf 4228177943) (lf 2072781) (lf 3277083)) (node (node (lf 2080563207) (lf 17046683755) (lf 2080563207) (lf 2080563207)) (lf 12953559201) (lf 1612349146650951718) (lf 3293515)) (node (lf 123708011454621) (lf 128106595131529) (lf 110621361574202983892762670) (lf 3359103))) (node (node (node (lf 11074117765) (lf 13423108168) (lf 11074117765) (lf 11074117765)) (lf 3288719375) (lf 8855446076609906966672) (lf 16980484285)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8254890043) (lf 69825364451359) (lf 3457321)) (node (lf 1261025489527685128) (lf 11953832472922519257092) (lf 132506789388489) (lf 3375457)) (node (lf 6778363941) (lf 1925339) (lf 62129856946225) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 7583703085) (lf 52232641470535) (lf 3187075)) (node (node (lf 15944596496403) (lf 14362173526) (lf 15944596496403) (lf 15944596496403)) (lf 106115557187741) (lf 193520556818512) (lf 3473717)) (node (lf 1286173) (lf 56629748359175) (lf 1941613) (lf 3424615)) (node (lf 319495) (lf 5436465223) (lf 1085498367650955440) (lf 126454038577176))) (node (node (node (lf 4899151881) (lf 138550545711156) (lf 4899151881) (lf 4899151881)) (lf 12550840499) (lf 6376087579) (lf 3326221)) (node (node (lf 10537312389) (lf 131956697071716) (lf 10537312389) (lf 10537312389)) (lf 8523341883) (lf 1603340847750594628) (lf 3227973)) (node (lf 86441664369572064459407374) (lf 127008023044231) (lf 139104127590573) (lf 3539313)) (node (lf 162730942431240) (lf 14966972559) (lf 1859795) (lf 123155772080156)))) (node (node (node (node (lf 2483101701) (lf 16107044894) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 123709085556937) (lf 16980599003)) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 170428463366166) (lf 1826911) (lf 3522845)) (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 1597507) (lf 9076870068535266394278) (lf 3244369)) (node (lf 864779649611399312) (lf 1044945627757707400) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 6107586579) (lf 1720444884832075870)) (node (node (lf 7674638256168252833928) (lf 123158724870216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845889723) (lf 105785658228184424664121374) (lf 3195179)) (node (lf 10805780629) (lf 15369576645) (lf 1080992019110461640) (lf 3490145)) (node (lf 55528894275589) (lf 7315529805) (lf 1657386792662171696) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 12886376500) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 1540282755446358038) (lf 3260675)) (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 106115557138605) (lf 1585320401457250336) (lf 3408183)) (node (lf 10478020867438799962132) (lf 98530627489893313900199942) (lf 68727060930637) (lf 3309933)) (node (lf 6912532487) (lf 7449731143) (lf 1007667) (lf 16644243480))) (node (node (node (lf 84122371432581) (lf 13423345736) (lf 84122371432581) (lf 84122371432581)) (lf 33538661720085) (lf 2056411) (lf 3358995)) (node (node (lf 1237015) (lf 15435915366) (lf 1237015) (lf 1237015)) (lf 8523341855) (lf 1603340847750348836) (lf 3227975)) (node (lf 53328528793629) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 3539315)) (node (lf 1433773) (lf 53331750412361) (lf 17114800375) (lf 15771861020))))) (node (node (node (node (node (lf 1335429) (lf 1335326) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 62128917192781) (lf 16577781975)) (node (node (lf 900803497552822404) (lf 1572971) (lf 900803497552822404) (lf 900803497552822404)) (lf 1387141674136010772) (lf 15101288605) (lf 3375385)) (node (node (lf 2080579607) (lf 139653412798566) (lf 2080579607) (lf 2080579607)) (lf 105565935583406) (lf 1062975421309026468) (lf 3424585)) (node (lf 53328528777241) (lf 1477220814650114056) (lf 62129856897071) (lf 3375485))) (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 132505178579089) (lf 2072701)) (node (node (lf 43432789794823) (lf 1925187) (lf 43432789794823) (lf 43432789794823)) (lf 16711688345) (lf 69825498701911) (lf 3522847)) (node (lf 1253401) (lf 1614019) (lf 132506789404901) (lf 3473751)) (node (lf 811043) (lf 1679555) (lf 140203773255855) (lf 12886081552))) (node (node (node (lf 2617434119) (lf 1925155) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 14698602707) (lf 1148555360443678942)) (node (node (lf 10134659219) (lf 131954818023496) (lf 10134659219) (lf 10134659219)) (lf 68723570860061) (lf 140202833862863) (lf 3178801)) (node (lf 50029859659795) (lf 8412634141899923931268) (lf 909419) (lf 3391845)) (node (lf 810742502000967812) (lf 15906513101) (lf 132507192107241) (lf 12886147096))) (node (node (node (lf 1140924421) (lf 123157382692916) (lf 1140924421) (lf 1140924421)) (lf 1466419) (lf 1108007568553951430) (lf 3449251)) (node (node (lf 10268876947) (lf 131956428636256) (lf 10268876947) (lf 10268876947)) (lf 139101174472861) (lf 1859683) (lf 3178813)) (node (lf 10537312397) (lf 113812943986823) (lf 139104396091621) (lf 3342703)) (node (lf 3288653861) (lf 14966989007) (lf 2056439) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 1597470) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 62128917192721) (lf 8523849851)) (node (node (lf 42333143965709) (lf 16913006716) (lf 42333143965709) (lf 42333143965709)) (lf 12685058213) (lf 2072801) (lf 3490073)) (node (node (lf 5838675991) (lf 2031851) (lf 5838675991) (lf 5838675991)) (lf 12953575585) (lf 1612349146651181126) (lf 3195211)) (node (lf 106113677893785) (lf 128107132035271) (lf 69826438291503) (lf 3473789))) (node (node (node (lf 11074084997) (lf 1335363) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 132506252353681) (lf 208915598884924)) (node (node (lf 113261375774854) (lf 2031683) (lf 113261375774854) (lf 113261375774854)) (lf 16644571288) (lf 69825498701855) (lf 3375401)) (node (lf 10330320810210796666888) (lf 1613893) (lf 132506789404873) (lf 3490139)) (node (lf 1859747) (lf 1794255) (lf 9372022478413690945710) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 16107462768) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 1613973) (lf 1148553160883421374)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 68723570745373) (lf 1144037465621479630) (lf 3375413)) (node (lf 10404369013426501148690) (lf 43435608825863) (lf 1958123) (lf 3539301)) (node (lf 1368103) (lf 1679501) (lf 1085498367919587504) (lf 117657945423896))) (node (node (node (lf 1677860873) (lf 15772057652) (lf 1677860873) (lf 1677860873)) (lf 483379) (lf 1108007568553853078) (lf 3383707)) (node (node (lf 10537345173) (lf 126459138850916) (lf 10537345173) (lf 10537345173)) (lf 9298023808194401632412) (lf 8634112179769926238370) (lf 3350935)) (node (lf 52231030431771) (lf 127008023109831) (lf 139104396091565) (lf 3457393)) (node (lf 162730942447652) (lf 16040714439) (lf 2056419) (lf 13087506460)))) (node (node (node (node (lf 1089541) (lf 15301640222) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 114912858284177) (lf 8523833403)) (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 170428463464486) (lf 1679517) (lf 3293467)) (node (node (lf 47830836371463) (lf 17047576702) (lf 47830836371463) (lf 47830836371463)) (lf 106115557105825) (lf 131407277777095) (lf 3342667)) (node (lf 106113677861009) (lf 1044949476249747652) (lf 140203907735783) (lf 3383707))) (node (node (node (lf 11074183301) (lf 14362001443) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 1728595) (lf 139105000063164)) (node (node (lf 7674638247921714299016) (lf 17046683715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228341787) (lf 69825364418639) (lf 3506473)) (node (lf 1261025489527668744) (lf 11953940561512599404548) (lf 136904835899593) (lf 3408225)) (node (lf 3557072901) (lf 1053962173398220994) (lf 62129856716849) (lf 16644177936))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (lf 7583703057) (lf 47834326425623) (lf 3195139)) (node (node (lf 29138736029715) (lf 15772336214) (lf 29138736029715) (lf 29138736029715)) (lf 139101174472891) (lf 1585320401457250336) (lf 3506485)) (node (lf 33537319477275) (lf 56630687948871) (lf 68727060930661) (lf 3457383)) (node (lf 843815) (lf 6376005711) (lf 1085497268139327664) (lf 10201423896))) (node (node (node (lf 79791760533807327459983364) (lf 139650057355316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12148170899) (lf 8255135771) (lf 3211535)) (node (node (lf 12147990677) (lf 16644866148) (lf 12147990677) (lf 12147990677)) (lf 69823216705567) (lf 1603340847750594596) (lf 3293509)) (node (lf 1318945) (lf 7896134315035445444742) (lf 130307497500845) (lf 3359091)) (node (lf 385069) (lf 16040714383) (lf 1859763) (lf 125354795368476)))) (node (node (node (node (lf 4630585349) (lf 2031646) (lf 4630585349) (lf 4630585349)) (lf 11879686285) (lf 132505178579145) (lf 16980598971)) (node (node (lf 918828892453707908) (lf 15301640259) (lf 918828892453707908) (lf 918828892453707908)) (lf 1396149972701069334) (lf 53332690034775) (lf 3359007)) (node (node (lf 118207768879239) (lf 16913465468) (lf 118207768879239) (lf 118207768879239)) (lf 565315) (lf 8781695141208057757862) (lf 3277139)) (node (lf 1335331) (lf 1044949476249747592) (lf 140203907735727) (lf 3539327))) (node (node (node (lf 1543577607) (lf 15301640227) (lf 1543577607) (lf 1543577607)) (lf 7449468943) (lf 12470404365078690807826) (lf 1720444884832075838)) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (lf 12550824091) (lf 123710025195735) (lf 3244331)) (node (lf 720660063086346376) (lf 13490495621) (lf 1117020816129425608) (lf 3514795)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 13577312605488510795824) (lf 10200793112))) (node (node (node (lf 7305658333200028598407) (lf 12080144436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766673) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 29138736029701) (lf 139652339056726) (lf 29138736029701) (lf 29138736029701)) (lf 106115557138589) (lf 193520556703776) (lf 3424567)) (node (lf 10478020867438799962124) (lf 98531217785703672605851654) (lf 68727060930605) (lf 3211631)) (node (lf 127005338427527) (lf 5302181903) (lf 811091) (lf 138548666662936))) (node (node (node (lf 110510650499205) (lf 14362869846) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674136125476) (lf 1794203) (lf 3391763)) (node (node (lf 17044108140563) (lf 15772467302) (lf 17044108140563) (lf 17044108140563)) (lf 69823216607263) (lf 128108474179749) (lf 3293511)) (node (lf 18144022437905) (lf 1646665) (lf 9298226494919463764140) (lf 3252619)) (node (lf 1417379) (lf 62127843434569) (lf 16712130791) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce2492c35108b5 0x24a634589278f02 0x183c320492b89b2 0x83a497c2fd125b) (w 0x1902181c303060a 0x1e2c3a349318bb6 0x19bc39084608e8f 0x24d609a89338d0e)) (q (w 0x12a423049378952 0x181426584669273 0x24f63cb87209277 0x2506230893f8e06) (w 0x1b8c28985e10535 0x1ca4334866b0eae 0xd440eb84610e4e 0x250e3cb86da8cd3))) (q (q (w 0x4c414c89458d0e 0x12bc497494784d2 0x252e3c587889293 0x253e315894d8e6e) (w 0x254e2b0895189b2 0x255603180690001 0x7ec17d81d1052d 0x432c865b0d7e)) (q (w 0x25662c1863e92af 0x256e2f585f10c8d 0x257622e893d0d0d 0xa624afc071026a) (w 0x1b8c4b0c6410bba 0x1ca4333866b0f36 0x178c22e46678e4a 0x2596134829892c7)))) (q (q (q (w 0x181423549678232 0x25ae3cb879492d3 0x17ac237496d8f0e 0x130c1b1846988d2) (w 0x25be19f845088df 0x252c3b5497181f2 0x25d62dd862b12e7 0x24e24bbc0dd0501)) (q (w 0x1e2c34c49398212 0x1cd24bcc7370d33 0x25f63ca897b8f2e 0x1dde33787770bc9) (w 0x1c9a369c7810da5 0x1b3a4bfc7570ee2 0x25ec39049819286 0x1cf24c1c45b0e43))) (q (q (w 0x261626d873d8e7e 0x11de23b82b9029d 0x261e33286d10505 0x18f24c4c36908d9) (w 0x263622d898b8bb6 0xa5a4c7c61b0c6d 0x180446f49918db6 0x1e5c3b449938bfa)) (q (w 0x265e2f98636932b 0x1c52335c66b0d35 0x7ec1d186c30e66 0x266607580148d37) (w 0xf861ef83e11319 0x1b160fd86630d89 0xe7a4c6c5e109f1 0x1b421e1c39d0786))))) (q (q (q (q (w 0x22c400a499b8f16 0x1cfc36b48b190a6 0x267e3cb8750933b 0x185432049a18e8a) (w 0x26964d085129347 0x1e52361c6c303f5 0x26562e18795932a 0xf2c2e649a78c86)) (q (w 0x11ec1e483b69353 0x11724d5c4e507da 0x203c00a49ad9262 0x1b6c14d480f900e) (w 0x26c636789af8cde 0xa04369c6d30f19 0x26ce06e82cd0c5e 0x18ba4dac7810f19))) (q (q (w 0x3e44cc49b78da6 0x26e60c484da9333 0x1ac24ddc44108d5 0x1caa4dec6d10f16) (w 0x1cae37284630cda 0x9fa4dfc33d0a09 0x1efa4dbc2cd136e 0x1e0439249c18952)) (q (w 0x270e22d879b0e4b 0x1c1a4e2c2a30f8d 0x271e39c87078f02 0x191a4e4c4dd0712) (w 0x1e0436f49cb8c36 0xa5c4e6c79b0dbf 0x25243df49cf8c82 0x274e03987a093a3)))) (q (q (q (w 0x435f877f0cb1 0x1414113857c93ab 0xbac10749d78a02 0x1db43c086b293b3) (w 0xb6e16d89d893b7 0x18ba4a7c94f09a9 0x18ba4ecc6650f12 0x277e26f89dd929a)) (q (w 0x275a4bdc97b0db5 0x9a413f49e1868a 0x27962ec84f693c7 0x14024f3c4a708b5) (w 0x9a414b45738ae6 0x27ae0dc84f893d3 0x19824f6c97d0c81 0x9dc06846618cc6))) (q (q (w 0x1e7439e84d48cc7 0x27c64a484af13df 0x1b8c394c73f0e51 0x27d60dc81ee93e7) (w 0x12bc4e7c2fd139d 0x253426f49f78c1e 0x260e4c184d893f3 0x137a4fdc2c10635)) (q (w 0x277426c49fd8812 0x175411085cc93bb 0x28064f9846093ff 0x1464501c5ff0c15) (w 0x17344ff857e8a33 0x90612081e0940b 0x1182503c623041d 0x27cc14d4a09821e)))))) (q (q (q (q (q (w 0x28360c0880a9417 0x202c49bc109126d 0x252c3444a0f941a 0x1c2e39f870a9423) (w 0x19b43484a138d6e 0x250ac1370d23 0x264250bc65b0cb2 0x24ac09b466f8cde)) (q (w 0x17541e3857e9323 0x1bc09a457f8b9e 0x286e03a83869433 0x18aa50ec6c50ecd) (w 0x249c3594a1f877e 0x1ae633686b88d67 0xa5c493c66d0dc9 0x288e20483889443))) (q (q (w 0x19b436c4a2580ea 0x27564ea81fa8cdb 0xe0a513c9c709bd 0x1afc0fd4a298812) (w 0x28ae2f082968d7f 0xe8a516c5db0c55 0xb4c10747118e22 0xba416c820e85a7)) (q (w 0xba63b8876e85b3 0x137c2e2876f8e76 0x10245138a22945f 0x1b443c586889463) (w 0xa3c11181c89467 0x28d63a386b0851f 0x1a34384c7710e11 0x33e0678278946f)))) (q (q (q (w 0x204251cca37026d 0x24a426f4a3b8302 0x255251fc137147b 0xa7232cc65b0cb2) (w 0x61c3f5465b820e 0x29064a2813492ab 0x194e32a86530001 0x1ad232ac2fd0cb5)) (q (w 0x290e34686b58ee2 0x117a522c18709b1 0x43c1348a479416 0x281e2a98a069493) (w 0x1a2a49bc181126d 0x186c324468b8f02 0x9060d582409497 0x4dc526ca330505))) (q (q (w 0x2946134829a949f 0x117a529c3450a09 0x1d409a4a558bc6 0x296606f813694af) (w 0x26ba52dc1b903e1 0x18405d4a5d820e 0xa042ee862e94bf 0x1994368878914c3)) (q (w 0x1a3c4ce82808ccb 0x118439084dc8da3 0x267651b81348f13 0x296a531c1091021) (w 0x12a44044a6580ea 0x285650a874094cf 0x2982534c4d901a6 0x2172530c7910dae))))) (q (q (q (q (w 0x1c0a535c2a5054e 0x1f405a4a6d8f2e 0x29c63cb86ae94df 0x46440546db8db6) (w 0x29d6153888e94e7 0x202a53bc5570c55 0xb2c3164a79854e 0xa9c4484a7b8abe)) (q (w 0x29fe39084d494fb 0xb4a540c2cd0fd5 0x1e542de42d385ba 0x260414047958c7a) (w 0x14141e585029507 0x2a1e4ed81f2950b 0x1142544c6b903dd 0x178427b4a8b8882))) (q (q (w 0x1d24547c283151b 0x1e3437887810db2 0xf1c2e746d98f26 0x290c09b4a918baa) (w 0x2a5603a81f29527 0x117c54bc5df0a1d 0x4be069812e9533 0x1a6a54dc5830c79)) (q (w 0x18f254ec143028a 0x1e043cd4995932a 0x14a42768520953f 0x26d43a44aa18bfe) (w 0x2a8e2618466936b 0x2a9622384bf08cd 0x11b2553c44908d9 0x1bc3d64aa98882)))) (q (q (q (w 0x244c1694aab80ea 0xb8c1074aad85c2 0xfbc2d642d585aa 0x16342c7869a955f) (w 0x266619489989563 0x1d542de87810ed9 0xbec258869a9567 0xf5c1de855f05ea)) (q (w 0x170c2de863f0c7a 0x1e5c3c087690f36 0x75c28a87510eaa 0x170a1ebc5830c1e) (w 0x2acc2884ab58ed2 0x2ade25d892e9567 0x1c9c14f85e308c5 0x177414f4ab98dc2))) (q (q (w 0x1dc43cd86e10c8a 0x2aee3aa87570f02 0x2ae255ec5d90a1d 0x2ae617e81190976) (w 0x1bc42f086e5053d 0x2adc55d879f0a22 0xa7e17e81190976 0x13da372c7810e91)) (q (w 0x158c0da8631136a 0x231429c890a8e93 0x2afe2aa86369577 0x265254fca9f0ea9) (w 0x1dc43ab49958c1e 0x1d2616787488eaf 0x2b0620c84c309c9 0x2752538ca710ea1))))))) (q (q (q (q (q (q (w 0x50c0a080a3014a 0x2960bd817102e6 0x1492561c5570c59 0x1dc43a54ac58692) (w 0x91c02c81e08e97 0x2b262b38636958f 0x2b2e46c8351118d 0x1142566c0530a41)) (q (w 0x25cc2e24acf81e6 0x17bc3244ad18c56 0x2b56301852515a7 0x256bc40d0715) (w 0x23454e46618cc2 0x2b660bd815d02c2 0x2b4256dc6030a39 0x8842834ad18c1e))) (q (q (w 0x2b7e039838a95bb 0x2b8648e82570f75 0x192214fc583053d 0x13a42884ae38b02) (w 0x2b9e1b6839e95cb 0x144a574c5830b79 0x1f6a575c35109d2 0x1922576c7a104ae)) (q (w 0x95c48d4aef940e 0x14bc1cf47b98f72 0x2c0914af18852 0x29b41c34123824a) (w 0x2a7c32141258ea2 0x1d563c087548ea3 0xb5e17282d7041d 0x146a3c0c4bb1011)))) (q (q (q (w 0x2241164a6d89da 0x222a044c5550362 0x2bd63d38af384ae 0x2bc2353c6f10d4d) (w 0x167c5034af186da 0x192a57bc64f0c96 0x1774306829905e2 0x2bee2f7850695f3)) (q (w 0x193632685e70c9d 0x792327c1ab158d 0x6ac0f141e58356 0x9e60d6827883c7) (w 0x16ba312c5530c49 0x153c2d445af8a9e 0xdf6194837c8b53 0xde22d5c54f0b55))) (q (q (w 0xcb427743798652 0xdde194837689df 0x7821a3c327068d 0xca41bd41e18356) (w 0x16b62a785ac86f7 0x15ea2bcc54d0af1 0x15342be457b8a9a 0x72e0d481ca8afb)) (q (w 0x7320e3c1a9038d 0x6a40e441cd8352 0xa3e0d4828e8393 0x33a563c6010c15) (w 0x153c55740cf857e 0x15962a28564857f 0xcda21fc323087d 0xc841ae4337863e))))) (q (q (q (q (w 0xd86190836086bb 0x164a1afc32106bd 0xc7c19a45938a8e 0x16562a38594866b) (w 0x13aa2c8c5470b21 0x6840df44eb8a92 0x26ae19389aa837f 0x2ac21f0c4b707c1)) (q (w 0x6844ab4aaf8a8e 0x197e32f800092af 0x232bc6570001 0x19c402640018cba) (w 0x197633e80c4809b 0x312338c67f0189 0x1aec0fd40c58d02 0x19fe35e81fa8cfb))) (q (q (w 0xe8a0fdc6c103f5 0x1c4c1d146818e1e 0x1af638a83a28d77 0xf021d1c7170745) (w 0x1c6c1f143c18e32 0x10fe38f843e87c7 0x11e2360c72d08f1 0x1d0c27544798e5e)) (q (w 0x1c3e3bc85e489d7 0x1792389c77d0bc9 0x1e5c34f45e58ef6 0x19763cb865c8d3f) (w 0x19c21f1c79707c5 0x1e2c1e046718f16 0x1b063c586c08783 0x19ea387c78b0e1d)))) (q (q (q (w 0x1cfc347467b8ee2 0x1a9639f86a48d1f 0x312026c73f0099 0x1cfc23c40c58e7e) (w 0x1a76378869c88f3 0x195a33ec7830cf9 0x1e1433f46578f0a 0x1a063c286808cff)) (q (w 0x1bf2378c77f0de9 0x1d8c00046f58efe 0x7ee3b181fa8003 0x19e235dc7630d75) (w 0x1ccc34b46798e66 0x1bde39986f68d2f 0x197a37ec7330dfd 0x1ccc35e465f8e66))) (q (q (w 0x19d637786748d7b 0x52366c6ef0d99 0xcac00a43ad875a 0xc9e19380148657) (w 0x52377c82d0029 0xc7400a46ff9152 0xca61948014863b 0x52196c32d0029)) (q (w 0xecc00a43a7874e 0x1c5645080148767 0x5238bc8950029 0x22d400a471990f6) (w 0x1c7e45c80148e37 0x52396c8ad0029 0x229400a472f9132 0x1cfe3e580148e67)))))) (q (q (q (q (q (w 0x523a1c89d0029 0x1eac00a476390c2 0x563f780148ee3 0xeda009c013076d) (w 0x241db47799062 0x3e00783b68013 0x13ba1dbc84b0ef1 0x6b406744ef835e)) (q (w 0x67e0cf86ee819f 0xc72377c8490dfd 0x6bc196431d905e 0x13ae0d384ea865b) (w 0x1c5a37fc8410e29 0x20ac38c4715906a 0x1c6642b871a8e2f 0x1cb238dc85b0e3d))) (q (q (w 0x20e4397471f909e 0x1cbe42287328e5b 0x1d0a399c7c30e7d 0x209c3b1473f907a) (w 0x1d8e3d187708e87 0x2a3a00ac7e70029 0x6e427e47718372 0x6e44c6827e8ef3)) (q (w 0x1df603d8af08ef7 0x6dc136826b13a9 0xe823bfc2870502 0x1e0e2148535067a) (w 0x1dee4cd87470ef5 0x2400780131161 0x2a3413f4785921e 0x1e3433686e50f17)))) (q (q (q (w 0x6e42ab862d0f26 0x1e7c49382988f2f 0x1304263800e8f47 0x1e644a5862a8f57) (w 0x1f2e2ab860f156e 0x11423f7c2fd12cd 0xd44435482d865e 0xd4c50b483190c6)) (q (w 0x212e22e84610876 0x2186438858310d5 0x259a43dc1410cb9 0x13da44ac2691506) (w 0x176444cc6d50e96 0x155c0dc879704fe 0x2286083881e913b 0x1e5e3cb85dd1139))) (q (q (w 0x232244ec0fd08d9 0x22961a48369144a 0x252c27b85d90c55 0x10241c548a98e8e) (w 0x22d6513838a915b 0x83a45cc61b0c95 0x285a12dc25f04b6 0x75c2884a278202)) (q (w 0x1b0a547c4e90b06 0xa5417a81ef036a 0x12844d14ab185f6 0x100420383a2956f) (w 0x12ac2ac83a295e3 0x2adc57884dd0b8a 0x404330865f1562 0x4dc098806900c6))))) (q (q (q (q (w 0x128430a863c9563 0x1b1257ec5b715e2 0x16dc578863f0c2e 0x36c09b4aff956e) (w 0x2c0e0eb8ae49603 0x2c1609a829503e5 0x2c1e2c0849d0c8d 0x18ee2e1863b09b9)) (q (w 0x2c260d181a103dd 0x22c2585c6910ee9 0x1a445824b0d80f2 0x42c3304b058d72) (w 0x1a40318660961f 0x9bc08082989623 0x7540e886c50cc2 0x7d40f981bb036a))) (q (q (w 0x40413882989627 0x2c545888b12962b 0x2c5625084d89627 0x15ea58bc6051171) (w 0x13243c24b19879a 0x292c58b83f31637 0x6c41494b178c0a 0x43424b1d81a6)) (q (w 0x198458a8af08d0b 0x18c0348ab101aa 0x2c860838134963f 0x4c2591c2fd1015) (w 0x1afa592c10101aa 0x144a32ccb050cb2 0x12bc3214b2783ae 0xd9c1cc4b2985fa)))) (q (q (q (w 0x2cb624c88009657 0x1ae45894b2f830e 0x42c50b4b31924e 0x2c7c06d81351667) (w 0x1b8c3478b251562 0x101c20087111626 0x2c545788b310f3e 0x127407e89609563)) (q (w 0xda4589c46708da 0x250c54789030c0e 0x1d6c3cf8ab10d5e 0x102446488511662) (w 0x22bc4868b1515e2 0x2c7e17e881e9563 0x2c4a558c4411562 0x240c3038369163e))) (q (q (w 0x249c4cf896b151e 0x2c4e22087410e6a 0x1a445828b251621 0x2ac457887751662) (w 0x10244648b13162a 0x2ac6457890d10a2 0x1c34452c8a508cd 0x18ec1d1849d1662)) (q (w 0x24344288b1509ba 0x17142ac8441115e 0x240c303858911ee 0x196231dc5c30b06) (w 0x2cc41d1465985ea 0x25ac5928659156e 0x18ec3a087350d22 0x156c2ac858b0b12)))))))) (q (q (q (q (q (q (q (w 0x243442885c50b86 0x229231dc8f7115e 0x1374481849d0c0e 0x267c383873d151e) (w 0x18ec3b4876d0ee6 0x110459788f71562 0x2c5a31dc921165a 0x24ea32cc98f079a)) (q (w 0x12243c248a586c6 0x2c164c783cd1563 0x2294558c4951561 0x228409a4b118882) (w 0x137a589c6911143 0x1d42048b130e82 0x2cbc31d8b111192 0x35432f463b91b6))) (q (q (w 0x2c5e2c1850e9623 0x4c38b4b3189d2 0xa5a59ac009001e 0x75414d4b378bba) (w 0x24007871a9673 0x1fc05e4b3b922e 0x61c3f140938126 0xbdc3204b3d8302)) (q (w 0x69c27b883e85ef 0x42c5134b3f8342 0x2bfc17a86c4944f 0x41c14c4afd95fa) (w 0x4d406d8b0e95ff 0xa5c0f58137164a 0x249c348826f05ea 0x2bf4578879f0d8a)))) (q (q (q (w 0x207a57ec25504a6 0x2bf426e8b0f895e 0x22bc4868851162a 0x19540f5813495fb) (w 0x249c348881f020e 0x258257ecafd0e82 0x1d0439a892712d6 0x20045978afc92c3)) (q (w 0x2e257ec63b0932 0x272c1f483f7061e 0x12542bd84cb0456 0x18144c78659160a) (w 0x1edc1708afd1242 0x94412b88db111a 0x13d231dc5b10c76 0xc9444f88b30aae))) (q (q (w 0x6043f14afd863e 0xb4637382d0964b 0x2bc2373c2b50cfa 0x137c30882b50d8a) (w 0x1baa597c6330c56 0x7ee158830103f6 0x1b9a375c1811041 0x1b9e319862b0a96)) (q (w 0x18aa5a0c2f10635 0x2cbe5978b438a96 0x137a5a2c181102d 0x18ba597cb2f0b72) (w 0x2d261638b478c26 0x1b9a5a5c6050ca1 0x207a597cb2f030e 0x2c3c4904b4d8302))))) (q (q (q (q (w 0x27f426c88c9114a 0x122c24b873d0f0a 0x9ec40086e70f22 0x94c47b855710a2) (w 0x1142373c44104aa 0x84048479181a6 0x1b14163815f02ba 0x128c54e8af10cea)) (q (w 0x1004203869d103e 0x2cbc26c84df0f26 0x22bc486885104f6 0x95412982570aae) (w 0x4d406a8b328043 0x7b40dd86bf026e 0x1a444a588a91692 0x1b9c01087410e6e))) (q (q (w 0x236c457890d10a2 0x18ec48f88f70aae 0x865a6825504a6 0x13d20afc60708cd) (w 0x22c427480eb105a 0x25c41b4836b1206 0x181449046e78882 0x127440f8467095e)) (q (w 0x4b2416c8db0882 0x11441cc80d300c2 0x132407e87850672 0x1814452846708da) (w 0x125c3c24b2f9242 0x2cce22088a50916 0x2aca5a7c409145d 0x2ace2ec858703a6)))) (q (q (q (w 0x1cf4373882d09b5 0x17143b587730e8e 0x3ac586482d91b6 0x1e1419c84510732) (w 0x240c1b484670992 0x2bc43db86c51566 0x243442883fb081e 0x22943028971115e)) (q (w 0x2004167882d0882 0x183c15a89211666 0x236c319862b0c22 0x252440f42b58aae) (w 0x17141fd8b2f105b 0x25ac37282e90dce 0x1e1c3c6878f0d22 0x2d3c46482b50f26))) (q (q (w 0x155c46d8441169a 0x8431d891f11ee 0x8cc11b863e8043 0x18ee2c085d2856b) (w 0x1b1e12c867d0d8d 0x1b9e303836908cd 0x2ace19a86610df1 0x26ea586c31f004e)) (q (w 0xc7c50d4b2f81fa 0x152427b4a1b8642 0x2cce08388208a93 0x1b3612c86cd0745) (w 0x2d3e11982310539 0x2d0a5a8c233052d 0x6840f84b438a8a 0x8543194b538346)))))) (q (q (q (q (q (w 0x2d5e2cb85d296ab 0x144a072c68501c9 0x8c457240498092 0x11c0244685846e) (w 0x1261dd8334808f 0x17525acc2f1052d 0x13a427a4b5b8b2e 0x2d7e03a81f096bb)) (q (w 0x18f25b0c2e1131d 0x5ca2a5c54b0a8e 0x2c0a11ac233046a 0x146a5b1c64d0b02) (w 0x1d41c44b6586d2 0x15262a2854896cf 0x18b62b182150c59 0xc9a5b4c3fd0711))) (q (q (w 0x102c1c54b6b8072 0x18b64f2862c96db 0x7c24f2c56f0395 0x3c37f4025804a) (w 0x2d525b7c0090026 0x1a40fa4b55842e 0x11044c44b718376 0x2dd6347813096e7)) (q (w 0x7ca5bbc0f90e31 0x2ab25bcc68d0d6a 0x148a556c2e110ae 0x2daa5bdc6050b2e) (w 0x12742344b6b8352 0x2cd64448b3496fb 0x2df607e834916f9 0x18fa5bfc7610b21)))) (q (q (q (w 0x41c14d4b818c2e 0x11441e4849a9707 0xbac2b7898e970b 0x2e1e009832885d7) (w 0x159635e875d0ac9 0x1cb23aec9290269 0x235c0098009001e 0x2e2e0c088129713)) (q (w 0x2e3626e89c70715 0x165c23885f50a35 0x1942238c52f06d2 0x11c428d864f0bde) (w 0xda4303859716f6 0x193e33b80a888e3 0x1b3233bc127055d 0x2d3c26f840b0806))) (q (q (w 0x252c4a1873916aa 0x4d434486870d16 0x207c08384a3095a 0x232403a88af121a) (w 0x2d3e1818af68d9b 0xfec2aa8b571205 0x7cc26f862b03ae 0x250c35a873915f2)) (q (w 0x1a1c346868b1296 0x7ca57cc1350d12 0x75c5818b5594e2 0x2d5e2c085971206) (w 0x1b3440f810715f1 0x2d3c13088c900ea 0x248446d8605093a 0x246433b8853121e))))) (q (q (q (q (w 0xbac48f46cd8042 0x214c24e8b4f0d9a 0x248446d8605121e 0x1b3601089190cee) (w 0x2be634687090715 0x2dee27b85d90c61 0x18b610b82130c59 0x1a025c7c94b0e8e)) (q (w 0xbcc36481710292 0x100c5c786c704b2 0x8d426b840b07fa 0x1a1c345869f0e72) (w 0x207c08381350d12 0x23dc457890d10a2 0x2bba0a4c8c900ea 0x8d6130825d0606))) (q (q (w 0x18843c2836f0a49 0x2d3c32385710bde 0x1b26302890f10a6 0x132426583cd0f09) (w 0xfec48185d30d92 0x7cc26b81cf03ae 0x1a3434586b50e72 0x243c3028b57046a)) (q (w 0x23dc0a488a110a6 0x52648c88c900ea 0xb8417583030cb1 0x24843668149123e) (w 0x246446d890f10a6 0x7c20a4c6770042 0x13a40eb84f9146a 0x1966587814885d7)))) (q (q (q (w 0x1d02345c1d703e1 0x1b2603a84d71626 0x191433c87650b21 0x75c0e885dd0152) (w 0x5cc32a82990086 0x1a1c34f894312d6 0x10e17e8107026a 0x1b2420583fd103e)) (q (w 0x232403a81490cb2 0x14bc23840a98042 0x2c0c2aa863a8293 0x18841dc878488e3) (w 0x1934325869b0b3a 0x214417882f305f2 0x2f231dc8af121a 0x19342e9822b061e))) (q (q (w 0x1b843ab8b030b02 0x12b431d829d0cb3 0x10b440f81070946 0x844030806f0f6e) (w 0x243c24e8b4f04c2 0x19e60eb891910a6 0x18ec34fca410539 0x207c08384a3095a)) (q (w 0x18145a782110cf2 0x240c0eb8853121e 0x246424e89210292 0x8447b8b0f11b6) (w 0x144a31dc0a90cee 0x75c2748b0307ba 0x9c417c89d48cf3 0x41c5c1829d04de))))))) (q (q (q (q (q (q (w 0x1edc21686590d93 0x184034806300de 0x844457890d10a2 0x243c5a781d704c2) (w 0x2c7232cc91910a6 0x2e0c09681f104ce 0x41c49386910d72 0x1934178869e8d9b)) (q (w 0x1b343ad8b030b02 0x2d3c16e81070cb2 0x75c429890f0c0a 0x207c48c81491206) (w 0x14bc2cb8a908293 0x7bc10b84f685bb 0x1ae43a386c9036a 0x19663ad8753124e))) (q (q (w 0x18440a384790bc9 0x1a0448f8271087a 0x174c37d856d0cae 0x144c33c858106ba) (w 0x243442886591606 0x75c27483b9115e 0x99416e8903028f 0x1a4031806f0f6e)) (q (w 0xb7223cc41f06fe 0x13216ec597046a 0x6ec0a380a706b2 0x1ae40f981f104a2) (w 0x41c33c875b0eb2 0x6d450e40a783ae 0x7c413782f90b26 0x1ad45c1829d1606)))) (q (q (q (w 0x1a1c3468943133e 0x29c0a3c1d7020e 0x11e416e8903026a 0x207c3c28107083e) (w 0x18140a484c90996 0x243442888531242 0x246446d88f7121e 0x2a41bf86770042)) (q (w 0x25ac41640a78c76 0xd6622086e68293 0x252c4cf84710c55 0x183c26c87370e6a) (w 0x18dc4f2829288e3 0xe642f385ed089e 0x12243c2836308ce 0x11c448f82e1092a))) (q (q (w 0x11044b883591206 0x10b4132806111ee 0x11e648c806f0f6e 0x17962ea85810c79) (w 0x240c39a852f12d6 0x11c6307847109b2 0x11e232cc7530a25 0x19dc05388db0c76)) (q (w 0x11a223cc0a90042 0x4d428980fd0692 0x1d0439a8691133e 0x4d44a286548d93) (w 0x75c36484d88d9b 0xd661ac890309d2 0x236a364c1070d99 0x2a447b847906b2))))) (q (q (q (q (w 0x15bc04f43598c76 0xfcc1fa85d3016e 0x125424c8489099e 0x11044b88471123e) (w 0x99431c88db09a2 0x18ec1ac88f7085a 0x1edc33b8061014e 0x2a4010891900de)) (q (w 0x17742c0864486b3 0x25ac0e782990a46 0x1a1c17e86c91286 0x11b407e8135103e) (w 0x11c61b486070882 0x11e620a841f0f09 0x207a238c52f08e1 0x240c33bc1d70d92))) (q (q (w 0x2a431d835908e2 0x29c46d80211232 0x29e4e689488043 0x2d3401040a98caa) (w 0x11441e483468043 0x11c600280eb06b3 0x48230fc61f0c6d 0x11ac233805b08e2)) (q (w 0x49c31dc6010882 0x1d443e46cd8042 0x119c02d81208dcf 0x183c4ee46fb88d6) (w 0x1142416c4af0ecb 0x3c5b548a194d2 0x2876004834693cb 0x1472520c4510792)))) (q (q (q (w 0x14b42cb86470bde 0x191c2f7851a94d3 0x14b453485970a32 0x2bbe493875a94d3) (w 0x2c4e25584a10d79 0x2c7625584a10e21 0x13e2337c66f0d5d 0x6840d38b53146a)) (q (w 0x245c0098b3a96a7 0x228622088a09677 0x51a44ec3491139 0x1a1c442899f0cf2) (w 0x41c56381350a5a 0x221c41485b11016 0xff4021880a828f 0x22841978b8d0816))) (q (q (w 0x220c0a3887d093a 0x1b3437385b10042 0x75c5aa85128087 0x1a3c096414789d2) (w 0x4d25abc6e316ab 0x2dae0f98a439486 0x2286450832f1719 0x17125c7c5950b79)) (q (w 0x10c4454b918aae 0x102424e88a08087 0x1b9c43e86cd0086 0x1b361f284308087) (w 0x83e130825d041d 0x153c2a98647122d 0x228652e86868dcf 0x4dc52ec92909b9)))))) (q (q (q (q (q (w 0x8415180429727 0x3dc07c80148087 0x2e5e307894e972b 0x84506c2a31419) (w 0xdac5c340438086 0x3c1934b8786c6 0x4c007871e9733 0x75c32c4b9b9216)) (q (w 0x2e763b784da8cb3 0x11044b84b9f8b8a 0x2e560758b949743 0x148428d824903c1) (w 0xe7c1e184349747 0x51e12b8146974b 0x2e965d283e7073d 0xe5a277c55109dd))) (q (q (w 0x1142018c39f0062 0x103c5cf4ba781d6 0x11442a68b989753 0x9dc144828d131e) (w 0x12542fd8489035a 0x182c29884ef0c36 0x3ac03c87168513 0xce421084510732)) (q (w 0x2e8423384c9166a 0xca219cc441114a 0x11041b5838d174e 0x2bcc5d44b999742) (w 0x119c19c849d0f4e 0x223c44585571732 0x14e422088831056 0x2e8445282890c02)))) (q (q (q (w 0xa26300860b0882 0x263a19cc24b0b55 0xa240104af3879a 0xb0455f42898086) (w 0x249c32a880a9733 0x22140eb8a8f0eb6 0x2ea644188911116 0x2ea25d5caef0539)) (q (w 0x182c29c85310512 0x10e01080430c02 0x13dc57281e70b79 0x1124195428985d2) (w 0x13644be863c9753 0x84151804292fb 0x182a021c021141a 0x113c1494a0d8bfa))) (q (q (w 0x10e021887e975b 0x7c25d7c1071025 0xa8c0214bb18db6 0x1c45b640218042) (w 0x2db62b084f48087 0xd725d9c34908cd 0x1d7c2c9404b8096 0xc7c1c1889286bb)) (q (w 0x12b426e4bb58642 0x2ede22085fa895b 0x146a5dcc4c908cd 0x14425ddc5970a5e) (w 0x146428e4bbd8b02 0x17f45dfc51b0a33 0x2f0e1f783789783 0x241944bc58a2e))))) (q (q (q (q (w 0x11442468485018e 0x11941bb4bc780b6 0x2542232c05b07da 0xac04f4bc9830e) (w 0x1392015c0b90176 0x183c4ba4bcb8826 0x183c3ca4bcd8b06 0x59c04f47958b06)) (q (w 0x2ec10f8033079e 0xfb41be4033816a 0x180c2cb8234813f 0x87e5e28646816b) (w 0x2b325e7c05306f1 0x253426d4acd80a2 0x2f4e2ed845c97a3 0x1c8626c872108b9))) (q (q (w 0x2f561f785170b55 0xcaa5ebc40f0b89 0xfb41bc4bd980f6 0x11245edc46d08d6) (w 0x160c3214bdd8c02 0x2f862ed872097bf 0x27e43194be393ba 0x14a4276850093f3)) (q (w 0x11825f3c55517cb 0x27b426c4be986a2 0x14a42768bbe93db 0xf841f14beb8bfe) (w 0x25ac49e85890696 0xf8e4bf850e87c3 0x22e25f6c97f0a25 0x267c54c4bef8bfa)))) (q (q (q (w 0x2a7c31f4a99927a 0x2fce27484f697e3 0x2fd624f84390e41 0x117a5fbc42909c9) (w 0x13b42fd4bf9821e 0x2ff606e813097f7 0x1c825ffc58117d5 0x300608c84a902fa)) (q (w 0x28a618f83211451 0x180c2d083650a35 0x180c2cb86469807 0x301e263864c980b) (w 0x2418e4c098b3a 0x303620c8c0b8026 0x27aa607c60708d9 0x71a608c325063e))) (q (q (w 0x181c4c44c13844e 0xc941908b269313 0x30362118c0c982b 0xe7260bc33d08a1) (w 0xb9431b4c1986d2 0x228a60dc5750c36 0x2a243a74b17962e 0x307620d84e49513)) (q (w 0xa0c60fc66d0e9d 0x11ac1f6846c9843 0x3096300846a9847 0x2bfa613c5391419) (w 0x14c45014aff84d2 0x30ae1e484509853 0x217c616c2a310f1 0x30c61538878985f))))))))) (q (q (q (q (q (q (q (q (w 0x30ce36a874b09f1 0x286a61acc151145 0xc845fc87270e12 0xdbc49d4a1b8646) (w 0x30e62658c24986f 0x303261dcc310f91 0x14b43054c0d914e 0x280a61fc5ff187b)) (q (w 0xbf457f4c418a52 0x30440dc8c209887 0x311622084669843 0x311e233805b08d5) (w 0x311a1b8c37108d1 0x1b8a624c6010882 0x111c0074c4b8d4a 0xf0c236846907ce))) (q (q (w 0x14402c8601073e 0x16602c846c80a3 0x71a0a9c47f02a5 0x24fc5fc43c38aee) (w 0xa943e48075070e 0x11fe18f83230642 0x192a038c0710269 0x17f419cc6470672)) (q (w 0x1f240eb8a48927f 0xc8415182a710be 0x2fe2524c8790646 0xa02626c3230642) (w 0x78c02f4c4f84d2 0x314e2e5831a98a3 0xe7262ac18109b1 0x17c46234c5786da)))) (q (q (q (w 0x312c14c4c598bce 0x3c6064c4b82e2 0x302e0078c0a981b 0x303230fc5670c3d) (w 0x302a606c419114e 0x90c2e948a7914e 0xdc608f83708487 0x305a605c22b0af9)) (q (w 0x18409f4c5b888a 0x12fc26188a698bb 0xf9c1f4864c98bf 0x1104261815e98c3) (w 0x1c3c36e415f86de 0x46439587ee98c7 0x1fbe04083988e57 0x30d2632c19909c9))) (q (q (w 0x6541544c678a5a 0x37461d41918322 0x9a461084910fda 0x14a444f8c2d10be) (w 0x267c4578c151146 0x17fc58b88b69843 0x182c19283210bfa 0x2c5e457899f1842)) (q (w 0x143a610ca03115d 0x308445183250642 0xa9c08787c89877 0x249c0eb88790536) (w 0x225c1348c3b0eb6 0x160c457860b0c02 0x22bc6178c211146 0x30842fe88b69843))))) (q (q (q (q (w 0x30ee4578c218c16 0xa9c3e48b831019 0x30543ad892710f2 0x30b442f826903ae) (w 0x317c31d4c69915e 0x217c23f82a5112e 0x14a4449889f13d6 0x30ec63488a30a62)) (q (w 0xc9418f8b170e8a 0x203223fc48d115e 0x130431dc8b70e56 0x1cae24e83230642) (w 0x1cac45384c70c75 0x225c24e83230642 0x2d5a31dcc2f18be 0x3740378b83020e))) (q (q (w 0x66c3f687a9101a 0x5dc154819103ae 0x30c43e4885f04d2 0x18ec2728c2d115e) (w 0x11fc4558c3f1146 0x15f20c8c8af091a 0x111c62342298452 0x228c5508afc88ff)) (q (w 0x267c0f98c15039e 0x1c1438186b90e8e 0x95c03983850e1a 0xf9445588930f52) (w 0x229c60684130836 0x189c1fd831f0642 0xe164578191090a 0xe161c2848f1165)))) (q (q (q (w 0x1d6431dc70b1769 0x6441e283848e57 0x644514889a8323 0x14c461a43858e12) (w 0xe163ab83851126 0xa943e48c4d0041 0x217c3d4c1911136 0x30543a987471822)) (q (w 0x14c429b88a3113e 0x1ea23f6c3850e4e 0x30521c2c3850e4e 0x14a4451872b8e56) (w 0x1fb44498409070a 0x1caa1c2c1911136 0x226c3f688930812 0x18ec3a6472b8322))) (q (q (w 0x228c294889f13d6 0xc7c1c2885f0e56 0x1fb44498409064a 0x225a0c8c1911136) (w 0x6446104385958e 0x18ee22489888323 0x18045d180510a41 0xa62028c53106d2)) (q (w 0x13b4028472b81fa 0x1ea629c8ac68e9b 0x228a3f6c1911156 0x14e43058a490bfe) (w 0x64445587ed112e 0x30c450d87c88fdb 0xe161c287ed1126 0x1d41c2812518cd)))))) (q (q (q (q (q (w 0x644455831f0642 0x1fb44498c310f92 0x64620a85d4824b 0x22ba1c2c26912ed) (w 0x127426e4125824a 0x1fb619e83968f93 0x226e1b184150a6a 0x11a403d83e70731)) (q (w 0x12a426c489f823e 0x22ce1bc8466914f 0x140250dc44708d5 0x304c2804a298bea) (w 0x2bf62fa8a498a0a 0x316a58bc4290741 0x13143234bb581ce 0x89611281c6981b))) (q (q (w 0xa6a608c07f0731 0xdd45d44c1392c6 0x2ea6303846908d6 0xe841f7805306f9) (w 0x180c28d4c15872e 0x2dce3038b729843 0x30b62cb86030a45 0x30be17a82fb0d35)) (q (w 0x88c618c039038d 0x25f2111c5030a02 0x4c3994c358c1e 0x30ee3ec8009001e) (w 0x198e22280eb0cc5 0x3136209841d001d 0x250c08789630531 0x12643ff4c5f927a)))) (q (q (q (w 0x245cd4c6781ba 0xa3413c4b9b9216 0x5e45fe428d8192 0x18142238bb898d3) (w 0x183c166862e888f 0x31ae165862e9773 0x197c59cc11b1671 0x8643194c6d8d86)) (q (w 0x9341fb85aa8433 0xb2c10c827e849b 0xd7a10cc94b1336 0x284c1c54c6f87aa) (w 0x1d41a8893698e3 0x2cfc4da862a98e7 0x2d7a63ac83f0aae 0x21625afc1a10346))) (q (q (w 0x262c22e4c778c1e 0x31e627c883e9317 0x67a63dc06f026d 0x67e004800f0026) (w 0x20a263ec10f0535 0x17ac60b4c7f8546 0x110460b4c818c16 0x32163018a4a9907)) (q (w 0x13b45b24c878b2e 0x10fe35d843e96cb 0x193235dc7510a21 0x18fa3a8c581093a) (w 0x127454d4c89939a 0x183c2538a9a9917 0x6940d18c7c991b 0x183c253863c98fb))))) (q (q (q (q (w 0x31fe63f8850991f 0x15fa5decbbd0c99 0xfbc1bb4c918b2e 0x20a415388509927) (w 0x325e2c085ba992b 0x211c24b848b033d 0x305c1978c78833f 0x211e0d381a108a2)) (q (w 0x1ad44238b5f1065 0x68c087829b0dc2 0x1f0414180d3034a 0x6943878437192a) (w 0x31fc41281a70342 0x229a423c7471336 0x16740c848a78302 0x20cc35a8b5e8323))) (q (q (w 0x2cfc14d85370dc2 0x9fc3e08629021e 0x6840d281a3054e 0x20a45068c7f104a) (w 0x266c3a3860f10b2 0x31f2314c84710a2 0x1f02314c6290dba 0x1402314c629192a)) (q (w 0x165c5e04847878e 0xf44115857a90b3 0x37424c87e4967f 0x20940d081a50506) (w 0x266c314885518fe 0xa9c3e08c7d0dba 0x31e6160827e8c53 0x1d6a314c6291051)))) (q (q (q (w 0x261c3584c7d8cda 0x32561538828930f 0x214264cc59f05ad 0x14b442c46298c52) (w 0x13e41c0851290b3 0x267c35a874b03e2 0x6840d186cf0daa 0xcbc3c841a3834e)) (q (w 0x1d40d18b530506 0x1f0441f88331086 0xa9c29985390a5a 0x6944148441158e) (w 0x20dc63f88250342 0x31c45af41a38c52 0x31d20d3c40900ea 0x20cc29b88a518ee))) (q (q (w 0x124442a883b034e 0x1f941978499033e 0x209406980dd08a2 0x11040d1884d18fe) (w 0x2b1c1418629106e 0x18a441b81a1034a 0x2c0a0cfcc7f104a 0x20fc4218bf30b6a)) (q (w 0x68456385370a62 0x68c4268629106e 0x267c5848b5f1066 0x1b543a586b50d9e) (w 0x32543e0419f833e 0x47431d419f833e 0x68e3368c788343 0x21420d2c0f11709))))))) (q (q (q (q (q (q (w 0xc94275419f833e 0xc961e88c0a834f 0x29a21e8c4411849 0x17fc5df44eb8c06) (w 0x18ee2208c388c53 0x2f723c8c5fd0c95 0x180c16e47c18016 0xf8625b83e085bb)) (q (w 0x147e28f85e90a45 0xb72238c44508e1 0xffc1f042dd8756 0x148e0638aa687c3) (w 0x2c423f2c4e913d5 0x2792412c19f01b6 0x274c3e648298026 0x11c4ea48339556))) (q (q (w 0x9fc11982b10182 0x27a414d81ef0506 0x9a449386b90cda 0x9fa41bc19f03ae) (w 0x19b441b81ef042a 0x8560eb82690d72 0x1a1411e866f03dd 0x197a337cb0303ae)) (q (w 0xa6c01380470182 0x1d1c4a1828309f2 0x9a435886af1336 0x75c0dc84e9024a) (w 0x6c1414047833e 0x494134866d042a 0xe041df83348183 0x1d3c27c84f7003e)))) (q (q (q (w 0x1bdc02381f10182 0x13a40eb85130d86 0x151c0dc82690cde 0x1c4a10ac19f1606) (w 0xcd221ec619087a 0xefc30cc7110de2 0x1a1421e8ab28d0b 0xe041df8217042a)) (q (w 0x3043a784f909ee 0x2c0c2a38679024a 0x144c0f8804103de 0x1060cf84e903ae) (w 0x175a060c1bd0505 0x202a21ec56f04c6 0x75c14d46858952 0x1c4e24788808def))) (q (q (w 0x20de15287c70042 0xd442478a0f1101 0x14b44428533106e 0x1f1c29c887d00ea) (w 0x122459a4837854a 0x73c28f8599092a 0x1a1c4a1893d1826 0x24d409a88850692)) (q (w 0x12644aa80750cd2 0x43c24788810d0a 0x20ee41b8ac710fe 0x20fe4a1893d1825) (w 0x305c0e586350525 0x1e9c1f7843d0b9a 0x18403780d3073e 0x20fc34381350262))))) (q (q (q (q (w 0x25c4442841503ae 0x17ac2f685ff166a 0x21f430584950912 0x1a1424c89551076) (w 0x21fc087848f1102 0xa9441b87c7158e 0x10ec081845e8397 0x30cc141443d86a2)) (q (w 0xac415982968b9b 0x20de51585108567 0xd1a41dc2370466 0x27e201cc03909fe) (w 0x143a27fc4090aae 0x43c099484386a2 0x21464798b6e909b 0x1cda42ac10308b9))) (q (q (w 0x24d62ab89fd1152 0x12f634087310979 0x13d2398c35108bd 0x274e2ef83310ab2) (w 0x275608982710535 0x237a0dfc213037d 0x208a4f2c4af0952 0x27964f28813094e)) (q (w 0x46425d82fd1359 0x1dc63a3877093d7 0x283e027805308d1 0x13dc1df855b0d35) (w 0x2a92515c19f09f2 0xa72534c60706d2 0x3042552c2fd0232 0x12c431e4aa7867e)))) (q (q (q (w 0x12cc22e4aab8c2a 0x12dc34d4ab38212 0x292258c19f0962 0x67c54e40a5833e) (w 0x2a760cf8ad8896f 0x2aba1ebc19f07ad 0x67c3bf4aaf833e 0x194e0cf86528eff)) (q (w 0x195a000c19f0001 0x67c3304657833e 0x285e0cf8a168cc3 0x1b0a32fc19f0cbd) (w 0x67c36246c3833e 0x1afe0cf86be8d8b 0x19fa33ec19f0cf9 0x67c425467f833e))) (q (q (w 0x1a6e0cf869a9097 0x2c32363c19f0d8d 0x67c0724ad9833e 0x7ee0cf81fa81cb) (w 0x30ba513c19f144d 0x67c6364b09833e 0x2c3623d84cc833f 0x2342588c52b16c9)) (q (w 0x8742e84b538372 0x160c35d45d1844e 0x194c3394b5f89d2 0x2d962fe89ca8ce7) (w 0x170a4d3c409134d 0x17fc4834b6f8812 0x3c39f4bbf8bfa 0x2f7647280130012)))))) (q (q (q (q (q (w 0xe0a605c6610745 0x30ea608c3fd0696 0x17842884c258912 0x249c617c99f0536) (w 0x30e615187dc9867 0x31b617889670f7d 0x163c17d8c8913d1 0x6e41414c7183b6)) (q (w 0x292a63bc26918eb 0x2540594c799932 0x1c4263fc07d04b6 0x2b12644c4a5093e) (w 0x43c14c4ac5839e 0x154c31b4c9584d2 0x73c2924c998a9a 0x2d9c5628a949937))) (q (q (w 0x14725b3c5510a9e 0x6e40fa4c9d8a4e 0x147402e851a993f 0xd7a650c5510a9e) (w 0x1b9a1afc7110dea 0x328e1da83b1099a 0x196a652c1d713d1 0x183c4ac4ca783ae)) (q (w 0x24b425a8aae92b3 0x14dc2814aaf8c7e 0x2a540d888c51953 0x32ae2a8854d03de) (w 0x140428182a31861 0x15442a682030a66 0x32be0bf8134995b 0x22ca656ccad121d)))) (q (q (q (w 0x32c63008c490882 0x18f2659c55f0d35 0x25ac14d851516fa 0x32ac3578943133e) (w 0x30ec43781d704d2 0xec41d582a70546 0x32aa5bec583076a 0x75c134829b0db6)) (q (w 0xa8c61d886f021e 0xed41d883ab054e 0x9443078b7d11ae 0x23cc656890b121e) (w 0x244c1898c9896fb 0x17f43244b7d96fa 0x243c5be89171957 0x2df6186854f0aa6))) (q (q (w 0x1b0a656c1d703e5 0x11c337821b058a 0x1d1c4cf827f09ee 0x7bc35886af1336) (w 0x75c13489130372 0xc4c1518c9910de 0x2df4274854304a2 0xbd410d8214808f)) (q (w 0x266c1348ca504fe 0x13dc357899f1286 0x13a40dc86b10e8e 0x2a2654484f68cdf) (w 0x8244898aad1931 0x2df633781ee955b 0x23fa023c047121d 0x1ac265ac0471852))))) (q (q (q (q (w 0x6e42ab81f51152 0xa8c64c886f1226 0x2d9a65bc2510626 0x1dd43b686b90e0e) (w 0x32dc485476d8b8a 0xed429488510a5a 0x23fc03a83b10756 0x9025b3c8c5008e)) (q (w 0x153c5b3851d1942 0x11c47f85ff0aa2 0x180c3244047996a 0x2d9e087883e8483) (w 0x16f265ac06f03e5 0x11c4874cb78aae 0xed41d883ab1876 0x11c153890e808f))) (q (q (w 0x140c6188500808f 0x15442a682031863 0x32ee17e881a9973 0x141a65ec3491445) (w 0x44c22e4cbf868a 0x154c3028c0c9983 0x11c4444c0d8a9e 0x75c0dc8b7c808f)) (q (w 0x330e041839e96fb 0x33161068209060d 0x10c203bc67300ed 0xe4e1d883ab0726) (w 0x4fa218c07503e9 0x162339c46d179e 0x1b143b3405980ba 0x331e2c3869a979f)))) (q (q (q (w 0x33264fa8a7115c9 0x17f4324830b060d 0x32642a7820d0412 0x32840f04ccb8aa6) (w 0x23fc650c5ff0a3a 0xa1c367899f151e 0x1ff447980dd0372 0xb9c4378cb90fb2)) (q (w 0x15441048aad054e 0x153c02385cf1216 0x245c64c82c10a9a 0x2ab644489131996) (w 0x6e45f989a10429 0x8242a78ca09343 0xb144d04ca18aa2 0x26862ab87970596))) (q (q (w 0x23ca665c99f1605 0x328447f8cb91342 0x2ab444482a310de 0x153c02385cf1216) (w 0x129c4a7454d8a9a 0x2ab630784090aae 0x1442650c3491449 0x1d1c3aa8bf303ce)) (q (w 0x267c372828883cf 0x13a43c3878d0f1e 0x24942ef88428513 0x323c3cd87250eaa) (w 0x129c26a4cb9894e 0x3bc24d4ccd8812 0x133449f4ccf88a2 0x14f42ab876c99a3)))))))) (q (q (q (q (q (q (q (w 0x1db646285b109e2 0x334e2ad85590d35 0x1e8a66aca990d0d 0x335e33387a392c6) (w 0x210a4e1c9c31535 0x270c3cd85df0eaa 0x210e1a885831536 0x6e403a81d71761)) (q (w 0xa9c43787d9194a 0x23fc55d82f10546 0x242c29988f30a5a 0x260413f49c38a9a) (w 0x19244e188889763 0x154c2a68609122e 0xe3404349c38a9e 0x11b404e83930176))) (q (q (w 0x2e140b58451015e 0xa34002800b019a 0x11042fd80cf04f2 0x83410482031946) (w 0x15441da83b10756 0xc3c4e185b1008e 0xc2c64c82a70546 0x153430489170c92)) (q (w 0x22a204ec54f0aa6 0x2312067c1b90aae 0x14a429b88ff0cd2 0x325436e80cf11e6) (w 0x244c04e8c0d11ae 0x1f6440d8c99020e 0xa8c153830b10de 0x192417886e7093a)))) (q (q (q (w 0x154c2a68609122e 0x192204ec9c30a9e 0x15343048917198a 0x27604e854f0aa6) (w 0x296a101c1b904fd 0xa8c43781d70cde 0x23fc47980751112 0x242c55d852d0a66)) (q (w 0xe4e3ec809d0a9a 0x61c36b873d13f9 0xb9c16087fd04fe 0x9a41c987d91932) (w 0xeae151886f0372 0x16ec0ea83dd06c1 0x1c143b58a5b0712 0x1b0c06786fd0d62))) (q (q (w 0x2ab416282cb04a6 0x244c3cb85570eda 0x231403a84090756 0x18242a188ff0a62) (w 0xe4c3ec809d0a9a 0x32621b0c2a310de 0x2a3c489875b0346 0x6e4134809d1342)) (q (w 0xc6a0d1c2a310de 0xb343fe81950612 0x123c48987970582 0x8240d1836111ca) (w 0xe4c31c8047041a 0x11e151886f013a 0x3740d1ca1513f9 0x326417387fd030e))))) (q (q (q (q (w 0x1d4151886f0726 0x23cc29b88c50fb2 0x2562104c54d008e 0xc2665282e7939a) (w 0x2edc13c80cd0f81 0x8244898cb911ae 0x18242a8820d0aa6 0x160c29b88c50546)) (q (w 0x14a447f809d0726 0x8262a6804711e6 0x123c4898cbb0611 0x14a447f820911ca) (w 0xa8c437804711e6 0x11e1c9809d0a9a 0x222204ec05706f1 0xa9c4444047808e))) (q (q (w 0xbc464a4047808e 0x83651386be8413 0x2822184c037038d 0x9ac13f4361894e) (w 0xeae03a838a8727 0xec635f81d5142d 0xed608781d71825 0x150e081810d0cc1)) (q (w 0x243a2a6c60f1535 0x17642884047808e 0x15462c18a9b0a9f 0x285a2a9c0830175) (w 0x1a0c07146098236 0x8f428840e38ca6 0x102426a46838472 0x1bf603781f48dcf)))) (q (q (q (w 0x20523b6c5bb1211 0x94418d47d9832a 0x7c40df81f28ffb 0x206e13786c2837f) (w 0x21be1ab81d30d35 0x92444cc390f89 0x14bc61640258036 0xbde30b82f6918b)) (q (w 0x235e13481b312ad 0x94c0f9823b0b7d 0x165c2768c2091cb 0x94c35f48f38a4e) (w 0x14d428448ff84aa 0xb141c9490b8ace 0x184c16386308727 0x244e2ee862a921f))) (q (q (w 0x89201fc03f03e1 0xb241434035806a 0x165c64e42258366 0x145248bc60309da) (w 0x149c280495783ae 0x15d62ba81c69387 0xc0a4e1c4ed1385 0x11c4d54303808e)) (q (w 0x278602389e09357 0xb622bfc0470afd 0x11c4eb42d9808e 0xb4e02382d293af) (w 0x281216ac04705a9 0x11c16b4a05808e 0xb6e02382da85af 0x96a004c0470011)))))) (q (q (q (q (q (w 0x11c007425b808e 0x4e0238012801f 0x8d23d5c0470f55 0x11c5204235808e) (w 0x28560238b4e9413 0x83a50ec0471439 0x11c5e3420f808e 0x2d602380b49483)) (q (w 0x14255dc047170d 0x11c3a64051808e 0x2d3e0238c4c8e9b 0x3242414c0471051) (w 0x11c63f4b87808e 0x11e0238c78976f 0x17125e3c26f0eed 0x30362dd859504a6))) (q (q (w 0x1d0a5e3c613178d 0x19f41684c218012 0x1a6c17984bc85a3 0x4c38c44bd9612) (w 0x4c007872e985b 0x17bc3234c398012 0x1f663ec87e2989b 0x308263cc61305a1)) (q (w 0x31fe0098c21801e 0x44003800d101d 0x32662ee827e9923 0x30b6004800f1859) (w 0x13e264ccc990c5d 0x155c27e4c9d89d2 0x32e60848c689947 0x191a444c8890f8d)))) (q (q (q (w 0xdf41f68cbb87de 0x292c1f984cc998b 0x3c00a4cd99172 0x1f8a00ac0090026) (w 0x18443604cdb8212 0x33762c385c28d83 0x147266fc4150b5d 0x25fc3984ce1857e)) (q (w 0x1dbe3b785c28e63 0x207a4bfc4a9103d 0x1e742a84ce382fa 0x1e7639387290eae) (w 0x2a6c31e8bff10d5 0x2a6e5f68bf88c7b 0x15f25f6c10f0261 0x32221e5c5030796))) (q (q (w 0x15ec4c74bf9942e 0x1b7414c457b95e6 0x339610985bc97ff 0x129420083570f11) (w 0x33a60c0872099cf 0x33ae2c381db0a21 0x4a659c55d1965 0x33a2676c4870926)) (q (w 0x17645154ce98952 0x17141ec85bc99df 0x16f657c813487b3 0x2be62b4833b0a11) (w 0x33c626084c70f09 0x121e2438ced1841 0xe741d083e506f9 0x33b62c0851e9843))))) (q (q (q (q (w 0x1412679c3531815 0x28cc0984cf58bd2 0x2b965f88ae499ef 0x33e614d823903f5) (w 0x29fe2048a7f1249 0x2f9a67dc581191d 0xf8a5f3c5bb065e 0x210c1a889250bb2)) (q (w 0x62c20784de87c7 0x33f620f85d6924b 0x302e1ad83571815 0x1e12676c34919d9) (w 0x46440f4cff87d2 0x340e2d089ca9a03 0x5d24fdc2f113f5 0xafc5f5414d829a))) (q (q (w 0xafe4bd84d482eb 0x16ea1f1c58307c5 0x267c020497b973a 0x235e0db88d6973b) (w 0x182a505ca0b08b9 0x1cc56b4d058a62 0x1d1435c8b9c95af 0x13a40dc84f70e9e)) (q (w 0x306c1814b9d84d2 0x19241f988b89837 0x324c5d14d078c36 0x342650b88fe9927) (w 0x31ea50cc18b1431 0x8943bf4c7b8316 0x342e29b860a8eff 0xa0a686c5990a3d)))) (q (q (q (w 0x15bc1814d0f91ae 0x344e51981329a23 0x263a68ac1cb10b9 0x34666438d179a22) (w 0x1e1268dc5990ba9 0xb5c4c783cd08f6 0x22e46428d070b46 0x162c2c48cee9a3b)) (q (w 0xbde17b86430c82 0x15d628085750a09 0x165c6438d110b9d 0x7142824643816a) (w 0x10542eb43418682 0x1874107833b1052 0x187c2f785030a02 0x321230ec5671592))) (q (q (w 0x25ac2a845a38b46 0x23c54e4829933e 0x3384290408f82c2 0x3216084881e953b) (w 0xb5c17283030b45 0x338601b81cc8b47 0x1c5230ec5350c39 0x33be0098009001e)) (q (w 0x83a688ca33050d 0xd94686420f8c3e 0x15ce19d85728c3f 0x2322686c4151a35) (w 0x218a68dc52d0a5e 0x88c5644d1f984e 0x14cc2b385e70bd2 0x348600181c68447))))))) (q (q (q (q (q (q (w 0x30c6618821d0a05 0x102676c1cf19d9 0x348e0dc890704d2 0x2f7a692c5ab1495) (w 0x1172693cca5139a 0x18c09a49f393e6 0x16045f588689a53 0x34966838d249a57)) (q (w 0x52a176c2bb05d9 0x162455a447588ea 0x15d255ac3ff07c2 0x317c3434d2d865e) (w 0x284e50988ac9a5f 0x9fa663c585198d 0x16844ad4d318366 0x2c463038b109a67))) (q (q (w 0x187a57cc53515f1 0x10e4559461f8a5e 0x1de09280769567 0xd7a5dbc007176d) (w 0x1514659435f8642 0x334e2a28cd29967 0x331a605c3211815 0x76c41d4cc78a8e)) (q (w 0x1060dc80409077 0x28aa437c32110dd 0x65c5db4a2b8a92 0x33a60848ce8976f) (w 0x2882426c0751099 0x2f7c35d879f0bc2 0x14dc47d46bb8b06 0x1ad40204a21919a)))) (q (q (q (w 0x27344b34bdf933e 0x107420980089a6b 0x34e657785129a6f 0x1a1a681c6031a05) (w 0x2f3c2ca49af935e 0x34f60db82829a77 0x291a69fc35b08c5 0x2a6e0878a9b0bc2)) (q (w 0x350614d86db03dd 0x2eae0eb8bab151d 0x13b429485a11781 0x4644f98aa49783) (w 0x165c56d49f38976 0x2b6e0d581af10b6 0x3c00980090659 0x1d40dc8a4e9a87))) (q (q (w 0x25764ae8130949f 0x9b40818cf70505 0x10ec081895c9a8b 0x24ce499813092bb) (w 0x1dc26a3caab0d35 0x1dbc26e47719336 0x35260c0881c8edf 0x13746a5c9290261)) (q (w 0x2e4a6a6c4a90212 0x1efa5c9c0750812 0x125461d4d4f82fa 0x14ac4df4d518912) (w 0xb243614d5389da 0xccc4c64d558586 0x1c424c6c1bd0182 0x1174425843913a6))))) (q (q (q (q (w 0x24f425383e113a7 0x356613582809aaf 0xd8441f8ced1315 0x129c087893d12d6) (w 0x249c3cf864099db 0x35765a681309ab7 0xbd422e843b1a1d 0xa6c0ea8125094e)) (q (w 0x341c5584d0f84d2 0x24843018d1c9abf 0x24f464a82f11a1e 0x1a24343899b1286) (w 0x3574429890d021e 0xaa4087848f11d2 0xe1c0018d2c9a3b 0x14741a483ef06ee))) (q (q (w 0x238427685291542 0x343a28ec37f0bfe 0x24722a5c4a70a96 0x23ec61f8aa1197a) (w 0x23c442586be997b 0x2a8415881b3036e 0x11841a482810506 0x152c65e8bef093a)) (q (w 0xbc40e782390a3a 0x1c2463a8c950536 0x266c4a1893d12d6 0x1d434486870d1a) (w 0x43c0928453109a 0x8e62478d1d04d2 0x2042158cc291179 0x147609881811852)))) (q (q (q (w 0x152c62f4cbd821e 0x266c4a1893d12d6 0x129c65e86890d0e 0x1254677454b821e) (w 0x30a44668d070912 0x250c64a82f10bfe 0xac42a5851d0d0e 0x123c68e810f0472)) (q (w 0x22b41998d568473 0x494676852d10e2 0x2e4a158c86d021e 0x321c3f48871030e) (w 0x21a415888770932 0xbc40e783491542 0x299c62f883f08c2 0x24f4384848f10ce))) (q (q (w 0x1a24343868d0e8e 0x30a4431884d00ea 0x8e6087823910e6 0xac66368d071aa1) (w 0x1f1a28ec2390fb9 0x31043e9454b8472 0x1f6a643cc751727 0x30a43e68c3f199a)) (q (w 0x1f4464386d70e7a 0x1f14134851d091e 0x1dc439b4c878472 0x10245e084d50fa6) (w 0x18dc3ed8c3b0aaa 0x168c68c8489092a 0x30a43e689c10a96 0x1f4464387e10c36)))))) (q (q (q (q (q (w 0x1f143e1851d091e 0x6e43c542398472 0x3c00983268a3b 0x152e1a28343076e) (w 0xe2c1c4833119e5 0xc84191845a8717 0x212c1ee8b7e8643 0x274a191c4611316)) (q (w 0x352409a43dd8e8e 0x2dfe0868d288f17 0x262c22e823d1261 0x6cc0cf43238646) (w 0x8e406e8b2c833f 0x1fd265ec873190f 0x8e4679c0dd0932 0x14a43fb4d1d891e))) (q (q (w 0x1cd43a38ced1aae 0x43c3fd8ccd0e6e 0x37c06e8499024a 0x24f44b583229a53) (w 0xc8c343878a8647 0x37c2858d2900ea 0x1e2e2538125021e 0x30a4694c4990fe1)) (q (w 0x37465e8d1d0f16 0x1e2e65e8c3f0472 0x21b46ab8d2b1315 0x25ac49e84a710be) (w 0x34ae24c87e89a3b 0x1cdc39a87471a39 0x3476253840909ba 0x61c68e8d0510c5)))) (q (q (q (w 0x17fc0878d2b01b6 0x4d2682c48f10ce 0x30fc4384d1d8d0e 0x8e465e8d051a57) (w 0x9a40cf478b8f16 0x1264402419f824a 0x8e406e878b1a0b 0x354652e81349a5b)) (q (w 0x60425480750812 0x1f8c3f881091abb 0x190c3f54d618ffe 0x1f9c3fa8d610a5a) (w 0x123c6968c290932 0x190e643823901ba 0x1224643c49518fd 0xe042ac83c09a5b))) (q (q (w 0x5640a2838b0e22 0x2f0450b817110d2 0x31fc06a80db05e2 0x122424a87e919b2) (w 0x1ce435387070932 0xd4c1a587410e6e 0x114c204878909ba 0x218c301885f10da)) (q (w 0x60408488771852 0x219c3c588090952 0x190c11c8cbd091e 0x5663218cbd1a56) (w 0x38a0b8c43908b9 0x45c42540e3824a 0x10ec6604117942e 0xe060ac87dc8473))))) (q (q (q (q (w 0x24f44b589eb0f7d 0xf0439a8ccc8783 0x1f6c24787d10fc2 0x30a43e643c182b2) (w 0x5641c083c10d4f 0xbec0e889e88783 0xe0461f83c08f17 0xafc30182b08783)) (q (w 0x27043e287db0812 0x30a43e6848f0fa2 0x30fc0ac83810782 0x95c3d741598702) (w 0xafe0cc888c8563 0x355406c80e10cbd 0xf0613482028703 0x1b740ad899b18e9))) (q (q (w 0x9a44b389eb9896 0x29f43f04cbd8232 0x33664cf82149983 0xcf429a8a29182d) (w 0x32f45d84a298ace 0x127440f817d12ce 0x341c4e582f104d2 0x180c2d18b050b42)) (q (w 0x6e424c880110a6 0xa1c1368ad89763 0x2b660eb883e84db 0x9a40eb89af0261) (w 0x38402049af821e 0x266c35a875718ea 0x32f613486dd0dc2 0xdda68cc5a31a31)))) (q (q (q (w 0x2b6c292852f07da 0x2b6e00681ab035e 0x61c06e86d10261 0x892368c269021e) (w 0x1d7c32b867f01c2 0x176c322823f0b22 0x118422e83df008a 0x1a94394879f02e6)) (q (w 0x249c0a081431336 0x259c62586dd0dc6 0x5f413482fd0232 0x207c24c8801008b) (w 0x129c48688af0b62 0x2b621efc50b1242 0x61c4d74ad98232 0x2b6c60249af81ba))) (q (q (w 0x186c31c8d190b2e 0x28044b34adb8c06 0x112500c2fd0232 0x43c50c4045894e) (w 0x2eb65d685069a57 0x5cc2c7858d0c9d 0x1a943cf86450cae 0x10ec034806300de)) (q (w 0x1b2437189270bb6 0xbf40eb8ca713e6 0x207c457864f8212 0x343455846c98fba) (w 0x1d413288c91a36 0x1a1c50c81350f6e 0x5f425482fd18be 0x240c08484991002)))))))))) (q (q (q (q (q (w 0x12a415087dd0d92 0x1264400881f02fa 0xb9418180468d93 0xb9622185fa808f) (w 0x27ce0d681af076e 0x122418184cd15ed 0x27cc023898f0ade 0x133624a85fd0c36)) (q (w 0x15be2fe80471a2d 0x34724f9c5371419 0x43c3df4af798be 0x8041834d0d8232) (w 0x4643344d1783fa 0x15ee176857a9a3b 0x31d26b0ccbd1549 0x1d3c35c866d004a))) (q (q (w 0x9a40dc8b9d17e6 0x23c40224b9d83ae 0x35843de4d638fee 0x35860eb87e10f7e) (w 0x20143f181810c9d 0x49422989e5135e 0x193c6b087d28c9f 0x1fe447e80448c9f)) (q (w 0x358609289071032 0x1f843df80450f79 0x31d2022c1250fae 0x3746348d659466) (w 0xbf403a8af69acf 0x6046b388050fe2 0x4d257bc10f04d2 0x1d406e81871aca)))) (q (q (q (w 0x279457b88110fc6 0x2bde087826908a6 0x2bdc47d8d63102d 0x193c6b08c29008a) (w 0x1162d88499024a 0x182a327c5390c15 0x11457bc5330446 0x19c50b4045854e)) (q (w 0x85c17a86bf0d8e 0x7c44ea8b390f16 0x2df465e8b9d13d2 0x49413481d70cde) (w 0x33dc63a40678372 0x1fe46b0c0dd030e 0x343c62f4d6391de 0x1a1c4cd8943127a))) (q (q (w 0x8c43634d0f8d12 0x279468e880a9acb 0x2e641014d1d88a6 0x296a5ccc269173a) (w 0x4da538caeb14e2 0x26741c44d119a22 0xa6c2ef8d38933b 0x343c4264a47948e)) (q (w 0x2832687c10f094e 0x178c5234d398a66 0x2bbc5814a9b9536 0xbc42c0829d1acf) (w 0x35a60eb8bef16ca 0xe020e5c2a30395 0x56c63a4d6b9672 0x35b62608c0482b7))))) (q (q (q (q (w 0x13e26b7c1d715d5 0x301a6b8c1bb0666 0x6140384d73860a 0x280625d8a0080e3) (w 0x75c54dc10f1535 0x75c1a88a9a9aeb 0x35ce2d38d729aef 0x16940ef83730a49)) (q (w 0xdce06380fa83bf 0x32522d2cd771191 0x29344264a839506 0x35e63ab8ab8949b) (w 0x2eaa1dbc3b70655 0x19b45cc4bab85fa 0x28cc4264d7b8eb6 0x1d4617887509afb))) (q (q (w 0x35fe3fc81870fa9 0x1364453817d0f79 0x100e20184de9b03 0x205a6c1c4bb1029) (w 0x1e8c4d64d858212 0x199e17e81190cce 0x202a3d1ccb91029 0x361e3f58cb982fa)) (q (w 0xf8a5f6c18717d9 0x20a21f1c8430bb6 0xd9c1ce484383ae 0x16d41358d469b13) (w 0x94c28e82030ab2 0x12ec333426b84aa 0x137a2dac8150a3b 0x44408b4d47880e)))) (q (q (q (w 0x9b43bd41119096 0x150a08bc1b90406 0x1a4580426d80d2 0x2c0629583a08a87) (w 0x353a6c5c06903e5 0x105c59d4d4f830e 0x17d42834d8d8842 0x364625488109b1f)) (q (w 0x274a4c6c0e11319 0x44c3044d938696 0x15142a3876c8227 0xe0c00f83368c13) (w 0x43c5fe476d8712 0x37c06b866097fb 0x7400f84fc9b2b 0x365e0ac87d4803b))) (q (w 0xcaa498c93113cd 0x35bc43149e78012 0x20626ccc86b10d2 0x360c1f14d9b9aee) (w 0x1b3b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(14,1603340847749865477),(16,1026920227353051161),(18,162730271219717),(21,515044718053547161499015979150),(24,1044949476249747589),(25,7674566192526900969608),(26,12080947341),(28,1049450876786745509),(31,1333086382838702087),(32,108209781791927237704302596),(33,12101501001654058819601),(34,5152358512251927161049585552121909),(35,77078356160951919358484642),(36,1459210814321369092),(37,12027664488512367419431),(38,129659876868988179732037639),(40,1121523315976626377),(44,1108003719927357575),(51,314470623812609469360489537565),(56,10330505459994743455761),(59,21761550277852453192908804),(68,6936768500364279586829),(71,386578382675321619935310031556661039235089),(73,62871559003799854209179781),(78,1035941177416278159),(79,1035950524204638342),(82,389300641935207681905832873525591345864708),(83,1400689311489990687),(84,4686035998004511760409),(90,9408924972108614082722),(96,11363649242107861958661),(98,129660319644891343849947155),(103,1878069771674361909),(113,1033125766064871882756),(114,19949194611137382822494212),(136,983027757818548728225922801668),(137,1787976885251268612),(139,1032535083778702091759777128454),(145,14362542231),(146,67),(151,10330847735215691055112),(163,4169428086950012788744),(164,1860122994069708897),(166,389329884951174371177438964367626783047694),(169,12483518610),(172,1139537711398584407),(173,93091014627378053465219099),(175,127008694264015),(184,1540282755714834454),(186,76775977105068579482034350),(200,9408924972659309617328),(207,6287809446716622969688732872097796),(208,1040449724912705683),(209,34155733401243940500439048),(210,76170591758966837843533957),(211,222108194734179),(223,89471284000410157895974916),(227,98967590576260),(228,125356406571173),(229,139104932995253),(230,125356406513796),(239,9076838540037728886919),(240,11678310534),(241,15436464295),(242,15436406918),(243,1042471547653755158164010713137),(253,38085074311364760144543774),(257,1387164214594281522),(260,1396220893684211737),(262,262463237744553761984097738756),(263,76473450452699253461885090),(266,13208332683066888069164),(268,1878069767647412269),(271,631424986976117399559463297158),(273,9335174033410109513908),(274,1387137825308385300),(276,1135039063399170237),(282,77078097884015240020369570),(284,188022797295635),(288,1148555359906750654),(289,8892402629995650343087),(294,131957436235919),(301,869296994543485073),(309,34897321543169625456236200294867941375242819510321),(310,15089828501747556081673),(316,102266662445202),(324,14056927951404959326309),(326,12483715221),(327,15302369445),(335,38388006967746292265304095),(344,1008885488952279089),(345,170428396429350),(346,1720444884831576111),(351,136354542657689),(360,32038784983802034472189980),(361,869298644079460514),(362,869298643609600157),(363,1139516821281816738),(364,851279847053607069),(365,1139514621721690274),(366,77077913371520365246292130),(370,1126035161941237938),(371,11474446839727078039614),(372,3481969),(373,463926291520061448),(374,7084410015749225414812),(379,4259926916113631044249863330461796784100638751),(385,1148524020670759074),(388,98967590576277),(398,80273342496835),(400,188022797295683),(401,68623971425745345577507974570825662468),(402,138554573168781),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(410,1459208065542299652),(411,1459221259950268420),(412,77078245480486929828659406),(416,8560320698774204096645),(419,1026932878649892996),(428,1026936177184374916),(430,14462814868921438027822),(431,262474119257666047147497807878),(432,12618144956902162350105),(440,999917328669024391),(441,6641530511650326749316),(443,963883583378350214),(444,1035941177416278150),(445,1035945575462789254),(446,1035945575865442438),(448,262463237855265752723526688774),(450,1387141674135953433),(453,3657466509065925752195006043365936717879115780),(457,1387177408666705956),(465,15053020595190753755202),(467,923326993851793540),(469,1477224663142137881),(470,932334193106534532),(472,262463237744553761985037221892),(473,986377388634980484),(474,12618969118932975935513),(475,65894242622850078675615876),(480,169331569164341),(481,8744788127965018103940),(485,623994323909329235073576566948),(488,136904097587350),(491,2576175538829649066685521377902640),(492,1657386792527716400),(494,4650170898949078394800439840633912216235720708),(495,628950013665734360014292443189),(496,15237582624165011775561),(497,4685981958111276752969),(513,1585320400316342304),(536,1333105625097601049),(542,12618036865012607426579),(543,262470492332655769768214151186),(547,140202431144134),(562,122608969900183),(564,122060220711062),(567,1013428127551529110),(568,125357748822163),(570,10404391531424638009371),(571,1270082716897075218),(572,1117025213370474697),(575,1108007568822427783),(579,8301962686854803464244),(598,12986944721041146249247),(600,2576128491667288936085707345477676),(603,2150128559605231334346751075393563),(606,17614218290707897049534109230584676396),(614,631425893781198604871071809729),(629,1148554810352263390),(631,15436906723),(639,37783101282034713646039072),(652,75264709141079201391853767),(654,8523538463),(655,1071984270166769830),(657,1108003719121903763),(673,1261025489796145157),(676,195720251220004),(677,125908712800453),(678,14093884498193834369118),(679,1612356293946564646),(680,115465624213973144219402278),(681,62871559003799853940744334),(690,2271899778577775274351287710793772),(695,77078356174462718240612514),(697,9335097462319832735945),(698,76473118411324069168709764),(700,1135039063399366860),(701,5172640919135016117497153969291420),(702,1135039063399170220),(703,76171219038349435975631020),(712,13503521126143398363182),(713,13503584177088541343790),(714,13503584176538181550126),(721,9408979015304142626978),(722,1117002665663586329),(724,1144046262788341966),(725,1080995317645164718),(726,1144046262788145326),(727,1144045712428351662),(730,123153825923159),(734,24181209923189713613799432),(742,30528992813381748808515604),(744,8892402627796626940069),(754,945859036354888407119979036766),(772,202326246514768),(780,262470492037476336092465086468),(782,76473450452703651844030626),(783,1085494517682479270),(786,1144052860663316666),(788,1121527164670107874),(790,14021128846212858257453),(797,1148554808607236246),(798,7748497031952146794153035915051060),(801,76473081297118850762317849),(806,140203706269886),(807,136905708413129),(809,1751936540138848260),(810,1396185706023608345),(811,1769950938648330244),(812,228705331593286),(813,1396149971895705625),(814,124824616366432827151122451),(815,1823994134176776196),(816,1842008532686258180),(817,99516138307731),(818,1878069768117198868),(819,69825297309727),(820,463922444504735766),(821,3514653),(822,3547445),(823,1337638915230441525),(824,126033542186047456325828627),(825,40878426356972696075192227474720342164),(826,3350797),(827,9150157074339610173448),(828,196819494412367),(829,3481873),(830,1751958533056086060),(831,1769972931565568044),(832,14499618272979467206722),(833,1612345298024652847),(834,105559626604631),(837,162734633418760),(839,3514649),(840,3547417),(843,3318043),(844,3416349),(845,262470492037476332793191841836),(846,3547421),(847,2287567419519688425480),(850,3514655),(851,1121523311009398808),(857,2892073),(858,3481897),(860,3547433),(861,4685981958111276548134),(862,14942340130748496445506),(863,1783483730447679532),(864,15385147559110341443610),(865,1819512527466643500),(866,1842030525603495980),(867,33853833920188962826453008),(868,626472622171418463878200959063),(870,8855446076609772716231),(872,3579060196456140087321),(873,3121461),(876,14056905428455328612372),(877,2548009),(879,3449143),(882,3449189),(883,1585329197751713865),(885,1134975282328117273),(887,80273342496875),(888,3252549),(890,3252551),(891,170431214927894),(893,9076798001593969737874),(894,1333091880396857361),(895,1026900988382969956),(899,3449161),(900,3481929),(901,3514697),(903,1878068121400131634),(904,14610298737421724516418),(905,16980115552),(906,900800198816596040),(907,105562915258500),(908,1134987379439861884),(909,1143994578694602878),(911,1080944183911415920),(912,3579091736498884837398),(914,3449175),(916,3514711),(917,170434436251698),(918,963850593599782998),(919,1035908187637710950),(920,13245226163519336554518),(921,684627416702812184),(926,3514721),(927,1008886589873487968),(929,810728206269186100),(931,3416421),(932,4612235513113841344541),(933,3481957),(934,1121523316177952969),(936,140195182403647),(938,3449191),(939,3481959),(942,1589788262325731336),(945,657604719426961424),(946,4686035998008270094368),(950,99143871148963304418385990),(951,34156213124710336557350944),(952,1878060425019826196),(955,1860053722890649650),(956,1603340847750348853),(957,1878056574514593845),(958,8892371098750474723463),(959,6247244621162532862840329503670278),(960,810717758291107892),(961,1085493419378811016),(962,136354073264332),(964,29319919505397767626555414),(965,170432825565231),(968,1148555360644874430),(970,38388006967749042118574128),(971,563012082606768181),(974,12655038453846748413990),(977,84633071946762460648939545),(980,136905372655817),(981,1148541615004549255),(988,1135039057157390385),(992,9187514494832574906515),(996,1585389670891126816),(997,4686036006804833099807),(1004,869283245211238428),(1010,1603338098971279413),(1014,1044961021591625926),(1015,7674750867053080682629),(1022,869299194304921649),(1031,80273342496798),(1037,1819512526996881452),(1042,14942159953224739758086),(1044,15237582624166085640230),(1046,4686035998005988163615),(1048,8486403092793753395252),(1049,109961364504585),(1051,13209264933140576059430),(1053,1612459097813557295),(1055,1860038328989302806),(1057,1860056472676524126),(1059,8560320698774741164228),(1061,983027757818548728225922727940),(1062,1261055729318699028),(1064,1026940575633997924),(1066,12617996332616565071891),(1068,1148554810352263394),(1072,8855473082259450224692),(1079,2150190460839210870385627984396327),(1085,1022563257273840241868556894227),(1092,10200973336),(1098,3210012724991264808980),(1100,1391671665264181284),(1101,1085493418707771593),(1102,1108003719926571031),(1103,64987400661665223802036359),(1104,1265538985632194585),(1106,1148536116574019785),(1107,1585320400987086873),(1108,1878069771338817572),(1110,12101573072442572177416),(1112,136349240836228),(1113,609136020754357694537387278470),(1114,3579028678406580731912),(1116,1148557009710989502),(1122,9408924972109151125670),(1131,6287861445940965769256792995545094),(1138,111232096386003657017384968),(1145,1148550411634647238),(1151,1783487581959700529),(1157,9335137994714801275044),(1159,1711436585125765149),(1161,208915598770227),(1163,1148550411634647206),(1170,1585329197751148561),(1171,3547447),(1172,2892057),(1173,154487894032416),(1174,1720444885033271358),(1175,1720444885033271327),(1176,945889557857517476386334883902),(1177,28412966809682178847457300),(1178,37783101282034713645842464),(1179,3579060201952221798408),(1180,12618009843414641926169),(1181,1148536116574019782),(1182,3383639),(1183,77078245493997728710770894),(1184,1481735960290443286),(1185,3383607),(1186,2547993),(1187,2287634973514098982932),(1188,1720444885033295903),(1189,3416445),(1190,3121505),(1191,4612235516962065334352),(1192,4612235516962065334304),(1193,37783433323428041827393568),(1194,864776896871931929),(1195,196819964190790),(1196,14093884498193834369086),(1197,140203706269907),(1198,3468379716618840866835),(1199,232759024547822918320613670929),(1200,1589840493758890006),(1201,1540282755446104086),(1202,170428463489046),(1203,1396163717401845791),(1204,1148539965200285846),(1205,3383679),(1206,3137917),(1207,115462211010693),(1208,115462211281029),(1209,3121521),(1210,4612235519711716933712),(1211,11363464594523139842073),(1212,2892061),(1213,34156213174251582665654304),(1214,4686022494356415168544),(1215,136345952182359),(1216,2548021),(1217,3579091736498885148704),(1218,1932097572764778528),(1219,1337598229742911508),(1220,1040449725517078678),(1221,115465033918161135642271766),(1222,107605761594955099728486405),(1223,140204713017532),(1224,3579091706258489769992),(1225,136905774579798),(1226,38388006967750141026107440),(1227,139104060145843),(1228,896315842521899142),(1229,3416373),(1230,24181209932196912868540424),(1231,3383655),(1232,563012082741321781),(1233,1720444882952871998),(1234,1607841698397339686),(1235,314470926191611300160465256496),(1236,8892402627796627202245),(1237,1013424278723928224),(1238,115465033918152339079282710),(1239,3800466176180335386649),(1240,169877902245910),(1241,4612235486722340921369),(1242,3121509),(1243,4612235486722340978717),(1244,12986944728737794727953),(1245,135254830145686),(1246,2531625),(1247,1044961022799585444),(1248,684600476050317336),(1249,1085497268072390852),(1250,136901345607704),(1251,2892105),(1252,29319919473868721944264712),(1253,1148557009711120606),(1254,3137847),(1255,4686022485557167570975),(1256,14093997089284835516440),(1257,3969998170393894388983600433318137190303318020),(1258,170430141087763),(1259,76171182117838041390874820),(1260,229256563998780),(1261,3023145),(1262,4612235510914549776416),(1263,4612235510913610252320),(1264,76171182117838041390874757),(1265,169328817643556),(1266,139652338819167),(1267,65894242622850079749456006),(1268,170428463489062),(1269,423328047859794258857536158406868568612886),(1270,4686022487209387999264),(1271,210562987049040),(1272,572025878663004191),(1273,140204444524745),(1274,1333121018596032550),(1275,4686035998005317124127),(1276,4612172460518827065376),(1277,869291495843684413),(1278,1585329197751541792),(1279,1085498367650955437),(1280,572004986129915935),(1281,16712007911),(1282,76171219038349435975893196),(1283,1148555905367113890),(1284,8412697197792869286036),(1285,3468379744108309430294),(1286,17114800360),(1287,122060220211335),(1288,3121433),(1289,10957874939872579977224),(1290,77078097884006443927306402),(1291,1787965337157812228),(1292,1261061223655587857),(1293,1108007568822427798),(1294,8412697195593711812805),(1295,1711436586065436741),(1296,9372067513853228646472),(1297,12101573072442572193800),(1298,12101573072442572193817),(1299,1787965337627713540),(1300,1139543212245459092),(1301,59152937974807478921969944492704645156),(1302,208915598770259),(1303,4169450602749797728288),(1304,4169401049959085899784),(1305,2531609),(1306,2924841),(1307,2695449),(1308,1481701871268823048),(1309,900773256620154905),(1310,154487893917728),(1311,3579028655863706583048),(1312,68009825913684786888851607),(1313,1337586683192983560),(1314,1585320401456832537),(1315,3800421130838011592726),(1316,8560320698773868544132),(1317,1148557009711120574),(1318,26296830039971216601849876),(1319,30528070408622418444886036),(1320,170427859386390),(1321,1044961022799282309),(1322,1540278906014556182),(1323,1261048029985841174),(1324,10330415389651463372805),(1325,1333121018595950600),(1326,1265564827913945120),(1327,7674638256168252850185),(1328,1927609364018274324),(1329,900767759061950487),(1330,10920927395334150471705),(1331,810701265616691252),(1332,1040455223679312073),(1333,16711360564),(1334,9076870068535266418886),(1335,62870046267194771252543621),(1336,31133566489232893890838536),(1337,12885614615),(1338,138555176460412),(1339,1711436586065731685),(1340,16711360542),(1341,14020088513050473570349),(1342,139654688088190),(1343,34155954870293305093668937),(1344,864776898751209525),(1345,26296424243128442590273556),(1346,1044961022799618212),(1347,202863116861448),(1348,3984951637362918866980),(1349,14430011540),(1350,1603340847750209572),(1351,1612358493171146853),(1352,1085498367650930864),(1353,1337586683192967176),(1354,1333105625097617433),(1355,1612349146651058246),(1356,15237506057473788264470),(1357,463918595072901145),(1358,628947897750361596845895303334),(1359,3137895),(1360,1121523316177813670),(1361,9076811512392852299974),(1362,1396185709312000031),(1363,936859236700397701),(1364,135254360244374),(1365,1720444884026613847),(1366,38388006967745193425166409),(1367,519972560685230346670207241320874834755615),(1368,16980574414),(1369,1540281106178498585),(1370,4685981949314176983088),(1371,1720444883154198590),(1372,15643410979491829563423),(1373,65894390187793823386845316),(1374,1612356293946564678),(1375,139104999669869),(1376,1085491219684516000),(1377,14020088513050473963580),(1378,9076870067985173766183),(1379,16712007895),(1380,1139548160853319868),(1381,8855401035659521876039),(1382,9076843046387410083975),(1383,115461875736729),(1384,4686036006805302804528),(1385,1148553160883462334),(1386,9408911461310067622054),(1387,1477242805083996177),(1388,1860043277261791263),(1389,9408979020804251107521),(1390,8449626707038779580580),(1391,1477224663142137873),(1392,1144046256412147761),(1393,1148555360443285615),(1394,38387896273771052065603622),(1395,8560329696077853819015),(1396,13577375657532561612848),(1397,13208332683068834390054),(1398,1080947483116707864),(1399,2941239),(1400,123314603042287727034376258),(1401,140204712763580),(1402,131954281414705),(1403,1139547611097505972),(1404,1085493418036633764),(1405,1130533264211607716),(1406,8560320690527531335812),(1407,1396149972902338585),(1408,8523427200731180466312),(1409,196819964190821),(1410,1148557009845076156),(1411,1148555360442638431),(1412,314468809833471633322033012780),(1413,3023129),(1414,123160269340878),(1415,136347965464671),(1416,1071983720276877513),(1417,122408425186410819356295234),(1418,1585336894333083680),(1419,8892375602350102446216),(1420,131957302001836),(1421,9408956492909435797708),(1422,119688342092277903713206338),(1423,16644038719),(1424,1261025489930362888),(1425,12885942335),(1426,702614870398566425),(1427,196819494387782),(1428,1720444884026662943),(1429,7674777890300112208007),(1430,16980574236),(1431,135254830145559),(1432,13208440776058035019846),(1433,138546786803735),(1434,119860593524928),(1435,170432557203494),(1436,170430141186055),(1437,1144034165945630846),(1438,85768416796697),(1439,131957302001805),(1440,869298093987987519),(1441,25502392427),(1442,1026875697131692057),(1443,208915598377019),(1444,208915598368797),(1445,9408965508355497582782),(1446,136345951674393),(1447,1013429776953188487),(1448,1396143375564267558),(1449,1026938368556441637),(1450,15827450544176243048456),(1451,11474018942780788867080),(1452,170437120507942),(1453,9408924972660920287408),(1454,1603340847884836932),(1455,38387564200851427920691238),(1456,1148557009039663285),(1457,13209017296739560644709),(1458,1148557009912447198),(1459,1860038328989302809),(1460,12101501004952929615880),(1461,1771058585455820980232),(1462,13134644785966536564804),(1463,13577312605487772540976),(1464,1333121018260299781),(1465,127008023060630),(1466,1932061834005889044),(1467,9297974246605583335548),(1468,154484605239304),(1469,114861087508179586625536036),(1470,572013784303312944),(1471,1261055726567235591),(1472,1720444884026376251),(1473,1396143374825938969),(1474,9298167939327006572692),(1475,631425591254555267487008948396),(1476,981902380337037398),(1477,963823652342865945),(1478,29319919473868721810046984),(1479,7464832944337904382840132078010414),(1480,13577366650332836921392),(1481,1121523311009628184),(1482,99515802632220),(1483,4686036004055785652304),(1484,11364333897556675043381),(1485,1080983771162443888),(1486,59380540940341),(1487,34156139337734041719144480),(1488,118210990350469),(1489,9076843046387410583686),(1490,594281344819665938696702656648),(1491,115461875736723),(1492,8523395679379461947524),(1493,4685981958111746056214),(1494,71335072983965762309210276),(1495,117653515739159),(1496,5172640921552978441644970609401909),(1497,1108007568553951303),(1498,125907571515539),(1499,58337533764408135539343493),(1500,1711437685778194461),(1501,77078097884011393944461510),(1502,108208269694890480801431590),(1503,136905774579814),(1504,1148554809681158351),(1505,1076486768202145926),(1506,1076488417469587590),(1507,1860055372158091323),(1508,37783433354953239218593817),(1509,1013431975842226336),(1510,4686036006805302992976),(1511,1652879341253935148),(1512,1715924790650994720),(1513,1540298698834763798),(1514,1080995317846433966),(1515,13577312604388260708369),(1516,63778253305456582278062212),(1517,74357424376962982666748038),(1518,1008926177124515936),(1519,128463605808585524415709188),(1520,4538335942979289874454),(1521,37782510954693659118010390),(1522,1121526065091354820),(1523,911199133069738041490151178309),(1524,12618036868861838041110),(1525,136905171460325),(1526,10330613578271906013204),(1527,1148557009912316094),(1528,1616862093402554430),(1529,1603340847884836900),(1530,436899197472735254),(1531,1085491220154228896),(1532,2150175607069896720337864199553028),(1533,9224480049372071608498),(1534,10330568523584135995417),(1535,228702579736598),(1536,436896998113927197),(1537,9408884439714182586569),(1538,1148555360108077278),(1539,1148548761964372158),(1540,1148550411231813822),(1541,262474421489161483201370275844),(1542,911234490275623093608414576718),(1543,1040449725517054102),(1544,12101501009351378804804),(1545,12618969113984703447062),(1546,72241878047169870420320452),(1547,125908175888532),(1548,8560329699926145007752),(1549,9408979014204631015586),(1550,1013431975841890449),(1551,2924853),(1552,70126184003803232857030790),(1553,1108003719927685270),(1554,1139523969113849880),(1555,140204444623049),(1556,16711999689),(1557,14094540948),(1558,1135026966690889852),(1559,15238406781248626540566),(1560,8707908163813707776177),(1561,15976740414958627766294),(1562,4686036005155297280032),(1563,1148544913002610895),(1564,1035947774888738918),(1565,981897982155882520),(1566,136905708413159),(1567,16712081639),(1568,16711999717),(1569,1396185707030241305),(1570,135254830145734),(1571,1108007568553951367),(1572,136904097587335),(1573,28412044382406501225152534),(1574,1148553160883462366),(1575,169328817643540),(1576,69520540322203174593167495),(1577,72846599242907868252831904),(1578,1585320401456848921),(1579,8560329692229227577479),(1580,138003609215111),(1581,125907571474579),(1582,720660063086346249),(1583,1860038328989499417),(1584,140201759989950),(1585,1400686560898859058),(1586,1013431975909269657),(1587,9335133426783810166805),(1588,10330415389101976133654),(1589,1711436586065240109),(1590,11437841596797472383000),(1591,12027736547755672788998),(1592,572024229797994543),(1593,3800466176181677580313),(1594,1387164214124494868),(1595,169331569106964),(1596,309522188201282710365987504156),(1597,1261061223655571473),(1598,2941237),(1599,981897982156111924),(1600,1121523865933652116),(1601,125908511432852),(1602,136345280520215),(1603,1139530566318063668),(1604,119687567288493311217205314),(1605,14094316844858177626215),(1606,115457101809203891151839319),(1607,14093884498193632993367),(1608,1335326),(1609,609138741206458775317889220742),(1610,1396163717401845785),(1611,1657456062096048208),(1612,14020912673427993042980),(1613,9076870067985174806567),(1614,1603338098971279396),(1615,1333121018596032520),(1616,12101960390808229715993),(1617,13134644792563807584292),(1618,170431215026229),(1619,1396172513494687769),(1620,9187541524128665772196),(1621,1148555360645005502),(1622,162734633517064),(1623,10330316306611169271816),(1624,9187514498681872695496),(1625,309519165997544756919495245870),(1626,1333091880531075089),(1627,13577366650333441073200),(1628,105559626096669),(1629,9408965512753544028359),(1630,1400676115739484189),(1631,1062975421308764293),(1632,139654687866904),(1633,8560226109437932413073),(1634,77078245480481431196590214),(1635,279808000370424893023302664236),(1636,4058747622506614882342),(1637,227056533954661),(1638,12987079847173117632585),(1639,76170591758966841065111705),(1640,5172633494215306392361119579291854),(1641,279807395833728110513388732462),(1642,10367565622014466637846),(1643,14130777969297078075414),(1644,15237474531174938746924),(1645,702609372504858647),(1646,13577312601638340788271),(1647,76775681952659249403863214),(1648,125356406513813),(1649,136345951674397),(1650,13577312605488510509093),(1651,34155954870289456265691158),(1652,436896998113927193),(1653,1612350795918622767),(1654,124830151204862002941583385),(1655,981897982156275784),(1656,1148554259522642124),(1657,9335061360393679216661),(1658,1112516666678870180),(1659,1391629878721429524),(1660,6287858970060776531540951024517142),(1661,14094388902452416749655),(1662,8892393620597171101872),(1663,1117024113858846924),(1664,16643710999),(1665,1148557008704356559),(1666,139654956302364),(1667,1148557009710866622),(1668,279806487847947183247622979588),(1669,136905708314825),(1670,10201260055),(1671,314468810091766581100472901652),(1672,18135842811238431282331656),(1673,1391626030229389320),(1674,1139547611097202740),(1675,12886466733),(1676,9408979020804250935458),(1677,132506789404744),(1678,9371810737204266459209),(1679,9408961006402317910068),(1680,98967590576263),(1681,886454538010965646021459615748),(1682,77078356160951372085706926),(1683,4685981958111276548149),(1684,139101643276316),(1685,1261061227816362001),(1686,139102046814260),(1687,1265563178176593945),(1688,1387141674136125485),(1689,1148544913472381135),(1690,1724926490199891999),(1691,1013429776953188485),(1692,140204444623077),(1693,311994441502579288907440308268),(1694,1387137825643855877),(1695,103366958029716177836752903),(1696,225206372198023190),(1697,124809201172684),(1698,26296092093637178211598355),(1699,1585329197751574560),(1700,1080925489729904665),(1701,1589788262325731348),(1702,29319661219429147404869652),(1703,83569393541149),(1704,29319919473846178935914504),(1705,127008962584740),(1706,14905446626656480772125),(1707,4605588466690855702943667074354803879377551364),(1708,1387141674538803220),(1709,1400689311288639550),(1710,34155733464316875674689558),(1711,1148557009845403838),(1712,30528955852337956302037014),(1713,4665518756649668868553100627222550),(1714,33853833920188962692194320),(1715,170981440938085),(1716,77078356174452266839613462),(1717,51509734987504993514508766472023810069),(1718,9408965510005369086171),(1719,1612345298226176073),(1720,1603336999258365957),(1721,1148541613930717359),(1722,56630687875097),(1723,56630687899673),(1724,13245334249909587853343),(1725,13245901793075049308213),(1726,1391660118512443412),(1727,8486204919017993150497),(1728,106391228194838840737456159),(1729,1008876141962584151),(1730,1026875696460537879),(1731,105563586043937),(1732,8560221605838170685575),(1733,1333091880531075077),(1734,9371927889075674161278),(1735,1062975420302393508),(1736,900773258164101192),(1737,3969998170393894388983600433295618092654837764),(1738,15089733919008555704326),(1739,9334863232799689334808),(1740,108207347384713895813505076),(1741,1035875747950215193),(1742,67704531880377345194516553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x367e1d08053072d 0x226d0c0d712b9 0x21526d1c415083e 0x367447348558876) (w 0x369e0bc81349b4b 0x95c37e4da98212 0x364e6c984608dfb 0x21ca65fc1c5197d)) (q (w 0x36ae47b8903173a 0x23246d6c2a710f9 0x220c5ce885c9b5f 0x36ae6d582a7110a) (w 0xe026d8c3e31115 0x27d463a82030466 0x1ae43368065194a 0x1d6c5388801124e))) (q (q (w 0x35bc0eb82690932 0x19647b890310e6 0x179c119cd7b1add 0x182c442888310ba) (w 0x4946d78065054e 0x22146d8887c80cb 0x15140324a71894e 0xe0410140659b56)) (q (w 0x8cc43e4d7b98ea 0xa9c53588851106 0x34744424dab8c36 0x14f429f8dab008a) (w 0xa9c4404d1d80ca 0x19429f8d1d1b63 0x23340338d289a3b 0x347446088bf1186)))) (q (q (q (w 0x14fc29e8dab0b62 0x2ae4404406780ca 0x366443b81d70eae 0x36ac033886b1062) (w 0x1e42032c0650a7e 0x8cc3e94067893a 0x43c6b142339aee 0x8cc47187d50932)) (q (w 0x1f6a119c2690c36 0x1f8425383e3008a 0x35dc3ee87d10f8e 0x129c3338818808b) (w 0x8cc02288e3120e 0x1f344d78d28808b 0x19402288c1117a 0x8ce6bb8862808b))) (q (q (w 0x194022886b0f8a 0x19668384cc808b 0x22f2266c4a707c5 0x13343ed48319aee) (w 0x11624780449573 0x2232364c6c91241 0x1143ee8d1d8542 0x72e6bb80450396)) (q (w 0x1d40c3897f1391 0x20042048d1d0fba 0x12641a888e91232 0xa8c15287c69a3b) (w 0x72c68e8d75008a 0x22120e5c351008a 0x72c48180450546 0x114151887c8397))))) (q (q (q (q (w 0x11624781cb1192 0x22344398bb107bd 0x1b220e5c8f7008a 0x72c446845315b6) (w 0x12743b741cb808a 0x186c12088b90b02 0x25ac49842418c06 0xd246668735127a)) (q (w 0x1ae44fa81cf0a3e 0xf7e25389a70b02 0x2adc2ec86171455 0xf7c3a7879f0c82) (w 0x2ad425389a70b16 0x1d0466643df8372 0x1d1c14a8d568c2f 0x333403687370e6a))) (q (q (w 0x185c35c89f503ea 0x22bc43981b907be 0x33b439a406d921a 0xa843ee818709ba) (w 0x126440089190812 0x23fa1efc4a7111a 0x355c13582c30226 0x1d1c4b583e1131a)) (q (w 0x1d0439b87350cda 0x1372135c90d115e 0x21cc036826b19c6 0x102447b84a707be) (w 0x1b624c88011232 0x61c135c73513f9 0xbc43ee849d18be 0x168468382a11396)))) (q (q (q (w 0x168c5d88b0510e6 0x200403689210c06 0x24642a0888d0932 0x214c47480450396) (w 0x3332036c8f71192 0x35aa0e5c6d70e7a 0x31d43a089270f16 0x9a40e58ccd0406)) (q (w 0xbde4d182f68397 0x72e44388790395 0x1d1c49e868513a5 0xccc1a586890d0e) (w 0x43c2de899d026a 0x1f1c204818700ea 0x220c443888b0fd6 0x564151887d10f2))) (q (q (w 0xf7e022806d0932 0x1cdc199834b07b9 0x7ac26e8b8d1392 0xbc445c8241093a) (w 0x250c49e82990536 0x1cd426f42418812 0x90620482690482 0x9021eec2a71971)) (q (w 0x72c44883dd14e6 0x220c443888b0fd6 0xa9c092885d10fa 0x17fc24c83df054a) (w 0x5620e5c04500da 0x72c44082a3054e 0x123c022806d187e 0x1b628e8920808b)))))) (q (q (q (q (q (w 0x13144dd41cb903e 0x242420486088483 0xf7e2968a0c87bb 0xc9a1f0c59914d9) (w 0x1d1c2a445418062 0x182616689dc8b33 0x16bc2e84617830e 0x16be0fe83a5083e)) (q (w 0xec2320c9491015 0x1e0c46543b183a2 0xa6a342c8eb11f2 0x35c06f83b1144e) (w 0xccc65146c984d2 0x4cc36a8a270e96 0xb1435f86c918ea 0x1d43c587970596))) (q (q (w 0x2b9245cc2690372 0x17ea498c2fb03b6 0x119a0d6c1ad035e 0x8c40fa498d86c6) (w 0x268e0dc807514b6 0x31d24d3c3ef0ba5 0x130c4c648999132 0x274e2618bca931b)) (q (w 0xde2515c06f195d 0x3072536c3e5001e 0xc0904ab58986 0x2b6e16781fa956f) (w 0x11a42368481099d 0x133e16686d08903 0x4c21c2c2cd0709 0x2a6a572c1350036)))) (q (q (q (w 0x2ea54dc1dd06b6 0x14a428d4b8d8336 0x1e6a5d8c5ff09da 0x160c3ca879903ce) (w 0x79e2ab84e90a9a 0x245a3caca6b10e5 0x34c202ec8f300ba 0x17e42334bcb8596)) (q (w 0x14a42824c1d8bda 0x184c3088cb2995f 0x2a6458384609973 0x9a45414a99927a) (w 0x6ac0d785209507 0x2c1e41c860706d2 0x338e26584c918fd 0x6841cb80590a81))) (q (q (w 0x292202cc3690c0e 0x1bd435f45418a66 0x6ac0ba8aa08deb 0x4438b4175840a) (w 0x3492524c00d000e 0x10243c44d1d8bfa 0x186c5644d2586a2 0x7741aa85149a53)) (q (w 0x6a429a89be83bb 0x1b4c5dc4d31835e 0x135424e84669aaf 0xa9c3e14d638692) (w 0x2eca524ca491ad7 0x29244584bb3893a 0x3400880071b33 0x36ce1f283789b57))))) (q (q (q (q (w 0x21046dac537137d 0x36e626284e49b6f 0x15f40d781a91509 0x1c4584a858a06) (w 0x201a6ddc00d0022 0x325c2924dbd8952 0x10240d781ab0bfe 0x21142ac88b1192f)) (q (w 0xd441a5876b0e22 0x212c3a384390692 0x446c9845d08c2 0x2124417800d000e) (w 0x288c1f88a5e9b7f 0x1d8c1a4837707ca 0x17141288257192e 0x4402288570aae))) (q (q (w 0x10241bf800d000e 0xba438484f108a6 0x1cba3b1c8530e4e 0x13740bb87631ade) (w 0x102400680070022 0x24f439a87270eae 0x1d1c3b58c968ec7 0x215c2ab84f510a6)) (q (w 0xd441998845008a 0x11846df85df0692 0xdfc278876308ba 0x2a845e083768ec7) (w 0x5d60d5800d02ea 0x5d43978d771b55 0x3400380110b62 0x1d8c420845306fe)))) (q (q (q (w 0x6a40ff8a8482eb 0x5d445841ff835e 0x5d600680070022 0x35aa3b1c2cd0f2d) (w 0x22c44158175021e 0x5d600680070022 0x210641582a3104d 0x2e0c4034a5f90a6)) (q (w 0x7fc294872f03ae 0x3400380110b62 0xbc468e480784d2 0x1cbc4218ca510b6) (w 0x16c451283491542 0x6ac00680070022 0x249c3838807040a 0x13543a087350e72))) (q (q (w 0x35ac4298a5f0812 0x1142102c8531056 0x125424c834701f6 0x1cdc4a58a7710ae) (w 0x11040d6860d09aa 0x1804204837f024e 0x9ec0ba872d10a6 0x4410286ff14be)) (q (w 0x214c6b5800d000e 0x49c09041759056 0x340088d6b07a2 0x4439688b1040b) (w 0x1274415800d000e 0x5d60ba8dbd02ea 0x32c40d683af0c49 0x1ce6220820b0c02))))))) (q (q (q (q (q (q (w 0x143a403c2f51701 0xcd2025c5110096 0x6046484a5f8df2 0x7fe29b81fe950b) (w 0x2e060d781a91b6d 0x1d3c33682690181 0x30200ec0df003a 0x6f44cd8747151a)) (q (w 0x745428a58951b 0x36dc06f8a8d0d12 0x5d441a81af0352 0x6a46da401d9b76) (w 0x744204a85835e 0x6a4654401d9b76 0xa8c38b4841835e 0x3400380111b76))) (q (q (w 0x7fc2ab86fe951b 0x1c00885b110ae 0x36ec0ba8835001a 0x43c58388449923) (w 0x1a3c0f8813303ae 0x30436a86d70d6a 0x1a40de80df04d2 0x32a64de81f0992f)) (q (w 0x1cbc13481d70182 0x6f40348c970a62 0x1d0c06f88410dfe 0x4400e8555151a) (w 0x5d441a800d000e 0x2f7c36a401d9b76 0x1f9a420c2690d9e 0x9a414180dd0932)))) (q (q (q (w 0x14c40ac8b06951b 0x6e44208a8c960f 0x1d0c583872f1702 0x3400380110546) (w 0x30a44224b07824e 0x1bfc1518743173a 0x16c458381ff1922 0x20d400680070022)) (q (w 0x1c5c00e8dbb02ea 0x292400680070022 0x19bc0f8401d9b76 0x2c1c506806910b6) (w 0x1cbc4d081d710ae 0x1d0c0dc8a491406 0x4400680070546 0x2a340348ca882eb))) (q (q (w 0x26840eb8857160e 0x6e40ba85310e5e 0x1c52482a30e86 0x1f9a0bac011001a) (w 0x278c16681ff8922 0x3740ff47e78372 0x3f4120872c83ff 0x22e442d8133109a)) (q (w 0x7441e8849105e 0x34008800700ea 0x1b5c4a1868f03fe 0x123c42b87e70d9e) (w 0xa9c399801d107a 0x5d438a82a30e86 0x3400880070dfe 0x215c4d0872e82eb))))) (q (q (q (q (w 0x1d0c0ba848f0bfe 0x1c00886ff0546 0x5d600e883d001a 0x82c39c84bf0c49) (w 0x6b63008441035a 0x6b20ffc4c50409 0x35dc39681ff091e 0x20f4620872f1b56)) (q (w 0x5d45428715003a 0x76008800d000e 0x349a0bac12108d5 0x130c62241ff85fa) (w 0x4400e8716840b 0xb4200ec00d000e 0x5d2105c2551076 0x22c2120c4c50c0a))) (q (q (w 0x340088007003a 0xb463008466803b 0x189609a8181101d 0x148428d82490b59) (w 0x1d5c3cf85508a37 0x4822a8c6e1124e 0xcac194846d054e 0xe9c1d983ad166a)) (q (w 0xb4239cc601003a 0x1ce445847e7898a 0x203e2988ba28e73 0xa8c3a18b9d0e5e) (w 0x14dc4eb482f865a 0x212615387169077 0x29dc48985d91131 0x1bfc2ab81b90db2)))) (q (q (q (w 0xcb42d886271076 0xcac22880d3074e 0x2cd236cc01d064e 0xecc1d683a7054e) (w 0x1c6424c80fb003a 0xcac19384510db2 0x33bc458801d04f6 0x741d383ad0766)) (q (w 0x1cbc29885208db3 0x216e19681cf03ae 0xcac193828d08a1 0x18342fd8275003a) (w 0x17f436c87430656 0xe9c1d683b30f0a 0xa6a146c32d003a 0x1b0c1378bc708ae))) (q (q (w 0x6d40dd89d50cbe 0x161c28984f706b6 0xa24493899f0dca 0x29dc3c987870f1a) (w 0x203c397828d09d2 0xc7437785fd10b6 0x20ec37f85570652 0xc9c67786270f0a)) (q (w 0x1ce45c485b1065a 0x741d983a7075a 0x1cbc2ff880e851b 0x29dc3c3899f151e) (w 0xca4146871b0c1e 0x189c3c2883b0dfe 0xe9c1d683b319de 0x16c4196801d064e)))))) (q (q (q (q (q (w 0x186c298893e851b 0x129c1fd871b072e 0x1d0426c84df093a 0x2f740c38bed0d22) (w 0x123c0698b950e66 0x1c643c28451159e 0xca419385b1051a 0x33bc39c8b890656)) (q (w 0x741d383ad0766 0x2b6a146c6d90e86 0xa641d881d110f6 0x6ec2ed860f0536) (w 0x18cc489890f036a 0x250c2ab88a914ee 0x1a2434386ff1296 0x2e8c087884d0a52))) (q (q (w 0x2e546bb872f0bfe 0x123c228871901a6 0xca418e86ef065a 0xc9c1958acf0e66) (w 0xeb439c8b89051a 0xc7600e83b3074e 0x18cc0da88e518f1 0x22a435a82e914ee)) (q (w 0x1024344868d1296 0x126c0aa86250aae 0x14a437f80450e32 0x1bbc1968ba3021e) (w 0x1d413d837f0652 0xc9c1958acf0e66 0x2f7439c8b89051a 0xecc1d383ad063a)))) (q (q (q (w 0x1cba18ec5ff003a 0x1ccc18e84579aee 0x2e241958327159e 0xecc1d383ad0e72) (w 0x214218ec28d003a 0x18962aa855717ca 0x3ea36cc21d15b9 0x124418e84511092)) (q (w 0x1bbe00e83270656 0x1c643078625129d 0x17fc28d8529008a 0x1c6c26684a70e5e) (w 0xca4193832d0b62 0x102439c8b8906fe 0xe9c1d686ef17ba 0x146e146801d0766))) (q (q (w 0x1dc439986891099 0x1ce45c480d301de 0x741d983a7075a 0x114418e8743051a) (w 0xc9c3cb82cd002a 0xecc1d383ad0656 0x155c18e8743003a 0x333c6ba8732802b)) (q (w 0x275c294872f06a2 0x16c4313801510a2 0x1bbc1958327065a 0xe9c14687391712) (w 0x5600e83b3075a 0x186c2ba852919a1 0x146c00a8719008a 0xcb42d8831d0dde))))) (q (q (q (q (w 0xeb439c8b89064e 0xdfc00e83b3074e 0x311a00ac8b1051a 0x176c22f428d8986) (w 0xb9631082e4863b 0xaec0fe830505dd 0xcae42389d68577 0xbc1cd445f872e)) (q (w 0x140411383c7038e 0x10e45e3451b93ae 0x75433083b10746 0x29dc4b985c08c4b) (w 0x41c50c45c18aae 0x1c6607884508ddf 0x114238dc0d70cad 0x326201ccc2b0072))) (q (q (w 0x18ba39cc99b1296 0x14b42ea480f8bb2 0x35c0dc8d44908f 0x226652181f490b7) (w 0xf8245cc0751aa1 0xa8c44843e186de 0x1841cf48e590ee 0x241c6bb88cc873f)) (q (w 0x23964728920921f 0x25ce0eb84e91511 0x29264c98d77177d 0x3741668d7d0509) (w 0x123c4918491100a 0x182c01c844111be 0x2924134837f0362 0x75c4c381f0950b)))) (q (q (q (w 0xdc0e68529120e 0x29243058a8501a6 0x1d413d81b104d2 0x75c5c18822930f) (w 0x30a44a1890704d2 0x37416682870d9e 0x124424788051246 0x1f840d88987119a)) (q (w 0x28844d0891c930f 0x237c4c98ac70c9e 0x9a40eb829b021e 0x2a161bf8c29120e) (w 0x348c47d8a211901 0x1d5c14180d301be 0x1b84134899b0d6a 0x6c46148a850dba))) (q (q (w 0x2e0a542c37f0fc2 0x2b1c5108823197a 0x9a40eb89af11be 0x12646148805120e) (w 0x23b43f08a851246 0x29424d7c37f130e 0x2a160878a5183ae 0xc6a511cd631445)) (q (w 0x22a40bb86dd0412 0x24742ab821d126a 0x30fc47d828f0392 0x241c13d81b11882) (w 0x56449188cd1aee 0x233413d8d77120e 0x284c0f841c98fc2 0x37c22883b1065e)))))))) (q (q (q (q (q (q (q (w 0xa0c16280d301ae 0x1d44cd87390432 0x1cdc511420984d2 0x1d420482090e0a) (w 0x14cc67042098882 0x28fa10ec60b0072 0x126440280dd030e 0x22dc48a82091246)) (q (w 0x87448e840900ea 0x22440e488df0882 0x6c44d788cd1492 0x261c47687e104f6) (w 0x9a452641c99242 0x87619e8afc8413 0xa3e05e83eb0165 0x87460b48b78326))) (q (q (w 0x75c1a88a46843b 0x248453e81c8926b 0x261e27485cc8393 0x15d20e4c1c911c9) (w 0x12345364575806e 0x152a472c4e5090a 0x2ea4236847b07da 0x11a24d7c6070882)) (q (w 0x1a2a509c3ef07e6 0x290c52d468b80ea 0x122c0044a2380ea 0xdbc5514a43892e) (w 0x32c0b54a4d8c0e 0xb3414340cb818e 0x11145d34a6d81ba 0x29f616283b0888b)))) (q (q (q (w 0x2a26167855f0c65 0x1bcc33e82730ca5 0x33e414c4273866a 0x75c65e829a8cfb) (w 0xeec19b4a8d84d2 0x261e0dc89868777 0x32ba551c4bf1435 0xcfc38c4adb89da)) (q (w 0x1f940eb89a48e33 0x14645d849a589d2 0xca228cc4ed177e 0xdf256ec0370192) (w 0x2c0600180811602 0x126a583c57119f9 0x1fb25c0c3a5075e 0x2e2643487ed8a6e))) (q (q (w 0x25f23b2c4a70ec9 0xd8c004497d97c2 0xf1463f4abb9576 0x2e9e23d83e7172b) (w 0x2ec6212841b18fd 0x17a4246833d1075 0x3b6076813e97bf 0x21aa5f0cbf11605)) (q (w 0x29da5f8c1f303ae 0x31e6307892f12da 0x31fa640c6011889 0x31342924c91891a) (w 0x31364b084da8a4b 0x202264bc9130535 0x10ec6314c9985fa 0x321a631c27113aa))))) (q (q (q (q (w 0x321e5f78d070992 0x2172654c8750bfa 0x209c6548caf9836 0x132c63f4ca990ea) (w 0x263c2e3848916ca 0x345c176857b15e6 0x32a443a8ac70932 0x24ec1b7853c85db)) (q (w 0x2bcc2448c7f114a 0x209c176856f0616 0x32a42208875158e 0xbb643a85fd190e) (w 0x21d42fe8d071a59 0x35a408787c48617 0x1684435887514d6 0x21a4176886507e6))) (q (q (w 0x229a2bdc8751a5a 0x1f122e3cc5f0e6a 0x20242e38c8794d6 0x219c2bd8b65093a) (w 0xbc41768865091e 0x341a176c8750616 0x17f44138d2d195e 0x1392176c2ed10ea)) (q (w 0x1a1a185c30f07d2 0x21aa2bdc1311996 0x14c408388691756 0xa9c30587c50a6e) (w 0x21c430082ed10ee 0x2cdc5f045c78f52 0x2c0c3ad892703ae 0x218c2e38808966f)))) (q (q (q (w 0x1e742a88c128b8f 0x1474404479d83ae 0x21dc42e85c710ca 0x2bdc43845c785da) (w 0x1141768877099a 0xbb62e3837f10ea 0xbb44358a6b02b1 0x12bc40442ed90ea)) (q (w 0x3f41a4899c9757 0x110430083d108ce 0x22e444e89c897c3 0x21c42048be1093a) (w 0x180422085c700ea 0x3ea44ec2ed10ca 0xde45048ca98006 0x18042368c230f82))) (q (q (w 0xd245934caf8882 0x267c435886909d2 0x32bc07e8a570d0e 0x227461f8af70912) (w 0x1fa40c3837f024e 0x21d417688650b8e 0x333e1b983589997 0x332c233849d09b1)) (q (w 0x3f452b86910e82 0x30fc57b8489195e 0x49c0c38441113a 0x18042e3837f10ea) (w 0x321c3f482ed10ca 0x249c3aa883685db 0xbb424c88748b8f 0xbb4247886685db)))))) (q (q (q (q (q (w 0x18845d842ed90ea 0x2b042498486906f 0xf246118c7e890f 0x4b40698a8b0882) (w 0x2a8c4048179020e 0x124e3008a6b0f8a 0x130c146800502e9 0x14cc2428c7f068e)) (q (w 0x2a2c2208ac70792 0x29ac3e2812d01a6 0x20220bac37f0c02 0x124c07e817502f2) (w 0x121a0baca6b0f8a 0x2b04648428d832a 0x13145de43c9890a 0xbf414d88770bc2))) (q (q (w 0x30fc4358ca703ae 0xf241878809020e 0x5d4343899f1286 0x1f1403a828d0fd2) (w 0x2fc20bac85d14d6 0x1dd443486b91882 0xbb430785c30b82 0x13942428bb0851b)) (q (w 0x95c3d283c98336 0x1f1403a828d090f 0x66c3d2428d94d6 0x124e1fd840d09ca) (w 0x21a42ab848715a1 0xbb414688611882 0x1392146c8710926 0x3242243c647106e)))) (q (q (q (w 0x170626384938982 0x292443b819b090e 0x2d9a243ca6b0f8a 0x13cc0da843b0c4a) (w 0x257c343834b0666 0xee44ce85bd1132 0x202463f817f1456 0x217c24e84c70982)) (q (w 0x13ce087807510da 0x10cc34f83e51935 0x139440483c502fe 0x191c178830f0bde) (w 0x310443484f30c9a 0xbb46bb810f10d6 0x292443b807506fe 0x1e9412b8a6b0f8a))) (q (q (w 0x2e52279c871090e 0xb4418784e507ca 0x1934323895b0c42 0x13cc43242d1898a) (w 0x121c3d282d1081a 0x1f14524887710e2 0x12443f4448794d6 0x16fc3ba869100e2)) (q (w 0x155c087840d04ae 0x35dc4358c4110d2 0x1c61768a6b0f8a 0x1c43d284930791) (w 0x21ac2cb85a110e2 0x1c653587c51aee 0x1104246898d18fd 0xf264318a690c02))))) (q (q (q (q (w 0x249c5358ca70f89 0x21ac17689590f3e 0xa341e4449385fa 0x21a21e4c5b10926) (w 0x12741768c4118f2 0xf2440444939012 0xbb40f3849d0793 0x127464c86ba89e7)) (q (w 0x342c43181d7051a 0x16c430084f310d2 0x2f143f3428d90d6 0x13ce26285f118b2) (w 0x192a2dec30f09c9 0x283427983390616 0xc2e26286011a16 0x111c5d883c50865))) (q (q (w 0xc3c2d0851709ca 0x13cc0ba864b0a7a 0x180416884c5141a 0x359c65344f390c6) (w 0xbc465388088a2f 0x1e9403781468b7f 0xe441c78245171a 0x26343f385ab0692)) (q (w 0x249c2df87910be2 0x9344358b030eb6 0x28346138c2910e2 0x29ac3e2886909e6) (w 0x18041688581098a 0x310469c830a828f 0x51e30082d1028e 0x21c429c817510c5)))) (q (q (q (w 0x5d6300860b051a 0x29ac3e285390465 0x21a43c081e6849b 0x5d4432824d10e2) (w 0x8ca126c2ed10d6 0x29ac3e2824d0a6e 0x8ce435817510ca 0x26fc60b89ff0611)) (q (w 0x249c3cf86450b02 0x202417e84bb0caa 0x1f14176860f0852 0x342c2f585e914d6) (w 0xbb43138d0b17be 0x8cc6bb886303ae 0x21944358a6b0f8a 0xa7c404424d82ea))) (q (q (w 0x2a94404428d83ae 0x1604581875b124e 0x21c4214848d140a 0x218c1268869051a) (w 0x219411981d71aee 0x29ac31387c502ea 0x21a20bac86b05da 0x252c4b58a770c7a)) (q (w 0x3334119c7370e6a 0x8ca126c2ed0c1e 0x2e22119c2ed0c1e 0x8cc26a83fb14ee) (w 0x21aa146c2ed0c1e 0xb461a483691662 0x62c50c840f14b9 0x218c6b88d928317))))))) (q (q (q (q (q (q (w 0x21ac5508c2910d2 0x73c0eb83490bbe 0x24f45b3846108ba 0x217c39b87350e8e) (w 0x21cc26a810f10da 0x194c05f882e8613 0x1241cc86f300f2 0x13dc27a81bb065e)) (q (w 0x155c2748aa70e8a 0x75c4348349107e 0x21ac29b8d751536 0x10244318c29141a) (w 0x62c3d2830907f6 0x1f1408785fd10be 0x299c43982ed054e 0x18a2184c865017f))) (q (q (w 0x1e1a185c5fd15a6 0x219a279c7931866 0xec2184c3090922 0x2e9c423462584de) (w 0x209c2cb84eb016a 0x20de6bb8d1e905f 0xc24438882f10d6 0x21cc15387c510ca)) (q (w 0x16fc5718b028613 0x338a417c943133e 0x13ac05a852d1522 0x197a423c8270b2e) (w 0x1b0c02183550052 0x9c410986c70a26 0xa6c34581f30bc2 0x250c4cf86b50e12)))) (q (q (q (w 0x1a1c34682f305f2 0x218c03a8a570d3e 0x217c08381d7184e 0x211c43585b110da) (w 0x51c43388090302 0x1f12014c8730612 0x62a014c0290f2a 0x20243d28513820e)) (q (w 0x1934311849d04b6 0x21c42fe88270c92 0xc240a388670052 0x226643987950f8a) (w 0x25a462380cb0241 0x182c5ea84668197 0x22762fe864b0be2 0x227424e85131011))) (q (q (w 0x14c4563451390e2 0x1dd43488a5710c6 0x218c3a68868913b 0x41c44e8b6f196e) (w 0x132c40485ab0302 0x1e9412d86230c96 0x22642c082450a26 0xa443885fd104e)) (q (w 0xbb4184814710ce 0x9443ca87c510e6 0x2242e24245861a 0x1ad417480b10dfa) (w 0x22603782570cf6 0x295c4358c2910c5 0x224370868d0b7e 0x9140148871081e))))) (q (q (q (q (w 0xc240a388670302 0x1e543e2810710e6 0x226413830305c6 0xcbc0f6812f1515) (w 0x2d745f980b18b8a 0x1b74370874705d2 0x21ac4348ca70aae 0x218c17685310a6e)) (q (w 0x2b1c083818114ae 0x51c433802910e2 0x21cc18487950f8a 0x2bc22488a4825f) (w 0x2e404980790e86 0x218c09783fb017a 0x219c0c0824514ae 0x41c4398309028e))) (q (q (w 0xc1417887950f8a 0x2243d280970326 0x24ea049c8270606 0xda402880af0bea) (w 0x2f405c886300f2 0x22e2097c3fb0812 0x30a40658863093a 0x16fc435812f0882)) (q (w 0x25c04986871286 0xb8c04487a50326 0x17f44138303060a 0x604122802910e2) (w 0x21cc184814710ce 0x2263ca87c5020e 0x1d445c849d17c1 0x18341058ac28127)))) (q (q (q (w 0x155c41782f30b8a 0x14dc4358869194e 0x267c1748ac71852 0x1a1c346894b1286) (w 0x5542fe886d0d12 0x41c049886305da 0x21c43ca87c50302 0xc240a388670052)) (q (w 0x2c427b40cb90e6 0x2c63a7877509ea 0x17ec310849718fd 0x2c4493829b04ce) (w 0x13bc27481d70aae 0x229429b886b10d2 0xbb42208ac71852 0x24c43180cb0bfa))) (q (q (w 0x219c0c0802910e2 0x41c4398309028e 0x9ca049c7950f8a 0x7cc5b881b500c6) (w 0x16dc5c18bf316ba 0x13cc49386b90dca 0x155c31987930f1a 0x14dc435886903ae)) (q (w 0x21b442f8ac71852 0x8bc431810705da 0x64c18d82c105aa 0x1024203840f0f4a) (w 0x21c441380890126 0xc240a388670052 0x9143ca87c510e6 0x284453b40299012)))))) (q (q (q (q (q (w 0x21a407e860d0262 0x14dc61483d1127e 0x1364431849d114a 0x110417685b113fa) (w 0x41c4044063958e 0x18e6a580628113 0x188423f838d043d 0x2a2c5c28ce3088e)) (q (w 0x17f417686271856 0x18a049cac70882 0x61c044809301a6 0xa43f482a70f8a) (w 0x18e439814710ce 0x9bc2c98749179d 0x20bc14d86790c1a 0x15ec11e8943133e))) (q (q (w 0x21a434f868709d2 0x14cc069807514ae 0x2b1c049808910c6 0xbb431c886d0c9e) (w 0x1f1401487e9030e 0x17f40a38867054e 0x21c4423886b03ae 0x1f12014c87300c6)) (q (w 0x30fc43582a7106e 0x18e014886510e6 0x18e4243858100e1 0x21cc031802910ca) (w 0x10ac2e084e480e3 0x95c65a40898336 0x1abc04487a50127 0x21a40318871105e)))) (q (q (q (w 0x21ac0eb85fd1a16 0x1f1403888631852 0x2d8a058c87314d6 0x1394357830f133e) (w 0x1bc263841303e6 0x12343d28c7f04ae 0x21a403188710112 0x21ac0eb85fd1a16)) (q (w 0x1f1403888631852 0x2c4310887314d6 0x18c43880bf10ce 0x304a014c02910ca) (w 0x1e7c3cd89270e4a 0x10b42ea8581191e 0x14e450c87a504ca 0x1e745b388710d0e))) (q (q (w 0xbb4614886b03ae 0x43c0148877094e 0x18e43982a70f8a 0x21ac61f824d10e1) (w 0x129c03188631aee 0xa9c3e2802910ee 0x14cc305406390e6 0x13d4273805080e3)) (q (w 0x21ac20486e510c6 0x29dc0f3894f0f1a 0x226176860f0aae 0x21dc0eb80a91011) (w 0xa9c3e282ed0052 0x30fc43940b190e6 0x2fc058886a817f 0xb4429883968163))))) (q (q (q (q (w 0xfec204899f10c6 0x253c3c3832f10d6 0x155c53b808903ce 0xbb430780b110e2) (w 0x2194014887710e6 0xd24146408980c6 0x1d34435886112ae 0x10244a5875510c6)) (q (w 0x18f426a87990f36 0x21a403888710466 0x21dc176860f0112 0x18c43286010052) (w 0xa443b8bab10e6 0x1e7c2e3879a80c7 0xcbc54540898c7e 0x199c40440b181a6))) (q (q (w 0xb8c2cd857e817f 0x335c49640cb85aa 0x51e12a85c4825f 0x4be253810f025d) (w 0x2fe01480bf10ed 0x18c4338c3f02e9 0x79e439802910ee 0x79c43884930791)) (q (w 0x21dc031886702ea 0x2fa031c8730052 0x21dc03188650f02 0xb5c10740298052) (w 0x120c2fd406384ba 0x2fe06380c908d6 0x11f44d780cd0bf5 0x181c22080bf08a2)))) (q (q (q (w 0x181c1f040bf89da 0x3362b489c28193 0x352c26f41758a96 0x2fe00280be83cf) (w 0x82e223847f06f1 0x83e479805d06ed 0x24ea10fc6071889 0xfa41f2823392b6)) (q (w 0xcf42fa883a847b 0x1b346404245982e 0xf94640424d878a 0xebc25f8cb084b7) (w 0x9ce20789b884bb 0xa363028c1b1a0d 0xb46257818109b9 0x177c23383490a1d))) (q (q (w 0x9242904305886e 0x181c1b484ed0a56 0xe62124c5a90b5a 0x2045ec430980f6) (w 0x132c30289ca8793 0x149c06443e18b3a 0x11cc061843e8193 0x10ae3028a148187)) (q (w 0x272221bc375181d 0x11b42358349093a 0xf440638328887f 0x3152224cc811892) (w 0x1a3c09b4473895e 0x120e0058ca888ff 0x1822243c6210671 0x37c38d44938c1e))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c06e87f289e7 0xcd2289c86509eb 0x1a1448d4335803e 0x3fc0828a168a43) (w 0x416075829281ff 0x15a62828a53064d 0x7142bdc0150e3d 0x7442745698ad2)) (q (w 0x164e01c82928aff 0xb962d082e5001d 0x120a2d4c54b0a01 0x16b622184510916) (w 0x152c2d483c315b5 0xeb21e1c52909da 0x71a2dbc0e701e2 0x66c55a45bf9602))) (q (q (w 0x150c5bf8a168b83 0x146629485188b8f 0x6a42b385350a05 0x7600e884f035e) (w 0x6be242848d0f09 0x15fa304c269139d 0x142c28c460d9a62 0x6a60d48adc8a33)) (q (w 0x36e231ec201176d 0x131c699463f8332 0x8f6265823c8ccf 0x96a119c4cb0465) (w 0x9a4020425b87ce 0x1660d580588083 0x35320d5c3211095 0xc8408846798302)))) (q (q (q (w 0xc862548d808223 0x23a339cc230ce5 0x266c08b408f82f6 0x5ee120837a822f) (w 0x332120c54905ed 0x18846b640cd8676 0xcee4d48a0485ef 0x15ea1bdc41907f1)) (q (w 0x183c53b467b8012 0x1b365a881ee8d0b 0x2b2238dc2cd12ed 0x238a38fc56715f6) (w 0x6c2e647259062 0x278c0f88841003e 0x13a413481d70cde 0x1314623401b8372))) (q (q (w 0x14cc56347438c0a 0xe241dd83868e93 0x1d3662188208777 0x1b5a3aaca750fbd) (w 0x75c54a477596aa 0x1d2462087b9120a 0x13923c0c1b911f2 0x8f42de4795847a)) (q (w 0x2aec5e28c2d0c9a 0x3124305848d090a 0x180442b888f1902 0x345c17745bd898a) (w 0xf14272479b8526 0x20604080ec8f4b 0x3b64828d771195 0x2223dcc5811409))))) (q (q (q (q (w 0x1b6c14e47c58b06 0x123461646db952a 0x1a2c3c085c104ba 0x2ccc14d86e10d6a) (w 0x2374151887504d2 0x29d43ef837f1aee 0x1e060eb850b111e 0x1b8403487570081)) (q (w 0x6e4337829b03e2 0x248c43a88f904d2 0x18042de82a31a16 0x75c4478a750fbe) (w 0x1023f4c7811196 0x1b744cd8c7501be 0x202637087570d6a 0xa6a176c2a305d9))) (q (q (w 0xbb413488279012 0x29d43ef8d0b11f2 0x1e0446581d7111e 0x75c5528820905f) (w 0x17f449187e911ba 0x16c45ef47e9905e 0x23e441787811196 0x21d43f482691012)) (q (w 0x29d43ef888f0546 0xcf401685409063 0x23e44658521182e 0x9a440488311236) (w 0x17ac3f482a310ea 0x1f7c268882f0bd2 0x2ccc3c0888f14ea 0x2412290ca750fbe)))) (q (q (q (w 0x200a3c0c5211852 0x248a3f4c0dd0922 0x82446e85bd0e9a 0x1fa463a86cf1286) (w 0xbb447c82690372 0x1484482888f1882 0x29d43ef87811196 0x14860eb8cc885db)) (q (w 0x1da1bbc3771745 0x1de0f881ef04ae 0x7be08784a70f39 0x232a185c5970615) (w 0x2e22dec905099a 0xcf428d40ad815a 0x136205cc4ed1aa6 0x1fc228dca171912))) (q (q (w 0x1d44c8474d96e6 0x4c413681368f03 0x127c57884de84db 0x177c6b8479d89b2) (w 0x20be1a58b688fd3 0x250c49e8a550531 0x110422483589063 0x1ace35986fc906f)) (q (w 0x17d457e802f137d 0x178c3988b26908f 0x16fa398c9350bc2 0x275c22f8227078e) (w 0x27621e3cadb17ca 0x21722dfc7370bb6 0x2f0410740298052 0x127c21c89829097)))))) (q (q (q (q (q (w 0x21761e689d6909f 0xff426e485f8a02 0x13541de862a87fb 0x21860848460877b) (w 0x2e2431c55f028d 0xebc24340b98a56 0x2761f8809c890f 0x1b32432c60f136d)) (q (w 0x1b360e889270d72 0xa2169c2d30051 0x3ac5bb42e185c2 0x21a601280e490cf) (w 0x21ae30186210c95 0x21b60c084a91171 0x10da438c4cb1635 0x9c43124873823e))) (q (q (w 0x143628683608c4b 0xbb243ac2a30051 0x266c38d8877891e 0x9a40eb829b0dba) (w 0x30a44804899821e 0x1ffc3ed8899113b 0x231c15388751133 0x12345cd493f8922)) (q (w 0x24fc46c89d3090a 0x1324243493f918e 0x20245c1881c92bf 0x1b1a4bbc26903ae) (w 0x25dc44e498380de 0x25de3008d0b11ea 0x305c4df857508bd 0x24741b08349067a)))) (q (q (q (w 0x342c2f485eb0bfa 0x202439488f50a6e 0x9ec0eb829b0dc6 0x236444e810f04d2) (w 0x15d647387db12ee 0x264607a80e90af5 0x21d4153893f0ae9 0x314c4c74575918e)) (q (w 0x11e2b780471496 0x11a49fc1d7104d 0x202447d40478bfa 0x43c0eb89bf0536) (w 0x237c48381c904d2 0x99421685e49353 0xe722f2c4a70f62 0xcf460b8541005a))) (q (q (w 0x33ec19d47b18a72 0x1264228842d120a 0x202406987b30ff2 0x1ec42f28c751ac2) (w 0xd8422e83490bb6 0x1a3c394879f1432 0x1b7437189271336 0x17a4614853904f6)) (q (w 0x9a4253864f0bd6 0xdc2a04361821e 0x14e419e8c17137e 0x1bde1b086f68bcb) (w 0x30a44778d8504d2 0x193c2f485eb0bca 0x43c37b47b184f6 0x193c2f489a904d2))))) (q (q (q (q (w 0x15d429c8c29141a 0x310c40c46f790ea 0x26a437b8361135f 0x30a4506864f0bd2) (w 0xd8643a85750a72 0x27a412889fb0035 0x9a40eb8b7d1012 0x17941b088d111a6)) (q (w 0x28342f485eb1352 0x14e413d8c290c9e 0x260a1b0c8750aea 0x151410b878b0566) (w 0x19bc404801b03e2 0x9a40dc8b9d16fa 0x92c66f421783ae 0x92e18685cf0bae))) (q (q (w 0x3292159c8a10ddd 0xd8237bc2691012 0xd862ba8539158e 0x2042450cac71175) (w 0x23040eb80a98152 0xc4c065498386c2 0x2b1c09788ba8197 0x1a1c67688a0825f)) (q (w 0xc6c13287ad1432 0x32c09782f1052a 0x1fc4313883509e2 0x346c134860f1366) (w 0xa562e58c308197 0xa5418d82f1025d 0x2fac276859b05aa 0x346c05480cb117e)))) (q (q (q (w 0x183c4d987f11306 0x15d4134883504f6 0x1462054c36110ea 0x188467740cb8b2e) (w 0x15ac1818cab18c2 0x8d42e785d51522 0x4be29985fd106a 0x1b5c3478bed1141)) (q (w 0xb543f880dd0e36 0x204214ac269106a 0xc6c13287ad0566 0x122c67742b384d2) (w 0x1c6c41987f1084e 0x41c2eb899b0d3e 0x20442b586dd0302 0xbc41868303194a))) (q (q (w 0x167c2ce82950566 0x32c46081d7025e 0x9a441a88bf0a66 0x2d0437b412f919a) (w 0x165c2cf88c105aa 0x12740b94295906a 0x41c05984eb0142 0x204404b88c10302)) (q (w 0x20d417883030dee 0x210446040a184ca 0x17bc16088590406 0x1a40508cab0636) (w 0x99414a826900c2 0x20440c08b208143 0x1bbc40840a18142 0xbc432d88108167))))))) (q (q (q (q (q (q (w 0x35c06f83b10636 0x31d45e583930582 0x1a8c4cd86df0406 0x1eb413280a10d42) (w 0x9a446188930166 0x2c32050c1b9119a 0x2d6c2758ac707ce 0x8544608d1b016a)) (q (w 0x266c4cf8bcb0726 0x134405086890d0e 0x6e44668269106a 0x358408388108143) (w 0x2a409780a10fe2 0xd842ba82a704d2 0xfa467740a190ea 0x122424a85cf0bae))) (q (q (w 0x11429980630ace 0x2ce45080a9906a 0x14cc4608217117d 0x2a445d8ac70a5a) (w 0x2844658047119a 0x15d443a8361106a 0x20245c18810808f 0x230445f826903ae)) (q (w 0x2b1c050cc3f0a66 0x4be2ba88751176 0x30a4305860111a5 0xb04125831a852b) (w 0x2df400d855504a2 0x28343ea8cc1173a 0x1792125c5391852 0xace03885e90bd6)))) (q (q (q (w 0xb565e586d318d5 0x21d413d82b30fa5 0x15d415380470f9a 0xc4c12587cc8627) (w 0x15d443a82a7008e 0x17ac2f287d2808f 0x9ec327824b0bd2 0x14c58b424b8f9a)) (q (w 0xc4e21489ab013e 0x230445f810f127d 0x30fc2fe8071025e 0x15d4134824b119a) (w 0x26a21b0c2a710ea 0x193c5068ac70bd2 0x92c1b085391852 0xd8615388750aea))) (q (q (w 0xfcc42882171871 0xc4c1cb87ed0676 0x11ec29c8c29091e 0xc4e2468bf70852) (w 0xc4a0bfc17f0259 0x2382189c539158e 0x75c14d88090566 0xcee087826904f6)) (q (w 0x233c19d8c2911c5 0x92c189833b8f52 0xa9c43a8575008e 0x12443f8431386c2) (w 0xa6c36e899b0e36 0x2a446088cb03ae 0x22f4134810f187e 0xa9c023824b0626))))) (q (q (q (q (w 0x92c09788750aea 0xc4c15388750aea 0x2a60dc8a6c808f 0x202414d810f1141) (w 0x4be45f826903ae 0x2044053c0a71885 0x2a44c08c428497 0x22f40ca87f11022)) (q (w 0x23041ef88cd0496 0x1dd2054c8bf025e 0x20cc06e871b020e 0x6540cd87f11022) (w 0x1c6a097c26902ee 0xc4e13480dd19ee 0x34ac4504361820e 0x14660eb8b8289d7))) (q (q (w 0x310c46680cb1182 0x1eb427586871286 0x5dc1b087f10326 0x4bc45e881104d2) (w 0xa9c02380a10152 0x232c05080b28153 0x43c6b040a18152 0xcec5ce88d30ff2)) (q (w 0x2342054c7a904d2 0x26a405488e10f62 0x1ea461484ef141a 0x155424784990a72) (w 0x193c18a85e70c6e 0x7418a861c8153 0x9ec15940a98152 0x2062065c0a10167)))) (q (q (q (w 0x30a43d8851d042e 0x1fdc10b87f88567 0x234410b829486c3 0xd840ca833b0566) (w 0x13bc50689a9059a 0xa5629c8ac71852 0xace47c82171209 0x80c3678943135d)) (q (w 0x1c6a1b0c269042e 0x65436e87f71336 0x1ec40eb833b0536 0xd844688d8511de) (w 0x13bc50689a904d2 0xa5429c8ac71852 0x2b1c27789a90566 0x2a40658c29141a))) (q (q (w 0x2860508539008e 0x2a62eb8cdf0b9d 0x32e29c8a0d0fc1 0x8bc25886090f7d) (w 0x158400d80a9058a 0x1f4c5ce85550ac6 0x17a42f581d70bca 0x183c614864f0faa)) (q (w 0x14e43eb812504f6 0x1f3418c80cb0c72 0x2a615380470142 0x1f4c2f38abf1739) (w 0x1f7c6cb861d0c9e 0xc543e1827b0152 0xa9c05080470f9a 0x32e56387ce8153)))))) (q (q (q (q (q (w 0x2843e685390152 0x176c4f640a1854e 0x21d2054c4a70e42 0x355c53640a18142) (w 0xace0ca8898852b 0x246c0eb86431201 0x266c4a1871b0536 0x9a45fe86890d0e)) (q (w 0xc663ed810f0052 0x34ac3438ad91139 0x64c40e87b50952 0xacc47383190ffe) (w 0x1f6c151802902ee 0x28402388c7054e 0xace3008d0a808f 0x236218cc269127d))) (q (q (w 0xa8c014804712ee 0xa9c05088c70fb6 0x28609581f0808f 0xcee62189cd125d) (w 0x15ea1b0c0471231 0xc260d083690612 0x20409f807b0af5 0x18142648a1a8103)) (q (w 0x15d61b3839689d7 0x2e122cdc0d517f1 0xd8c10244eb89d6 0x9861308b06840b) (w 0x5aa0bdc17b08cd 0x80404c82e302a6 0x54e01683ac8133 0x14a427683cb15b5)))) (q (q (q (w 0x2f9c456416b838e 0x13b431485810812 0xf345f242e38a52 0x14a427689e1068a) (w 0x1c2417482e28797 0x167617688ea85c7 0x8ca2e5c1b91151 0x2e92119c5a106de)) (q (w 0x17d4233846d0276 0x4ee2ff805106d2 0x11b6308849f12a1 0x12743838ca11901) (w 0x1024342894f0f1a 0x1a6a2f2c60f0aae 0xd2c16782c704a6 0x27e42368a2f0662))) (q (q (w 0x10240c388b51462 0x1e72163c55700ea 0x2ecc4ce45e784da 0x1d421f80fd1172) (w 0xa2304c409087f 0x60452b46298042 0x21b2327c8cb1042 0x1264289465b8212)) (q (w 0x65c537451391ba 0x5dc4e084dc8d43 0x221c16387ea8d47 0x220c3e3887910fa) (w 0x41613b8104858f 0x5c213bc06f16d5 0xe4c6844171893e 0x1ae43368b390862))))) (q (q (q (q (w 0x1d3c06b80df124e 0x9a40dc87790412 0x330449180290aae 0x310447d80450546) (w 0x30a44668915024a 0xeac2e587048dbf 0x310447d8cc10aae 0x3032377cc29119a)) (q (w 0x304437bc6c50ece 0x1d3c382876b0d9a 0x328c2e582cb058a 0x10240dc85570f2e) (w 0x16e41d5470784d2 0x1c243a58c9f09fa 0x9a463a86d50d6a 0x23ec01480750372))) (q (q (w 0x233462082a31982 0x1c8661f891d1852 0x6e463a8c1f1945 0x12145268a088ef3) (w 0xa8615080288f63 0x1c86448832f0e41 0x23b449184090ddd 0x237c40287b10932)) (q (w 0x330401486df01ba 0x247462088910546 0x112c2278721187e 0x1b7e61488cd065e) (w 0x1ac43b589a30ded 0x1e5c45482cb058a 0xa8c66080290372 0x10241e98557122a)))) (q (q (q (w 0x125c47689231676 0x142c24884990916 0x2b6c47d8c29119a 0x2dea377c1c90dbe) (w 0x358237bc557059a 0x2cec4768c2301fa 0x248c244848f092a 0x1d2c3c984410dee)) (q (w 0x82436a866d11be 0x9a40dc80dd18ea 0x20141518cc10052 0x30a446685ff0dde) (w 0x72436f8adb11f6 0x1b7c61e891c8dbf 0xd6236fc8910bfe 0xd4c23046ef9486))) (q (q (w 0x47c2bd411b8236 0x1c8615387d08def 0x1ef23d8c2a70fb5 0xa43cb82cd0922) (w 0x14a415387d30546 0x182c29687b10e42 0x123c3e847218bfe 0x1c86390859d054e)) (q (w 0xa723d8ca351945 0x1ed609282990c4a 0x301a419c7210f8d 0x1c8444048358b42) (w 0x14c4294804490a3 0x1bde37b8ba890b3 0x1e62436c4910fd5 0x21b244cc5570b96)))))))) (q (q (q (q (q (q (w 0x1c844288797059a 0x21b461e888a90db 0x220a436c7210bfe 0x29ac390886d1882) (w 0x123c44748339066 0x1c8639088511066 0x202c0be82fd1899 0x320436f80fd093a)) (q (w 0x2cd41b78c371846 0x1c842ff8489092a 0x21fc24c87eb0882 0x30a443e840910b2) (w 0x223c44587211406 0x1b3459c8d7a9067 0x9a409289270cda 0x226432048518372))) (q (q (w 0xa44458c411106 0x19063908833054a 0x13b429882a5078d 0x4941658a7c878f) (w 0x2f0419e83c690b3 0x110c6018b34878f 0x9432f486d8bea 0x1b340e786c313aa)) (q (w 0xd942d0874f0a3e 0xcbc59a8ca30ef2 0x125c43684510916 0x1b7435880ef1672) (w 0xb3416285cb0fd6 0x155c0dc87970596 0xa413483c71106 0x221c0928531054a)))) (q (q (q (w 0x1b7c44588330c4e 0x29aa1e3c87f0c82 0x1b36441851f8e0e 0x1b7c443850b1782) (w 0x1c1e197887f10fa 0x21f4443850b0a3d 0x9e228fc32f10fe 0xa940b5800b0402)) (q (w 0x14a41e58bfb06ee 0x110c28f888309da 0x189c2ff8b350c42 0x19041e387070dbe) (w 0xf2e390888b1066 0x142c1e583430d99 0x1c844458833110e 0xf1c43e887f0c82))) (q (q (w 0x15dc6904343865e 0x2b6c4eb8377054a 0x13b42948bc117ca 0xf4c59a43778bfe) (w 0x94c22184971a76 0x3bc2e285bb08a2 0xb142e587eb0ed6 0x142c3cb82cb059a)) (q (w 0x29ac1e5c557110e 0x10241a183771106 0x20cc31383c710fa 0x190436f87211116) (w 0x1c8420483ca8687 0x4ec0418c1886ef 0x20e39084d10a62 0x13b4294885d17c9))))) (q (q (q (q (w 0x189c53583771106 0x20c43e86411066 0x2822041c88b0686 0x11043f5848b186e) (w 0x1de43cb80d3059a 0xdde441837f04d2 0xf1e37b811d1751 0x20cc5358c4106ed)) (q (w 0xd0c32086df1116 0x2cd2041c083065e 0x24ec2238cc30842 0x1441b4813b0bea) (w 0xd0c041887d0a62 0x1c8426886410dbe 0x5f44f64051987e 0x2e5a041c4af05fa))) (q (q (w 0xa9c028413b894e 0x171463687fc80a3 0x1b7439b876b0d46 0x155c3cb82c10b96) (w 0xa8c01481590fbe 0x1c8461f87db0812 0x1445c980510f8e 0xb941d483c282b3)) (q (w 0xd0e02889c485cb 0x132411683cd1875 0xc0c22481cd012e 0x30dc18d86ef1486) (w 0x1f3c220837f0f86 0x1443e3819302b2 0x7344e886de839b 0x1e642e2825115da)))) (q (q (q (w 0xb342e587bd0ed6 0xd0c01487970582 0x1f6c39084090aae 0x308a0e6c4f100a2) (w 0x30ec4b0834381fa 0x1104244849509b6 0x1c842ff84af05fa 0x30dc61243778f7e)) (q (w 0xddc36f85a315e6 0x12643de87bf02fa 0x5643e787c30882 0x1f1c3ef87210812) (w 0x1443ed81cd00a2 0x14a40ac80ca839b 0x32e02881cd0fa6 0x1f3c065852d158d))) (q (q (w 0x144353805102b2 0x32e13d82a880a3 0x2b9a0acc6630051 0x3cc01441cd959a) (w 0xdde07e896081e7 0xc21d4c1211845 0x43c5d743c39a6e 0x21fc3e588828797)) (q (w 0x279a28fc80b1116 0x14c620e8413169e 0x10d21dbc009076d 0xe5c1ce83c500f2) (w 0x78612381e0886b 0x91e44582c7111d 0x4d2163c0211101 0x43c03a86851422)))))) (q (q (q (q (w 0x21fc441887d1116 0x168427286df02ee 0x167402883f307d2 0x6721f9cc4109a2) (w 0xfe627283f90156 0x167428fc51f0dbd 0xc1a2bbcc4109a2 0x191c15e85ef03be)) (q (w 0x17fc2bb87ab106a 0x17cc3cd41df87e6 0x20d43238039057a 0xfcc50185ff0cce) (w 0x3104238857b01f2 0x167461f851f187e 0x147a15ecc4109a2 0x30fc0ef82bd098e))) (q (q (w 0x123c2ce8491091a 0x19ea0efcc4109a2 0x57c0ef42bd801e 0x30fc6208471057a) (w 0x57e151848d090a 0x820efc021119d 0x1444408127048e 0x8402282c68043)) (q (w 0x310402882a302be 0x860148c29187e 0x202a022c49d1901 0x43c43e888b1aba) (w 0x11c415e823303be 0x122c24b8c3f1882 0x91e028815f0546 0x191c4ad85f30b25)))) (q (q (w 0xa8c1238880858f 0x2ab4441424782be 0x220443e888b111e 0xd620efc05103be) (w 0x77c2208c23156e 0x11c415e82470dbe 0x122c24b8c3f1882 0xa8c010849901ee)) (w 0x14409385ff02be 0x10cc290052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496881),(13,572013784303370293),(14,139103590490275),(16,16711999540),(18,162730271219717),(20,1474612),(21,515044718053547161499015979150),(24,1044949476249747589),(25,7674566192526900969608),(26,12080947341),(28,1049454175321366676),(31,1333086382838702087),(32,13209201878897367883780),(33,12101501001654058819601),(34,136903627685983),(35,136902150586440),(36,1459210814321369092),(37,886463599641378489965073776712),(38,129659876868988179732037639),(40,16711999512),(44,574474001627545014367587459225),(46,1148550411634647175),(49,9335137994714264248482),(50,5172640921855763515111249121124542),(51,1148555360644612191),(54,139654620438559),(56,136905708413157),(59,6003873038891839809186222586249220),(64,594271973283083419918869364882),(65,572024229395161117),(68,4686022494356817559590),(71,47189743978921096183509524786616369169),(73,1333127614658977809),(76,58337054090517623159799941),(78,126457260597391),(79,1035950524204638342),(80,10920643648214781845525),(82,389300641935207681905832873525591345864708),(83,4686035998005518393369),(84,4685909891718997868566),(86,62871780364736985262334092),(88,14428971029),(89,1121528813735977013),(90,9408924972108614082722),(92,76171182113334440085733556),(95,8523427206779433664659),(96,11363649242107861958661),(97,262472003489930288054682533909),(98,129660319644891343849947155),(100,1085494519158989007),(101,12886147125),(102,1085494519158907081),(103,1878069771674361909),(113,1033125766064871882756),(114,19949194611137382822494212),(118,9298194951023394218009),(121,10268876852),(127,14647012049144898576388),(130,103366241058963),(136,119998505593084561550729220),(137,1787976885251268612),(139,126034243279441138918268934),(141,1540282755446284295),(145,14362542231),(146,67),(151,4564037395173951330111551013560345),(157,4686036004055785594960),(163,1657386792527724589),(164,1860122994069708897),(166,389329884951174371177438964367626783047694),(169,7637681711578803675270),(172,84672462872628),(173,93091014627378053465219099),(181,623997044287580282015953813636),(184,1540284404982276118),(186,8892371100950639263949),(189,347128892685738967856612544708577013678214),(191,84625951183758698876117000),(197,4169401061500938010641),(200,9408924972659309617328),(207,6287809446716622969688732872097796),(208,1040449724912705683),(209,34155733401243940500439048),(210,76170591758966837843533957),(211,222108194734179),(212,896314743211597958),(213,119998505593084561550655492),(214,628949711471123401617901682851),(215,16644841678),(223,89471284000410157895974916),(227,98967590576260),(228,17047003262),(229,17047683159),(230,74357498236005668173193351),(238,1612349146650976263),(240,12819161222),(241,15436464295),(242,15436406918),(243,3579028655863706599444),(247,4685981958111478079513),(253,38085074311364760144543774),(255,4685981958111276474399),(257,1387164214594281522),(258,1108009217821368521),(260,3210062260737734287380),(261,631423777459952433327421112520),(262,262463237744553761984097738756),(263,77077913371533560258347208),(266,13208332683066888069164),(267,4685977454512118865945),(268,1878069767647412269),(270,8560320685028899192964),(271,127008492937414),(273,9335174033410109513908),(274,1387137825308385300),(276,1135039063399170237),(281,140203236450511),(282,77078097884015240020369570),(284,188022797295635),(286,140202162659535),(288,63477857651019558785384092990754291743),(289,8892402629995650343087),(290,76171514195260163705348244),(292,76775645059170552631640265),(293,60450977016729465528950809),(294,75264487717094423462027464),(301,136903627776207),(302,9187514500331408646344),(304,8892375591354986143917),(309,1855545175393771552),(310,123622995624126564075249684),(313,12987016787982039621649),(315,1771058585455820980241),(316,102266662445202),(324,14056927951404959326309),(326,77078356084376432981581986),(327,7637744768020833730696),(330,4686035973815121715225),(335,38388006967746292265304095),(336,12953264180),(344,1008885488952279089),(345,136904567349449),(346,1720444884831576111),(349,9408974489714014150812),(350,1080983771162443922),(351,136354542657689),(355,5172623587370187814919665050099860),(360,12987079838375883300889),(361,869298643609600052),(362,563017027187785773),(363,1139516821281816738),(364,851279847053607069),(365,1139514621721690274),(366,77077913371520365246292130),(368,139101174472756),(369,1052324297548271392827778867208),(370,2843683974928716643534366933769844961425023108),(371,11474446839727078039614),(372,3481969),(373,463926291520061448),(374,138555177050236),(379,1148550411634614491),(385,1148524020670759074),(386,108207937653510898394652755),(388,594281042256102087718092349572),(389,9408961006405808873662),(393,4611924726801770946582),(396,463926290513338390),(398,1540298698364862486),(400,12987210473002788118559),(401,68623971425745345577507974570825662468),(402,138554573168781),(403,887298196832829572),(404,896305396087570564),(405,76171182117838041390915780),(406,124804368744580),(410,1459208065542299657),(411,1459221259950268420),(412,77078245480486929828659406),(413,4686035996356250951705),(416,8560320698774204096645),(417,1108003719927685143),(419,1026932878649892996),(428,1026936177184374916),(430,14462814868921438027822),(431,262474119257666047147497807878),(432,131954348261448),(440,999917328669024391),(441,6641530511650326749316),(443,1589853690113278014),(444,1035941177416278150),(445,72846562295392469364818062),(446,1035945575865442438),(448,262463237855265752723526688774),(450,1387177408263856153),(453,3657466509065925752195006043365936717879115780),(457,1387177408666705956),(463,1044949476249747465),(465,15053020595190753755202),(467,923326993851793540),(468,74356870952121120754647174),(469,1477224663142137881),(470,932334193106534532),(472,32038969451238373051219972),(473,986377388634980484),(474,12618969118932975935513),(475,8043730788922128744582),(477,99143871148959455724503044),(478,114860939934234693262360653),(480,169331569164341),(481,8560302679977648242821),(483,72544072572557129944342660),(484,7785431311701242953865),(485,14361501719),(488,136904097587350),(491,2576175538829649066685521377902640),(492,1657386792527716400),(494,1657456611449118793),(495,140204444623079),(496,1148557009375387855),(497,4685981958111276752969),(508,39549096966470318067906315752735703175),(510,12986944728737727979552),(513,1585320400316342304),(533,77077913330993465621053602),(536,1333105625097601049),(538,594281344819589377503037784199),(539,1040449725516660871),(542,12618036865012607426579),(543,609131486839280785675740512281),(546,13154820243),(547,140202431144134),(548,9187478466033005797508),(555,69518621680665624408825881),(559,623994323909329235073845215428),(562,122608969900183),(564,122060220711062),(566,4612172460519565484064),(567,1013428127551529110),(568,125357748822163),(569,1585336894332592153),(570,10404391531424638009371),(571,1270082716897075218),(572,1117025213370474697),(575,1932061834005872648),(576,76775866352537745550262422),(577,810733705035423879),(579,9408947495057036656859),(585,38388006895683748143300637),(598,12986944721041146249247),(600,2576128491667288936085707345477676),(603,2150128559605231334346751075393563),(606,17614218290707897049534109230584676396),(614,4685981958111478079561),(615,4612122915423555657753),(629,631425590627289396237514752148),(631,15436906723),(633,14499438108649850052614),(634,7895909108658213396501),(639,37783101282034713646039072),(646,846789374361613980964590247961),(649,7896017195051820695573),(651,4058747622507218722841),(652,1396172512689381401),(653,58488181990140950046975194948603789316),(654,8523538463),(656,495452590638014512),(657,1108003719121903763),(658,77078097870500594793889958),(664,68010121084113462272213138),(672,75264524633102766765932676),(673,1261025489796145157),(676,195720251220004),(677,125908712800453),(678,14093884498193834369118),(679,1612356293946564646),(680,11474446833129337110566),(681,62871559003799853940744334),(690,2271899778577775274351287710793772),(692,594281345004146879235148103814),(695,77078356174462718240612514),(697,9335097462319832735945),(698,8560226112736668975239),(700,1135039063399366860),(701,131951194325124),(702,1135039063399170220),(703,1966243),(712,13503521126143398363182),(714,13503584176538181550126),(716,229255355867172),(717,144295842390971137499199812168315419279364),(718,138555176222816),(722,1117002665663586329),(724,8707908163813708087502),(725,1080995317645164718),(726,986396082614501511),(727,628946386297930151885490462885),(730,123153825923159),(731,932334193576419462),(734,623991300413729154540505931863),(735,194072191590460),(736,1013428127551463569),(739,983009019209995686307134906386),(741,1878069771338817589),(742,30528992813381748808515604),(744,8892402627796626940069),(754,5050852343914165616826265618685977),(755,58491711169031809867262145436292685844),(772,609131486839352852615627276313),(774,15369576611),(779,37783433305411991298613273),(780,262470492037476336092465086468),(782,76473450452703651844030626),(783,1085494517682479270),(786,3911007009242331013124),(788,1026874047126208537),(790,14021128846212858257453),(797,1148554808607236246),(798,7121222419309793493125),(799,9408852905719489896601),(801,76473081297118850762317849),(806,140203706269886),(807,84634105432825293548232726),(809,1751936540138848260),(810,1396185706023608345),(811,1769950938648330244),(812,228705331593286),(813,3579060207452598558745),(814,124824616366432827151122451),(815,1823994134176776196),(816,1842008532686258180),(818,1878069768117198868),(820,463922444504735766),(821,3514653),(822,3547445),(823,1337638915230441525),(824,126033542186047456325828627),(825,4990042279903893536822650238845076),(826,3350797),(827,9150157074339610173448),(828,3579060207449779937300),(830,767560909431238121950898536470),(831,1769972931565568044),(832,14499618272979467206722),(833,1612345298024652847),(834,1711437685778686053),(837,1333122119449739289),(839,3514649),(840,3547417),(843,3318043),(844,3416349),(845,262470492037476332793191841836),(846,3547421),(847,2287567419519688425480),(848,62871263752303636082950277),(850,3514655),(857,1589832793284878353),(858,3481897),(860,3547433),(861,4685981958111276548134),(862,14942340130748496445506),(863,1783483730447679532),(864,15385147559110341443610),(865,1819512527466643500),(866,1842030525603495980),(867,33853833920188962826453008),(868,8052884167513039545320817406713877),(872,3579060196456140087321),(873,3121461),(876,1031448572636569773),(877,2693503884329320914966),(879,139654688727166),(882,3449189),(883,1585329197751713865),(885,1134975282328117273),(887,8412661166796424061076),(888,3252549),(890,1472735356159115308),(893,9076798001593969737874),(894,1333127614524760081),(895,1026900988382969956),(900,3481929),(901,3514697),(903,1878068121400131634),(904,14610298737421724516418),(905,16980115552),(906,900800198816596040),(907,105562915258500),(908,115462211051653),(909,11363757328498918924313),(911,9335137994714465665188),(914,8486511190180530675737),(916,3514711),(917,170434436251698),(918,963850593599782998),(919,1035908187637710950),(920,463918595274489878),(921,684627416702812184),(924,1878069768117198884),(926,3514721),(927,1008886589873487968),(929,1148541614467727495),(931,3416421),(932,136905372770519),(933,3481957),(934,8523364121745671389212),(936,140195182403647),(938,138555176222744),(939,3481959),(942,1589788262325731336),(945,563012082606710813),(946,4686035998007800332320),(950,99143871148963304418385990),(951,34156213124710336557350944),(952,1878060425019826196),(954,11400231966485950660616),(955,1860053722890649650),(956,37783101282018769385177108),(957,1878056574514593845),(958,8892371098750474723463),(959,6247244621162532862840329503670278),(960,3579091728798947942420),(961,1085493419378811016),(962,136354073264332),(964,29319919505397767626555414),(965,170432825565231),(968,1148555360644874430),(970,9408852909568250470560),(971,563012082606768181),(974,1010265461698437987236072407072),(977,84633071946762460648939545),(978,123709957972128),(980,136905372655817),(984,10957928991866080493604),(986,11437458741348236705796),(988,76171219011325637846204527),(992,9187514494832574906515),(994,4686022496006085001254),(996,1585389670891126816),(997,4686036006804833099807),(1004,869283245211238428),(1010,1603338098971279413),(1011,9408960997608574828742),(1012,1603336998251732997),(1014,1121522215256924358),(1015,7674750867053080682629),(1027,210015244632123),(1028,11474338740137854648345),(1031,208915598696508),(1037,1819512526996881452),(1042,14942159953224739758086),(1043,31133566336097861169782806),(1044,15237582624166085640230),(1046,4686035998005988163615),(1047,12101501009351378804744),(1048,1860034479557951510),(1050,1148544913673674942),(1051,75264044986225605880332420),(1053,623997044287571273169042481348),(1055,1860038328989302806),(1056,1391668916484743172),(1057,1860056472676524126),(1059,70126147096804286556176521),(1060,1121480429653770372),(1061,77078208564475836403204296),(1062,1261055729318699028),(1063,436899197473046560),(1064,15975357804924149080093),(1066,1540282755445891091),(1068,37782842847449505079640068),(1069,3726634145196116484115),(1071,9298240004618901536964),(1072,12617996332615759814681),(1073,1657393389933035565),(1074,4686035973816061296669),(1075,1135006621899997308),(1076,732880452451601299967869861894),(1077,1148544913472446654),(1079,2150190460839210870385627984396327),(1080,1148554259388358860),(1081,1040449725516685447),(1082,16711688244),(1083,16711950460),(1085,1022563257273840241868556894227),(1092,10200973336),(1098,3210012724991264808980),(1101,1085493418707771593),(1103,64987400661665223802036359),(1106,1148536116574019785),(1107,1585320400987086873),(1108,1878069771338817572),(1110,12101573072442572177416),(1112,136349240836228),(1113,609136020754357694537387278470),(1114,3579028678406580731912),(1115,62569032400989367489888392),(1122,9408924972109151125670),(1131,6287861445940965769256792995545094),(1138,8486515705881766191264),(1145,1148550411634647238),(1151,1783487581959700529),(1157,9335137994714801275044),(1159,9371981927318366642201),(1161,208915598770227),(1163,1148550411634647206),(1170,1585329197751148561),(1171,3547447),(1172,2892057),(1173,154487894032416),(1174,1720444885033271358),(1176,4686022494356817879087),(1177,28412966809682178847457300),(1178,463918595274326038),(1179,3579060201952221798408),(1180,12618009843414641926169),(1181,1148536116574019782),(1182,3383639),(1184,1481735960290443286),(1185,3383607),(1186,2547993),(1187,2287634973514098982932),(1188,1720444885033295903),(1189,3416445),(1190,3121505),(1193,37783433323428041827393568),(1194,864776896871931929),(1195,196819964190790),(1196,14093884498193834369086),(1197,140203706269907),(1198,3468379716618840866835),(1199,9408947495057036632279),(1200,1589840493758890006),(1201,1540282755446104086),(1202,170428463489046),(1203,1396163717401845791),(1204,1148539965200285846),(1205,3383679),(1206,3137917),(1207,115462211010693),(1208,115462211281029),(1209,486445391383232548),(1210,4612235519711716933712),(1212,2892061),(1213,34156213174251582665654304),(1214,38387453493361539138453526),(1215,136345952182359),(1216,2548021),(1218,1932097572764778528),(1219,3800484180133484576788),(1220,1040449725517078678),(1221,115465033918161135642271766),(1222,9076811512392852299977),(1223,140204713017532),(1224,131951932645510),(1225,136905774579798),(1226,38388006967750141026107440),(1227,139104060145843),(1228,896315842521899142),(1229,3416373),(1231,3383655),(1232,563012082741321781),(1233,10920927395334150545433),(1234,463926291654541365),(1235,8892393607403165769904),(1238,115465033918152339079282710),(1240,169877902245910),(1241,4612235486722340921369),(1242,3121509),(1245,135254830145686),(1246,2531625),(1247,1044961022799585444),(1251,2892105),(1253,1148557009711120606),(1258,170430141087763),(1259,76171182117838041390874820),(1260,229256563998780),(1261,3023145),(1262,4612235510914549776416),(1263,4612235510913610252320),(1266,139652338819167),(1268,170428463489062),(1269,423328047859794258857536158406868568612886),(1271,210562987049040),(1272,572025878663004191),(1273,140204444524745),(1274,1333121018596032550),(1275,4686035998005317124127),(1276,4612172460518827065376),(1278,1585329197751541792),(1280,572004986129915935),(1282,76171219038349435975893196),(1283,1148555905367113890),(1284,8412697197792869286036),(1285,3468379744108309430294),(1286,17114800360),(1287,122060220211335),(1289,131406069620886),(1290,77078097884006443927306402),(1291,1787965337157812228),(1294,8412697195593711812805),(1295,1711436586065436741),(1296,9372067513853228646472),(1297,30528070408615821375119382),(1298,12101573072442572193817),(1299,1787965337627713540),(1300,1139543212245459092),(1302,208915598770259),(1303,4169450602749797728288),(1304,4169401049959085899784),(1305,2531609),(1307,2695449),(1308,1481701871268823048),(1309,900773256620154905),(1310,154487893917728),(1311,3579028655863706583048),(1312,68009825913684786888851607),(1313,13825712261),(1314,1585320401456832537),(1315,3800421130838011592726),(1318,1040455223410835663),(1319,30528070408622418444886036),(1320,170431214952470),(1323,1261048029985841174),(1324,10330415389651463372805),(1325,1333121018595950600),(1327,1837510434241421316),(1328,1927609364018274324),(1329,900767759061950487),(1330,10920927395334150471705),(1332,1040455223679312073),(1333,16711360564),(1334,11363757328497979400217),(1336,72544035579977143990100055),(1337,12885614615),(1339,1711436586065731685),(1340,16711360542),(1341,14020088513050473570349),(1343,34155954870293305093668937),(1344,864776898751209525),(1345,3210012724991264759828),(1346,1396172515172589593),(1347,202863116861448),(1348,1711436585461194781),(1349,14430011540),(1350,463926290513371158),(1351,1612358493171146853),(1353,1337586683192967176),(1354,1333105625097617433),(1355,1612349146651058246),(1356,1022615550695204518670360952854),(1357,56630687506439),(1358,628947897750361596845895303334),(1359,3137895),(1360,1121523316177813670),(1363,936859236700397701),(1364,135254360244374),(1365,1720444884026613847),(1367,519972560685230346670207241320874834755615),(1368,16980574414),(1369,1540281106178498585),(1371,83573018345605),(1372,594257162724064806676216750104),(1373,8043748802220925706402),(1374,1612356293946564678),(1376,1085491219684516000),(1378,9076870067985173766183),(1379,16712007895),(1380,1139548160853319868),(1381,8855401035659521876039),(1383,115461875736729),(1386,9408911461310067622054),(1387,1477242805083996177),(1388,1860043277261791263),(1391,1477224663142137873),(1392,1144046256412147761),(1394,1261025489527685125),(1396,13577375657532561612848),(1397,13208332683068834390054),(1399,2941239),(1400,123314603042287727034376258),(1401,140204712763580),(1402,131954281414705),(1404,1085493418036633764),(1406,8560320690527531335812),(1407,1396149972902338585),(1408,4645201700444790253693602452676741),(1409,196819964190821),(1410,1148557009845076156),(1412,314468809833471633322033012780),(1413,3023129),(1414,123160269340878),(1415,136347965464671),(1416,1071983720276877513),(1417,122408425186410819356295234),(1418,1585336894333083680),(1420,131957302001836),(1422,119688342092277903713206338),(1423,16644038719),(1425,12885942335),(1426,702614870398566425),(1427,196819494387782),(1428,1720444884026662943),(1429,7674777890300112208007),(1430,16980574236),(1431,135254830145559),(1434,119860593524928),(1435,572017632728621118),(1436,170430141186055),(1438,85768416796697),(1439,131957302001805),(1441,25502392427),(1442,1026875697131692057),(1443,208915598377019),(1444,208915598368797),(1445,9408965508355497582782),(1446,136345951674393),(1447,1013429776953188487),(1449,1026938368556441637),(1451,11474018942780788867080),(1452,170437120507942),(1454,1603340847884836932),(1455,38387564200851427920691238),(1456,1148557009039663285),(1458,1148557009912447198),(1459,1860038328989302809),(1461,1771058585455820980232),(1462,13134644785966536564804),(1464,1333121018260299781),(1465,127008023060630),(1466,1932061834005889044),(1468,154484605239304),(1470,572013784303312944),(1471,1261055726567235591),(1472,138553499181212),(1473,1396143374825938969),(1474,9298167939327006572692),(1475,631425591254555267487008948396),(1477,963823652342865945),(1479,7464832944337904382840132078010414),(1480,13577366650332836921392),(1484,11364333897556675043381),(1486,59380540940341),(1487,34156139337734041719144480),(1488,118210990350469),(1494,71335072983965762309210276),(1498,125907571515539),(1500,1711437685778194461),(1501,77078097884011393944461510),(1503,136905774579814),(1505,1076486768202145926),(1507,1860055372158091323),(1508,37783433354953239218593817),(1509,1387177408264028205),(1510,4686036006805302992976),(1512,1715924790650994720),(1513,1540298698834763798),(1515,13577312604388260708369),(1517,74357424376962982666748038),(1518,1008926177124515936),(1519,76171514226791410088812745),(1521,37782510954693659118010390),(1524,12618036868861838041110),(1525,136905171460325),(1526,10330613578271906013204),(1527,1148557009912316094),(1529,1603340847884836900),(1530,436899197472735254),(1531,1085491220154228896),(1533,9224480049372071608498),(1534,10330568523584135995417),(1535,228702579736598),(1536,436896998113927197),(1538,1148555360108077278),(1540,1148550411231813822),(1541,262474421489161483201370275844),(1542,911234490275623093608414576718),(1546,72241878047169870420320452),(1547,125908175888532),(1549,9408979014204631015586),(1550,122060220711091),(1552,70126184003803232857030790),(1553,1108003719927685270),(1555,140204444623049),(1556,16711999689),(1557,14094540948),(1559,15238406781248626540566),(1562,4686036005155297280032),(1563,1148544913002610895),(1564,1035947774888738918),(1566,136905708413159),(1567,16712081639),(1568,16711999717),(1569,1396185707030241305),(1570,135254830145734),(1571,1108007568553951367),(1572,136904097587335),(1573,28412044382406501225152534),(1575,169328817643540),(1576,69520540322203174593167495),(1579,8560329692229227577479),(1580,138003609215111),(1581,125907571474579),(1582,720660063086346249),(1583,1860038328989499417),(1585,549493036447744019),(1586,1013431975909269657),(1587,9335133426783810166805),(1588,10330415389101976133654),(1591,12027736547755672788998),(1592,572024229797994543),(1593,3800466176181677580313),(1594,1387164214124494868),(1595,169331569106964),(1597,1261061223655571473),(1598,2941237),(1600,136904097587398),(1601,125908511432852),(1602,136345280520215),(1604,119687567288493311217205314),(1605,14094316844858177626215),(1606,115457101809203891151839319),(1609,609138741206458775317889220742),(1610,1396163717401845785),(1611,14020921680630468886550),(1614,1603338098971279396),(1617,13134644792563807584292),(1618,170431215026229),(1619,1396172513494687769),(1622,162734633517064),(1624,9187514498681872695496),(1625,309519165997544756919495245870),(1627,13577366650333441073200),(1628,37783470270965980770877486),(1629,9408965512753544028359),(1630,1400676115739484189),(1631,1062975421308903557),(1632,139654687866904),(1634,77078245480481431196590214),(1635,279808000370424893023302664236),(1639,564564133899171536574528807044),(1641,279807395833728110513388732462),(1642,10367565622014466637846),(1644,15237474531174938746924),(1645,702609372504858647),(1646,13577312601638340788271),(1650,13577312605488510509093),(1651,34155954870289456265691158),(1652,436896998113927193),(1653,1612350795918622767),(1656,1148554259522642124),(1657,9335061360393679216661),(1658,1112516666678870180),(1663,1117024113858846924),(1664,16643710999),(1665,1148557008704356559),(1666,139654956302364),(1667,1148557009710866622),(1669,136905708314825),(1670,10201260055),(1671,314468810091766581100472901652),(1672,18135842811238431282331656),(1673,1391626030229389320),(1674,1139547611097202740),(1675,12886466733),(1676,9408979020804250935458),(1677,132506789404744),(1682,279805582297442755326731616278),(1683,4685981958111276548149),(1684,1148557009375502524),(1685,1261061227816362001),(1687,1265563178176593945),(1690,1724926490199891999),(1692,140204444623077),(1693,311994441502579288907440308268),(1694,1387137825643855877),(1695,103366958029716177836752903),(1696,225206372198023190),(1697,124809201172684),(1699,1585329197751574560),(1700,1080925489729904665),(1703,83569393541149),(1705,127008962584740),(1706,14905446626656480772125),(1708,1387141674538803220),(1709,1400689311288639550),(1711,1148557009845403838),(1712,30528955852337956302037014),(1714,33853833920188962692194320),(1716,77078356174452266839613462),(1721,1148541613930717359),(1722,56630687875097),(1723,56630687899673),(1724,13245334249909587853343),(1727,8486204919017993150497),(1729,1008876141962584151),(1731,105563586043937),(1732,8560221605838170685575),(1733,1333091880531075077),(1734,9371927889075674161278),(1735,1062975420302393508),(1736,900773258164101192),(1738,15089733919008555704326),(1739,9334863232799689334808),(1740,734167012603887640),(1741,1035875747950215193),(1742,67704531880377345194516553),(1743,1044949476249731207),(1744,3468379728164182761491),(1745,1085487370991116421),(1746,72543813890236556329541705),(1747,10330316308810393894920),(1748,10330568511489306730504),(1749,1335320),(1750,136902620684360),(1751,13423026248),(1752,136904231297120),(1753,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c20afc0130579 0x2b520efc255036a 0x276c0a342478692 0x2504417414783be) (w 0xa20efc4a50696 0x127429240f781ee 0x73c4188c5f0692 0x43c52b869f0d0e)) (q (w 0x3c1db42a380ea 0x2bcc23d815e857b 0x296451980c0860f 0x1a3c09940c180d6) (w 0x37c06043b78dc6 0x31d4094829a8183 0x1ac4357899b1286 0x4a603a826914b6))) (q (q (w 0xaa21f9cd1318e9 0x8413d8051024e 0x147e59e80508553 0x1496244849502bd) (w 0x1ffc40e81071ac1 0x15de010826900a2 0xb422c9c2330a49 0x41c25782fd12c2)) (q (w 0x310c4c08c7485a3 0x1fc440885a381ba 0x15dc2c986df0c12 0x8413485ff0882) (w 0x30a428f8c3f00a2 0x22ec2898a4e8aef 0x189c1348c290aee 0x49c010827b0c86)))) (q (q (q (w 0x144e24c851f00a2 0x250c28fcc431029 0x37436f8c750d9e 0x123c46787f50b26) (w 0x9ec32182690932 0x30fc02881270042 0x1e7c4938c428aef 0x144e28985768b27)) (q (w 0x15de620848f11c1 0x10243fb8187087d 0x22fc47a84990882 0x17fc6208c2911a2) (w 0x49c010827b0c86 0x15de2bb8c3f00a2 0x190647a8609117d 0x57a289c5130aed))) (q (q (w 0x1a41f9441d883a 0x11c43e457781be 0x1a5423b89b28c87 0x40408580190002) (w 0x4c40b0815d020e 0x1b5c347866b026e 0x9a4092871b059a 0x1440c3802101ba)) (q (w 0x12342a58a1c8033 0x31144dd8a41090a 0x30fc2bf8c290bfe 0x57a23bc441149a) (w 0x293423b84bf091a 0x4b2331cc3f0882 0xf2c409817900ea 0x22ec010805101ba))))) (q (q (q (q (w 0x198c36b868f1852 0x8402882690e36 0xb342ab86328cc7 0x167438d866d0f26) (w 0x14401082690a26 0x199c62088e08ccf 0x1b7a1efc3df11ce 0x1b3c4a183df0a3e)) (q (w 0x9a4289859d0e36 0x167433180510042 0x6446e43df8a26 0x182228fc3df0a26) (w 0x110402881870bfe 0x144c00c8c291196 0x198c61f891a8cc7 0x144c1ef851f0032))) (q (q (w 0xc1d48a428033 0x14409385ff000a 0x60452743a98882 0x23e41ac80d31042) (w 0x30a4465802104d2 0xea422080510a26 0xf7e28988031882 0xfcc2bd80fd086d)) (q (w 0x1d41ac80d301d2 0x1ffc1b088f50752 0x30a4028802104d2 0xfca28fcc3f0882) (w 0x1dc45ff43f380ea 0x10de134843701fa 0xd243b887051449 0x15ec07485230fe2)))) (q (q (q (w 0x17fc1ac80d3086e 0x11040108c2900a2 0x34ea21bc3df0aae 0x289426a85bb07b6) (w 0x1c1439b876b1346 0x51c45482c50d62 0x179420481b90f2e 0x10dc1d487f10ff6)) (q (w 0x144010850b0aae 0x190221bc3df1852 0x17fc28f8437168a 0x30fc2208c2900a2) (w 0x205c1f98810886f 0x19060698aa901fa 0x28942ab87710e09 0x1194074874d0fee))) (q (q (w 0x34c1a483750652 0x132424b800e86eb 0x15ec19d86df186e 0x2aa4291864106e6) (w 0x20dc1ac849d06ea 0x9a413d81270bfe 0x110461480510042 0x310428f8c3f0afe)) (q (w 0x268c0fd437587be 0x51c21f86b10302 0x155c3cb85e50b96 0x1fc43fd87f70812) (w 0x147c21b83750752 0x842ff84411882 0x51e1ef8c2900a2 0xfcc51180d710b1)))))) (q (q (q (q (q (w 0xdd613481070302 0x1a241ba899b0781 0xf7e494892486eb 0xdd452b443798f6) (w 0x9a408381810aee 0x640a382a886eb 0x1b7c119815e828f 0x250c40a8c43092e)) (q (w 0x1cfc367832f0b5a 0x34c0748c750ef2 0xea461f835911ce 0x49c3fa88e10882) (w 0x144010826904f6 0x3104289859d1852 0x1f8c19d86de8553 0x124423b849d098a))) (q (q (w 0x167401080510552 0x51e00c81470a26 0x640a384910fe5 0x295c171868c8033) (w 0x1b7c42588d900ea 0x841e58813014e 0x64467851311ba 0x51c61488bb00a2)) (q (w 0x233c5c580508553 0xaa615481470032 0x237401083751025 0x22ec02888d50a26) (w 0x233c15488d11852 0x1a2200cc1470032 0xb2c16283b10b32 0x1e5c511885b026a)))) (q (q (q (w 0x43c09280750372 0x14400c82690182 0x22a436e40c18042 0x15dc42d83b10536) (w 0x6e40878269024a 0x230c3cb82cb058a 0x14401085570182 0xb92060c0191852)) (q (w 0x7f45508a9d07de 0xc0b5820104f2 0x2c010827b0a26 0x114c61485291926) (w 0x2e2ff84ed0032 0x30a40a3cc41117d 0x5bc23a416b8182 0x67c0d5843b0cba))) (q (q (w 0x1b2434b8209036e 0x24f409286bf0d86 0x250c14d81d1192a 0x23c20b7c269021e) (w 0xb145a341ab9882 0x6ac104c16f0403 0x266c4a5871b1796 0x1d409a86890d0e)) (q (w 0x43c13480c102d6 0x30601080510032 0x266c4a58bcb0411 0x5ae13486890d0e) (w 0x2b5c2e283bf066d 0x95c206870905d2 0x8243c7862e8413 0x63630982c5031a))))) (q (q (q (q (w 0x1654388855d12e9 0x10e40c6840903be 0x1d7c0d386f3178e 0x285c32f86530d52) (w 0x2ce417a82f309e6 0x9a40928943192a 0x37c06b810f00ea 0x184c0fc816b109a)) (q (w 0x6343c3862e831b 0xeea0c6c2c50c26 0x23fc3788a1706a6 0xec4357870303e6) (w 0x69e03a812502de 0x6cc5e589bd0861 0x344c38d420984aa 0x35c0d3427981ba))) (q (q (w 0x5ac0c6884d01be 0x43c03a82790412 0x14428581ab04d2 0x5ae06080210032) (w 0x15243a5878f1685 0xfcc16280d70762 0x1e5c09482090aee 0x9a4092816b0372)) (q (w 0x840288019021e 0x129c11c416b8182 0xa6c0e883b103f6 0x49436e8723192a) (w 0x604454810f04d2 0x9a42bb8491117a 0x14400c88c3021e 0x1fc416282cb0372)))) (q (q (q (w 0x1e5c6148021059a 0x5ac01080c10aae 0x3060b58c29028e 0x73c14d82e30dc1) (w 0x8413480750016 0x232c02885b1021e 0x16745f580191852 0x13f2005c5130182)) (q (w 0x156419887050e8e 0x5c450b87110716 0x4944a1893d1672 0x193a0a3c1df0812) (w 0x6e406b81470d0e 0x23e403a83f30aee 0x167446589110016 0x144c01082690182))) (q (q (w 0x14400c810f1852 0xbc437582a28017 0x642ff85970616 0x30a446580510b3a) (w 0x144c005891b0a5a 0x193c4a28c428183 0x167406086df1042 0x43c61485130042)) (q (w 0x5ba060c0510032 0x51e134871b1796 0x30413c84910ffd 0x841348019021e) (w 0x207200cc00b00a2 0x1d400c88e706ea 0x14b4294890911ea 0x144060800b0042))))))) (q (q (q (q (q (q (w 0x231a00cc5ff0c16 0x30a40058019187a 0xbc4541400b8bfe 0x8665d83388033) (w 0x14662182fd05cd 0x872060c55d1611 0xf241528c210006 0xcf429b800b08a2)) (q (w 0x1814243416b976a 0x63616f802882df 0x3202002c005156d 0x8120d3c00b11ca) (w 0x130424341ab8c02 0xc4a0efc00b0bfa 0x27bc2a641fb82f2 0x6f60de85cc8413))) (q (q (w 0x25f2151c5931651 0xa96253810f030e 0x132c49d83ef1395 0x3bc61542a98c0a) (w 0x31606b80c485bf 0x4ca171c5f108a1 0xe12035c06b01be 0x227a172caff1302)) (q (w 0x339427b42e786c6 0x90c324430b8ab6 0x15744fc42438b3e 0x13241054313880e) (w 0x18444ee420b875e 0x15344b68bb88663 0xcee08c8934866f 0x2dca11ec23d0c7d)))) (q (q (q (w 0xa4c0144385823e 0x3ee13d80fa8527 0xa2075c0eb0051 0xa4401440f981f2) (w 0xa2e14580288523 0xa213ac2750051 0x71401441c18382 0xab613d82ac838b)) (q (w 0x71a155c27b0555 0xb6401441c784f6 0xe2e567802885b3 0xa216dc2db0051) (w 0x25c401443a988e2 0xeee13d8afc875f 0xa21dfcba10051 0x9ec11143f39332))) (q (q (w 0xd061a080288447 0x365a203cbad0051 0x32fc014443184f6 0x11c613d854088cb) (w 0xa21b9c27b06e5 0x9ec01a4445888a 0x11d613d8cce806b 0x120a23bc5690051)) (q (w 0x9ec05c448384f6 0x13ce13d88468173 0xa2082c1050051 0x2d8401444fd90ce) (w 0x87613d821c8a27 0xa4a014c2c70051 0x160c025427b8362 0xd3c32f404b89d2))))) (q (q (q (q (w 0x32e42dc86c30712 0xb1e31786330c26 0x1a6a1a7c1b3050d 0x1fca1c4c5651346) (w 0x125c0af451f8e36 0x147c46e45238916 0x68a28fc495092e 0x14dc46c88bb00ea)) (q (w 0x31d446885090a66 0xa1c0d8863504d2 0x68e160848f119e 0x22b402182b70d8d) (w 0x1c240ae89e903e6 0x1a3434c89430d6a 0x1d409b86890d0e 0x68c197833d1176))) (q (q (w 0x8bc24788cf030e 0x20e446a82c105ae 0x89400588d303ae 0x13d463a88d10fe6) (w 0x10e43a8269024e 0x68e29982230c15 0x88e0c38a391159 0x2364111848f119d)) (q (w 0xcbc43a80750346 0xa6c3c5820c8347 0xcf445d420d84d2 0x31d446887f30346) (w 0x21d4134812709ea 0x4b40ab86708347 0x77447f8a27142e 0x14dc45d8075152a)))) (q (q (q (w 0x14442ef84e70a0a 0x6dc38f88d90b06 0x9a444b88d50362 0xb0c00588d303ae) (w 0x1d5c35a86dd10ea 0xa0c371868f0dc2 0x21d41348c7511a2 0x2b24183864a82af)) (q (w 0x264c30d8c1b1a0e 0x34f20eec83911be 0x832111c87504d2 0x225c46a82c302ae) (w 0x89400588d303ae 0x9a463a88d103ba 0x68c140822310ea 0x49c3f984f50086))) (q (q (w 0x204a021c87504d2 0x126402141579706 0x235a021c6dd1336 0x10c0ab41a385ea) (w 0x234c0eb887504d2 0x250c0ab40438016 0x75c43a82690d9e 0x1aba0abc00b11a6)) (q (w 0x2d4c532839319b2 0x9a45e581d711a2 0x77403888d883bb 0x234c02188dd02ae) (w 0x88e02388750016 0x1554318827d0265 0x17a44c985030c1e 0x1b744a588d90a66)))))) (q (q (q (q (q (w 0x1b8435a868b0362 0xa6c371868f00ea 0x7741e581d704d2 0x234c02188dd02ae) (w 0x88c02388750016 0x9f412982c683bb 0x1ad4384868b03e6 0x235436e86e11296)) (q (w 0x9a45e581d7112e 0x37c03a800b11a6 0xedc14d40d781ae 0x1a3c06b81328447) (w 0x75c134829b0dc6 0x55c03a800b11a6 0x21d40ee804311ba 0x20ec273851081af))) (q (q (w 0x283446f851f0b06 0x35c45d8537067a 0x9a414d86e10eae 0x55c02181d710ea) (w 0x2c46981dd0b62 0x34f2117c3cb01af 0x8bc468427d81be 0x23fc35f85870a42)) (q (w 0x2f2c44b88d5144e 0x9f400588d303ba 0x55c02188dd0726 0x2342021c87504d2) (w 0x234c021831901ae 0x2d4a021c8750016 0x10e43a8043045e 0x6cc4f482f50419)))) (q (q (q (w 0x183c4d940d7836e 0x1f1c5ce887482af 0x1f6c24787df0aae 0x342c3e9800b0faa) (w 0x247a0d9c7dd0bfa 0x83643b81dd891e 0x8be03c8aa71161 0xe64117830f0339)) (q (w 0x1394323864b07de 0x14c42f885eb02be 0x33c4242857f18b6 0x91419e8c170922) (w 0xa06246820d0c4e 0xbe436b866b011d 0xb3406e8a83189e 0x17cc13d8972850f))) (q (q (w 0xade41a864b1206 0x8b40d887b10df9 0x95c15b83030622 0x22bc486828705a6) (w 0x35cc1e988f70aae 0xcfc04d819b0f6e 0x13940cd8801065e 0x6bc10288db0826)) (q (w 0x26e2468cf10922 0xfbc2d0853b072d 0x15fc04d82e30c8e 0x104c48c86270af2) (w 0x1234678881f035e 0x95c0378cac8137 0xcbc5ae874f0d72 0x17ac30184511206))))) (q (q (q (q (w 0x13940cd87b70136 0x155c44681af0826 0x6cc48c8cf111ee 0x26e140848d041a) (w 0xe54068805f0af5 0xfbc1fb8151067e 0x17c42f9862305c6 0xc3c0f187910c9a)) (q (w 0x17f4305800b1ae6 0x131c248841309ca 0x17e24681df02be 0x34631182750bf5) (w 0xfe405585a718a1 0x3440a881590af6 0xcfc225838d072a 0x104c2728491033a))) (q (q (w 0x1e42bd40ab898e 0x256c1f78aa70732 0x6740558451088a 0x2c091805f0196) (w 0x13940d585fd0c16 0x57c26384910826 0x2c277848d03be 0x107202fc2810136)) (q (w 0xb04149409b8826 0x5ba055c6310362 0x13945fb809b14d2 0xdb423b40d1898a) (w 0x1114276852b072e 0x11dc2fa8c168247 0xe5c1d0805307e6 0xc946c74053888a)))) (q (q (q (w 0x71407c803b08a2 0x93a0a8c4451162 0x81c17782bb062e 0x5be253882882b3) (w 0x6761b487ef0611 0x161428783db09a9 0x18cc2ec8cb90802 0xa6c0ed88af0c5e)) (q (w 0x250c4cf873d0f26 0x313c36786d70cda 0x9a42d141b384d2 0x23dc400881f0c52) (w 0x77e46d88c91906 0xe641b485191205 0x207c083812d00c2 0x1b3c36b89430d1e))) (q (q (w 0x236c46482690e36 0x210c39a41e3830e 0x181448c892104e6 0x2dcc55485351206) (w 0x8bc02786290f6e 0x22c41b58399072e 0x247c0f180eb077e 0x236c4648495078a)) (q (w 0x78e22780d3093a 0x240c3438943194d 0xeb40278b73025a 0x13e030810710a6) (w 0x13c0758b571885 0xbf40838061005a 0x248440f83e70732 0x78c43887851576)))))))) (q (q (q (q (q (q (q (w 0x232442980d3089e 0x13e0c3847b11b6 0x77c4908c2b10e1 0x200446d8441009e) (w 0x11ec1e2878483bf 0x8165e88bb883c7 0x240a103c4411149 0x8b622081ab149a)) (q (w 0x207c48f82fd05c9 0x93e3ee88011242 0x12da13acb750dc5 0x312c0b98645047e) (w 0x183c2b185610186 0x2ac27d40c385fa 0x1c3a055c94b0e8e 0x2aba061c60f0186))) (q (q (w 0x9d4061826f0c1e 0x1b8c49386a50f3e 0x11bc07e83d308a6 0xbf40bc84e9121a) (w 0x1b02061c5610ac6 0x76c25b869b096a 0xa6432a85e304de 0x2ac2b185610186)) (q (w 0x93c60e83d3024a 0x110407e8451065e 0x1f744868abb0986 0x13a42488801023a) (w 0x183c0638c8311ee 0x207c17e848f123e 0x6ac103892108de 0x4424684850026)))) (q (q (q (w 0x2ac36e8ca68157 0x207c17e811d0fba 0x6ac103892108de 0x2ae24684850026) (w 0x240a061c31509c9 0x4c52681ab0156 0x2ae220848d090a 0x12c403830b0de9)) (q (w 0x267c4b586e505d2 0x24c43c3878d0f1e 0x183c2c184e90d0a 0x8bc2db80848097) (w 0x305c1cc8a0f005a 0x247c02588f7067a 0x114c48689191242 0xf4c2bf844106fe))) (q (q (w 0x283c0a9404b840e 0x222a0a9c44f0732 0x12c481417386c2 0x2aec0d584c3149a) (w 0x11042bf815f0136 0x2ac2468485091e 0xa4c06182ae8097 0x10a447d81c90632)) (q (w 0x207c17e85168187 0x54c3ee80c311ee 0x10a40558121001a 0x12c44d82070f52) (w 0xd8c261846f01fa 0x8b4220898d0bda 0x54c4b783ac8187 0x4820a9c3630882))))) (q (q (q (q (w 0x30c2c0837b00aa 0xd8c261846f0156 0x36ac0a940558096 0x130c02a812706e2) (w 0x6bc02584290156 0x191a025c04b0f52 0x15630286210992 0x2cd2055c94514ad)) (q (w 0x2232061c48d090a 0x13143ca41218016 0x12bc17e8b5e82a7 0x5b60b689e88357) (w 0x4560ea81150535 0x5b6134816d0535 0x71a116c3c50c7d 0x14042288037044e))) (q (q (w 0x9d62f485eb19ea 0x21fc02182a70f9d 0x14d46d183a08087 0xa1e02188da8503) (w 0x1b8404487570a9d 0x1f940138040856f 0x21fa020c26918ea 0xadc65242bb90ea)) (q (w 0x18d42be42b783ae 0xb4e0778c16858f 0x70c283822b0075 0x247c12b83d68077) (w 0x243446d89030f6e 0xd40e486a10387 0xec092857d0a0e 0x1da01ac4410bea)))) (q (q (q (w 0x1abc4ea8b39033e 0x5bc2a882fb05ea 0x75c13484a7056e 0x240c49088e90b06) (w 0xd4247890d11b6 0xd24093837f06c2 0x17c42208cc5002e 0xd9c2db83290bd6)) (q (w 0x14ac1d2839907e2 0xf241d085370a6a 0xaac306833d176a 0xf2419e83a10a6e) (w 0xa4a00bc60d176a 0x5c0e28465058e 0xd9c2db83290076 0xe642fa85f9074a))) (q (q (w 0x18341e483a10a6a 0x223200bc33d176a 0xe8429b80358542 0x2ed430683c9067a) (w 0x19340e181c88077 0x494155830f161a 0x5cc226813f0882 0x1b642d580b706fe)) (q (w 0xf3428381c703fa 0x14d429b8495091a 0x15c02d8b010692 0xe84295844106fa) (w 0x18341e4833d0732 0x5c15e803b079e 0x5e2fa8bb50886 0x298201dc3c50935)))))) (q (q (q (q (q (w 0x5f4254805b930a 0xea09fc2cd103e 0x2ed422180170a62 0x75c6a041c38c1a) (w 0x63c04080fd04d2 0x20648c8257111a 0x15545e686471241 0x240c04081b10a0e)) (q (w 0xf9c48c87b70172 0x247c1f4841707ca 0x125c0b582bd08f2 0x17ac19e81c301de) (w 0x5c1fd85f50be2 0x11045da84430c1a 0x70e1f280088103 0x19920e2c25319b9))) (q (q (w 0x15cc0e1422b859a 0x70e2fa839d0776 0x160c40f82fd056d 0x160c253876e858f) (w 0x1edc400818904ae 0xa1c47489191206 0x12644e581c905af 0x11042fa85eb0a0e)) (q (w 0x5be0eb816e85c7 0x1da40b789cb1241 0x240c3db82570b8a 0x155414388e91232) (w 0xfa420b83e705c6 0x14dc29a852b0a4a 0x17ac19e80810386 0x14c41fd83c90882)))) (q (q (q (w 0x2ed4221860d002e 0x3cc0b58034802f 0x5e3068441002e 0x12345a78b2b02bd) (w 0x15ec03d833d090a 0x20600b8719176a 0xca0b5c4171655 0x315a019c39900ae)) (q (w 0x11ec01d40578a56 0xb9c23483990a4a 0x5be03d811f06d6 0x23a4400813f123d) (w 0x22141158658827f 0x4fc15387eb111e 0x275c273828701a6 0xd241c783e50a4a))) (q (q (w 0x1ec02b8c170716 0x2ed42bd808102de 0xfec19e82d30e32 0x4fa0e1c017078a) (w 0x263a171c3fb0a4a 0xba40e2808f0582 0x1d0439d85550d3a 0x243425484db173e)) (q (w 0x248440f818904ae 0x105c5c087b705ae 0x240c40082e307a6 0xe7429b88e91232) (w 0xe2c09283fb0386 0x1ec02b8c1701a6 0x15ec040816f050e 0x5c1698719176a))))) (q (q (q (q (w 0x65c0194057867a 0x223409f840f0f6e 0xd9c47489190a4a 0x15c1d083990a6e) (w 0x1ec040816f050e 0xcf41c58bb50af6 0x305c069871905a6 0x1ec1944033802e)) (q (w 0x11c202bc3a1072e 0xe2c5da88b1065a 0xcc00b8719067a 0xe2c13a860a8103) (w 0xcf40198535002e 0xa1c069813e811f 0xe74244836b011e 0xe2c040807b001e))) (q (q (w 0xf141fd8c1705a6 0x14d402b84150852 0xcf45da80170e32 0x16a200bc0330c1a) (w 0xce24d8d430ace 0x15e60b802d0109 0x10b420a80330886 0xe741cb83c50852)) (q (w 0x1ee29a8017067a 0x14d424a84890065 0xdc0e340819136 0x4fe29a8af904c2) (w 0x1394279819b00ad 0x14d400b833d013e 0x305a02bc7830852 0x27e19e802d09e6)))) (q (q (q (w 0x24840c38b0f0409 0x1f7448f88e91002 0xfec2e48ac700aa 0xdc14083a10a12) (w 0x14d400b833d005a 0x93a0b7c04b1906 0x5bc1b9844912d2 0x110464180170c1a)) (q (w 0x2be40d8829482df 0x309c09f888c8313 0x2be464181890392 0x12c040847b0936) (w 0x309c2d781c6827f 0x20020c4caf90a6a 0x6243ee891f027e 0xec57c83a1005e))) (q (q (w 0x2040b7847b0936 0x5c19e804b06d2 0xdf2017c07b0a6a 0x2232040c3a5019a) (w 0x15e1be8b8100ae 0x2fea066c02f00f6 0x1d940d481c90c06 0x110c23e8187182e)) (q (w 0xd940d7803311d2 0x14d448f82cd019a 0x5c3ee807b0102 0x20601788db1002) (w 0xdc1f785d1038d 0x12245148ab108f2 0xde03d85350102 0xdc6a9890b00ad))))))) (q (q (q (q (q (q (w 0x2cc017807b067a 0xc241821c805f 0xbe29a8017005e 0xde29a833d0775) (w 0x15e00784150ae9 0xe741cb842d0109 0xdc60b80e90652 0x122c02b80170c1a)) (q (w 0xcf429a802f092e 0xdc04f8280806f 0x14d419e802f0916 0x15c1a083ac805f) (w 0x305c24585f5057a 0x14d430680f7092e 0xde19e802f088a 0xeb41cb84290065))) (q (q (w 0x14d43068329074e 0xdc19e802f088a 0x15c20f8d9e8067 0xd042fa83ae806f) (w 0xcf401b803280af 0xce29a802f00ae 0x14d460b82910a11 0xcc221833d005e)) (q (w 0x23a409d8920806f 0x17243238287123e 0x122424280370aaa 0x311c6cf83fb08fa) (w 0x14d402b83b30bd2 0xbc23d84450c1a 0xde0198443067a 0x61c26f892917d9)))) (q (q (q (w 0xa1c40087dd11d2 0x182c01b4057802e 0x26fa01bc5350bd2 0x110c60b80370522) (w 0xbe29a802f0066 0x236a019cce9103d 0x229c40f403792fe 0x20628e881e80f7)) (q (w 0x207a042c49111d1 0x214400809f82f2 0x316a059c0170fba 0x1e40b540cd81d2) (w 0x24f44b5898a81d3 0x1f745a680b28277 0x3342bd40b3802e 0x336017807f00f2))) (q (q (w 0x236c084875d114d 0x2cc00b87dd1906 0x10da09fc49111d2 0x1244474813f01a6) (w 0x5c3ee802f1232 0x207c06687b700c2 0x5c03d87dc819b 0x5ae6468920827f)) (q (w 0x1d04348810f0269 0x1f7403080b3027e 0x55c48f413f802e 0x25a41b189211562) (w 0xdfc134804f08d2 0x111406388db0882 0x200400b87dd067a 0x4fc46d8c83019a))))) (q (q (q (q (w 0x15ec0ef8a0e809f 0x236c641802d009e 0x1f74017837f027e 0x4b2027c0cd002e) (w 0x31e08781d716f2 0x1e448187b704ae 0xb407d857b0246 0x246419e860d01a6)) (q (w 0x18405980170fba 0xbc242809b019a 0x13c474804b11b6 0x1dac06e822a805b) (w 0x15541148ae90526 0x2aac06040fb8a0e 0x25ac544862b12b2 0x1bf435886af1296))) (q (q (w 0x1edc12b80fb0362 0xe44481822f0b06 0xf4c30789d70a56 0x247c49085f90bea) (w 0x123c02f8c1702be 0x246419e802d091a 0x243400b87dd115e 0x121404d80cd1002)) (q (w 0x23a402588db005e 0x33c4272402d809e 0x2cc23f8a608183 0x5c3ee80dd00c2) (w 0x2004247891f059a 0xcf40168445019a 0x146a016c04f11d2 0x2fb42a18d4701aa)))) (q (q (q (w 0x31a027c6870e6a 0x195c412825500d2 0xc0437486ed0cfe 0x27542f0826f0d06) (w 0x250c4cf829d0536 0x1aea066c1d7009e 0x181449082fd095e 0x3ee40f846703ae)) (q (w 0x320c1df80eb0af5 0x7bc0664123805e 0x14ac42f40cd9536 0x54209fc90309da) (w 0xe6424781af06ce 0xcf401784850136 0x36244584151805a 0x2ac4149810501f2))) (q (q (w 0xfec02b41578c6a 0x22c41ce805306d6 0x41406980f701f2 0x18340ab82290526) (w 0x544016802f067a 0x1a446954057879a 0x105c26f87b70e82 0x5c3ee80b307f6)) (q (w 0x240a0abc15111d2 0xe6c1a483651aea 0x320c55888db02ae 0x15c0e082910afa) (w 0x5c3ee802f067a 0x26fa02bc3cd005a 0x35d20abc5f70516 0x1acc3db416f8692)))))) (q (q (q (q (q (w 0xe6c1fd841709be 0x24644748ab102de 0x78c19c816a82f3 0x25ac37e87b7082e) (w 0x137c3a087350d72 0x2464474890307f6 0x5bc1cd416b923e 0x320c46d817902d6)) (q (w 0x13b40d882911206 0x140428485e90bde 0xbc19e815700ae 0xb405980170fba) (w 0x160c61a405782a2 0x24f41da4157894e 0x13643a08735124e 0x3320b5c8e912fe))) (q (q (w 0x43c027883f0952 0x243445781d71536 0x2cc0b5404f8fba 0x54400b87dd1206) (w 0x14ac1488c8311b6 0x34ac3db40cd80ae 0xc9434786d9116e 0xa6c28386e30afa)) (q (w 0x125c14982670bee 0x3dc0c684990a46 0x13c0eb810f1002 0xbc48c833d055e) (w 0xb405980170fba 0x14ac481815111d2 0x3ea027c0cd00ae 0x48c1b580f703be)))) (q (q (q (w 0x13c46d8c830882 0x23a402b852b1206 0xbc48c837f02a2 0x1dfa027c0170fba) (w 0x145433681d903a6 0x199431787530f26 0x15e16685830c1e 0x15c49080190c99)) (q (w 0xfb41f780dd059a 0x123c0d78801123e 0x14ac1a489030922 0x26c1d0839911b6) (w 0xcf447484850096 0x1f74457802f1232 0x13c016890d002e 0x26ec07e81b28033))) (q (q (w 0x16cc55e40578c0a 0x242066c6330c5e 0x19b45368225036e 0x2bc433a80cd0f26) (w 0x136c1dc881f028a 0x15c24e887104e6 0x19ac0b0815d0ea6 0x1a242f388db14c2)) (q (w 0x243406e822b0e6e 0x111c01d4057915e 0x15c481403b8732 0x236c01d834906d2) (w 0x134448688af0bce 0x8ac39b868902aa 0x246419e891f01ba 0x2cc00b87dd005e))))) (q (q (q (q (w 0xee00c804f005a 0x247c087897f17c5 0x2cc00c80170fba 0x2004291820711b6) (w 0x365201dc02f0076 0xca02bc26d16fe 0x22bc02b83a30872 0x1a4402783d3121a)) (q (w 0x81c46d807b0e82 0x5c3ee80b30032 0x95c45b87b68123 0x176c01940cd84a2) (w 0x252c048855d0c56 0x81c46d807b0e6e 0xec16688010a46 0xbc48c80170fba))) (q (q (w 0xce027891f0032 0xee01783650171 0xfec40f84af1329 0xd8c0b38399019a) (w 0x160c0ab88db1906 0x246419e803b1206 0x64027802d0166 0x148c0198921123e)) (q (w 0x153201dc88d005e 0x1e1c4b5813f161e 0x248401d88011772 0xbc48c833d0066) (w 0xce48f8019009e 0x116a01dc0570f39 0xd5c49e899f152e 0x33a2048c4a50b0a)))) (q (q (q (w 0x13644a6855d145a 0x25e40ae40b98952 0x2c2c09640cd89b2 0x1bc12b80fd0b86) (w 0x240c3db84690b06 0x14ac1fd841707ce 0xd8c490839d0732 0x320c0698ab1040e)) (q (w 0x1f740178919067a 0xcc01680b3002e 0x1a443a0807a805b 0x126440080dd0262) (w 0x64019802d11b6 0x5c3ee80b3009e 0x24f4253898a8033 0x160c09d403392d6))) (q (q (w 0x321400c407b894e 0x5c3ee802d11b6 0xb615485248033 0x153a059c1091265) (w 0x97207dc2b50462 0x322c18241238016 0x236a09dc5830bb6 0x2fa446d413f8396)) (q (w 0x2c61c41519192 0x12fc3c241578f0a 0x5ae087893282cf 0x7c2ac866114bd) (w 0x259a00fc4f909ee 0x65c2a9416f85e6 0x62658c863682f3 0x60408382fd128d))))))))) (q (q (q (q (q (q (q (q (w 0x40408586528353 0x37c0348d108203 0x1d4549868a80d3 0x10ac43584868217) (w 0x47c45841b18c0a 0x75c14f41b3823a 0x20c40041c1902e 0x572041c60f103e)) (q (w 0x255a0b6c66b02da 0x70e2c1854d153e 0x2ba0e3c4af0409 0x97c31e80bd07d6) (w 0x1f603e819703fa 0x2be005811d0f81 0x55a0cbc3451515 0x35e45754157891a))) (q (q (w 0x76616686328397 0x5b20efc56b0ba5 0x5b636786d71286 0x83c05a83e50ba9) (w 0x81629388f30b2e 0x2aea107c119107d 0xc6a10ec4950912 0x356c4b242258606)) (q (w 0x1324265815e8453 0x261c09582ea8457 0x18a40dc82690632 0xde43f3422f8dfe) (w 0xd1c0d68441074a 0x22c20d6c00b0e92 0x1c546bb88450016 0x11c4154231864e)))) (q (q (q (w 0x1cb4118837f10a6 0x22c2118c327002a 0x12c1938627035a 0x123c42b41ad8af6) (w 0x36ac1188327035a 0x11c45841ad864e 0x1cfc197822e8463 0x214c005872f035a)) (q (w 0x6b61938d99064e 0x8c2117cd99064d 0xc9c415837f002a 0x6b400584568463) (w 0x8c438a88b1045e 0x35dc563872c835b 0x36ac397857b0a66 0xc9c30687150016))) (q (q (w 0x293a0d6c8b1035a 0x10a404d422f81ba 0x78e1f381e28137 0x1872118c00b1961) (w 0x18144af401d803a 0x5d61d28174849f 0x2f7a105c6050415 0xbc122425d805e)) (q (w 0x69e02581a6848b 0x34ea12fc57f078d 0xc03e42618a8e 0x1f62c789308007) (w 0x3ea136c31f0c31 0xc0c0d840fb846e 0x72e1a881ca8363 0x56205cc1810171))))) (q (q (q (q (w 0x6dc0cf415983fa 0x4be09787cc833f 0x22c20fec6031775 0x4a408542379092) (w 0x2b1c29c871503ae 0x34c23886ff0372 0x15ec0058a8b0e5e 0x8dc399832d035a)) (q (w 0x7c43168d648217 0x42c45841ad83ea 0x1814262817a83eb 0x11a0bdc04b0882) (w 0x1ccc00a800b08ae 0x7d439688b1046e 0x21d438b40158e2e 0x221a0fac0151162))) (q (q (w 0x221211bc90d008e 0x9be00587d5054e 0x59a13ac4010959 0x240fa41678986) (w 0x48c140c013001e 0xa2e3d28ac117ee 0x57a148ca630f99 0x4844424293890a)) (q (w 0x73401881f48243 0x14ac276824907d2 0xc61b486071622 0x73640a81070631) (w 0x2052124c53d0c15 0x23840eb88091706 0x17f443a8d0b04d2 0x2f7214ac00b11c6)))) (q (q (q (w 0x82c31d829f892e 0x132c14f42a98016 0x3d607a8448853f 0xad6278800506b1) (w 0x75c36d80bb0561 0xbc4187830d010e 0xd1447388810c9a 0x238c15a88e11a72)) (q (w 0x27407e88bd0fa2 0x311c6d9823107de 0x2c64085fd0882 0x20f414f80f51516) (w 0x3d6154800b0416 0x23a214fc8751101 0x2e7447140f581ea 0x239a154c5570016))) (q (q (w 0x110401642b1984e 0xad64078b26805b 0x1b3c336899f0f26 0x17845ac8b4a857b) (w 0x267c4ab8b270b02 0xde2169c1d71286 0xb5e1d28c2b0906 0x267c4b5813b0eed)) (q (w 0x1161a480448277 0x238c171c0511029 0x1cc36342e58016 0x2e7433781f10436) (w 0x75c0dc801b16fa 0xc60d080308437 0x2da173cd0b11c1 0x2f6a05dc0bb02c6)))))) (q (q (q (q (q (w 0xfec3f641638882 0xc066d288e285df 0x27d2182cdb111d1 0x8ee1298cb70476) (w 0x3562001c0950005 0x9842dd4095858a 0x734471430790c6 0x12242d441cd91c2)) (q (w 0x159c27685270192 0xc2e1f289a68613 0x90a188c1071029 0x15b457982db078a) (w 0x12a410742438c36 0xc5e06e8d04862b 0x149218fc2e10c6d 0x1d0c459428d851a))) (q (q (w 0x6c2192c605098a 0x97c0af84330006 0x15fc11e863f045a 0xc3c3264003898a) (w 0x6c66bb890482bf 0x311432683ef0649 0xa4a193c4c50882 0x8cc3a183f31856)) (q (w 0x15fc2628441188a 0x3c00a42338c06 0x8f410580090026 0x5bc0a34009845a) (w 0x4e20c8280801f 0x20d400ac48d0501 0x1214140414785ee 0x5be632848d0832)))) (q (q (q (w 0x8b656084850029 0x139411ec4850135 0x131c26082808527 0x1f4a149c48d0526) (w 0xca63de87d5151a 0x17c462c8bc308cd 0xcb6302864b0c9a 0x1f4219cc1871a8d)) (q (w 0x154140433f860a 0xb4a121c3e10486 0x11ac23485f10692 0xb4e52880fd0c0a) (w 0xe0cc80d10005 0x1ed417982f90d7d 0x1e940a9828081a3 0x4ac35581be82a7))) (q (q (w 0x782012c0250202 0x2f2a02ec91700ba 0x167c16d410184d2 0x4ae3028d290486) (w 0x1254115821d1889 0xa020f0c57f0c0a 0x340fa421d8912 0x11d2003c011000e)) (q (w 0x41c6d3400d800a 0x11040798c2a8023 0x6a60d4881c81e7 0x23042c182a31021) (w 0x39c43981f48487 0x5d43c240e78882 0x34e411541758192 0x106c212828085b7))))) (q (q (q (q (w 0x92e12588ca8683 0x239a1a2c0a71031 0xb2c1a742e585ca 0xb46168881e868f) (w 0xb341a7c79711ed 0xd8e028880a86c3 0xada0ffc4af03fd 0xd9e2c183659646)) (q (w 0xdae24b848b0501 0xdb616282cb0d7d 0x2ac21b8c20706d5 0x100c1c4437987c2) (w 0x1d041a380950c56 0x1a444cd894b0d6a 0x128425586890d1a 0x183c03a8781026e))) (q (q (w 0xdb417f892c812b 0x1a444b58a5701fe 0x11cc41687410e6a 0x3fe0c080df095e) (w 0x313a17fc5c1035d 0xd1e16680dd0eea 0x281a181c0070605 0x1c16c436d800e)) (q (w 0x8d6003823485b3 0x285216ec00705b9 0x1c05a437b800e 0xdf60038d18816b) (w 0x15ba1c4c0071835 0x1c05f438b800e 0xe360038448817f 0x16da031c00700c5)))) (q (q (q (w 0x1c029438f800e 0x896003822480a7 0xa32102c0070409 0x1c095428d800e) (w 0x4ae037817e800f 0x7d20bfc107068d 0x308c29240bf817e 0x136a1c8c6070882)) (q (w 0x240c1c8817d06ee 0x207c25782fd03fe 0x246447488c90812 0xddc016892086ef) (w 0x6940d943779002 0x181422081630416 0x6cc07384ea82c7 0x6960698b8481cf))) (q (q (w 0x247c40f817d038d 0x200447488c90812 0x34c24e805a838f 0x82c0b18b85188e) (w 0x1104302891f059a 0x23a4156881f02fa 0x3c40cb405b9002 0x110402d80e701e3)) (q (w 0x10244008361055a 0x248446488e9123e 0x16e48c8377038e 0x2a3c073cc7d18e9) (w 0x1da0e3c26902c7 0x32f43378a51007e 0x71c06c80e103ae 0x262448181b9024e))))))) (q (q (q (q (q (q (w 0x1c6447b89210366 0x2464220801903c2 0x200402d82ad06fe 0x1d8c00b88f6807f) (w 0x247c48c82ad1002 0x248201fc05b007e 0xab44818009058e 0x12340b3825e8013)) (q (w 0x1e5c47b82ad01e2 0x123c48f82cd0012 0x200401f8919111a 0x174a004c03f0096) (w 0xc2c509846903c6 0x3c403185670366 0xbf46528cbd11ee 0x122424a8785103e))) (q (q (w 0x240c44680091002 0x5243c3403f855a 0x200401f891f1772 0x5b4627403f91d2) (w 0x82c2208b8501a6 0x241bc891f059a 0x2004474881f02fa 0xfc490890303ae)) (q (w 0x266c0ad877a807f 0xbf462582990dba 0x127440f832f02fa 0xe3c10f80fd1516) (w 0x23dc558836f1846 0x12240ba88731242 0x2004156844106f2 0x16e30382690012)))) (q (q (q (w 0x21cc0ba80f1017d 0x22c1d840778882 0xf342e9408b811a 0x22c52d408d884e) (w 0x2343db407380e6 0x5740a0814300e6 0x1ad4457890d02c2 0xf0436b866b0daa)) (q (w 0xa040d2817d059a 0x2d461b8055103e 0x6e443289210b2e 0xab4220807711ee) (w 0x9a447480091002 0x232401f805b123e 0x8b201fc8e9111a 0xab4446803f0332))) (q (q (w 0x2c7c652403f8012 0x200401788f7197a 0x240c490803f0012 0x1ce01788f680b7) (w 0x45c17987530429 0x15842b18ca5022a 0x247c5ce8cbd059a 0xbc1bc88f7103e)) (q (w 0xfc1bf80091002 0x26481805b04d2 0xe1422087191161 0xab401f80090342) (w 0x17d423c80588013 0xfe0fe88c5088e 0x207a02cc4990011 0x2464474890303fe))))) (q (q (q (q (w 0x65c47b405b9242 0x247c33989a10366 0x240c24c80ef0882 0xab4004818f0c0a) (w 0x16e02d8919111a 0x247c045c9f7103d 0x9a448181d70932 0x2641bd408d8012)) (q (w 0x19cc438811d0366 0x63c077844105be 0x223404689210c0a 0x23a402d8009055a) (w 0x23624c891e80b7 0x128c65940998012 0x2f5c13a81c509b6 0x2fe0c18257081e))) (q (q (w 0x23a4490808b0131 0xdc448181d704d2 0x24248805b0012 0x248461b852280b7) (w 0x122c61187848117 0x249c14c849701fa 0x11044a482fd0f3e 0x110448f881f0116)) (q (w 0x181c00482690932 0x6b2045c8e900b6 0xa641c980fd18ba 0x1ae433687471296) (w 0x102c3cf8799124e 0x6e44f8894905fa 0x1543c2409984d2 0x11042cb8c3705be)))) (q (q (q (w 0x15404c892080ab 0x2434077807711ee 0x240c785b100b6 0x223402c891f055a) (w 0x2324474808b103e 0x154248800880ab 0x1d1c3cf824080ab 0x16614c86dd124e)) (q (w 0x29dc0dc89b51945 0x2484018860f11ee 0x24642478003123e 0x29a404d819d065e) (w 0x154156805b0116 0x1cac24040038556 0x73c3cf861f124e 0xda430389f71292))) (q (q (w 0x2484134808d05fa 0x16c001881f0012 0xfa004c8e900aa 0x22c2018c52f06d2) (w 0x24534877d0786 0xda4001852f0062 0xab402d80550342 0x94c0e98a868007)) (q (w 0x3ec0f94009838a 0x2ac5c1403183a6 0xc44111403f820e 0x2c471826903ae) (w 0x289402284d480ab 0x1a3434887090e82 0x12643f140458812 0x180421f8181030e)))))) (q (q (q (q (q (w 0x247202dc4410812 0x16c0168c670352 0x28944e384d480b7 0x2aa41e88349093a) (w 0x206203bc4090c02 0xeac386892714a2 0x4cc0698451065e 0x10fc0c0807701fa)) (q (w 0x1d4300800b008a 0x252022c4410812 0x1de48488ab1a92 0x22ac03b80ff1039) (w 0x250c16940779212 0x4dc3c08687093a 0x3524005890100ea 0xe1c51b8a568117))) (q (q (w 0x24ec31d834901fa 0x34c228832f0a96 0x24741058d490116 0x246c03a800b00ee) (w 0x180400582490882 0x1efa022c05b008a 0x1f543ed805b83fe 0xb43f040778016)) (q (w 0x1f5203bc04500ee 0x22e3f0800b00b6 0xb5a046c0450fb6 0x2aa431d8281092e) (w 0x2c10584410c02 0x2e0418680ba812b 0x934196809d010e 0x2c6408c490462)))) (q (q (q (w 0x30ac24b8372810f 0x2fc3d080870456 0x1cf410087bf000a 0x1b84371894b05d2) (w 0x134452887c70dba 0x1f6c22087d5024a 0x25407e800b0fbe 0xc0228077011a)) (q (w 0x231c0058242808b 0x1de02287cd0006 0x11403b802d1199 0x1f3412588cc80ef) (w 0x1eb416d8086811b 0x8043f880bf092e 0x252c174873d0e36 0x1b7437086e31336))) (q (q (w 0x2044002826914a2 0x2c460889309a2 0x3f43e688cb118e 0x92443e808d012a) (w 0x11403b86010016 0xd8c44840458006 0xd0c29240778242 0x180413481d70446)) (q (w 0x33cc00588e30882 0xb944764087891e 0x23603a80870b3a 0x3f43fc8177068d) (w 0x130c6118491034e 0x1104300800b02ae 0xd1c3ec40958006 0xf440d380fd02ee))))) (q (q (q (q (w 0x5626180148133 0x5fc3ff80511009 0x25404c81a702ee 0x14600180150922) (w 0x1d402880771115 0x21c2ce808d0246 0x14603a8003008a 0x18bc3c9892714a1)) (q (w 0x1ef42ce82cd0c1e 0xf44248848f01fa 0x2c3ea87d1002a 0x1443e887e10246) (w 0x69a028c003008a 0x123c4658015025e 0x14445e887d0246 0x152028c003008a))) (q (q (w 0x1d407a87f501ba 0xc02280510fa2 0x32c187815280ab 0x2c10584c5065a) (w 0x1dc02a88bc80ef 0x116001804500a2 0x2212028c2bd189d 0x2c442858306ca)) (q (w 0x1141538891054e 0xa9c44540558006 0xc022805500ef 0x3bc540805080ab) (w 0x2aa4615834901a6 0x42c624811f0456 0xa9c300844101e2 0xb444789a11106)))) (q (q (q (w 0xa9c0058885015e 0xc022805500ee 0x1a1409d8786808b 0x205a028c60f09d2) (w 0x9a402887d3014e 0x1561bf817280a3 0x21e38d86d303b1 0xae430a8cd30ee1)) (q (w 0x16242c586dd11de 0xbf46858c4b0452 0x6041518c43020e 0x2c4838819095e) (w 0x2c0a046c12504d2 0x58c40b409581ce 0x288204cc2691046 0x2640ff81070632))) (q (q (w 0x236046837f0a6e 0x20143fc81ff0fc5 0x2c04680dd0932 0x1804305837f02e6) (w 0x2561348094811b 0x210c528849d165d 0x7fc41040999286 0x234491800b120a)) (q (w 0x1f82046c37f02e6 0x2c04687d500b6 0x1141bf81730006 0xc64050809480b7) (w 0x75c2c181b90cde 0x1f4447188ed11c2 0x16c2ce8d0b091e 0x5cc00186010016)))))))) (q (q (q (q (q (q (w 0x241a02dc04506fe 0x2c4c2a8408d868a 0xa0c361855d01ae 0x1b3c17a8b430c56) (w 0xadc16a8c710f0e 0x9a42c1860f0132 0x367a04ac1d7024a 0x2014291899104b6)) (q (w 0xcf42848555010e 0x288447d81c91906 0x2c04689a1012a 0x5cc134837f0c02) (w 0x14447d408786fe 0x2c641808d1342 0xc04380d30c02 0x16c022837f02e6))) (q (q (w 0xdfc0b980030116 0xb8c4764051808a 0x5cc005804b11c6 0xacc3e9408786fe) (w 0x14404387d51342 0x5cc001800b00b6 0x2082028c04506fe 0x9a40eb88091706)) (q (w 0x16e005890511f2 0x2c40c89a1102d 0x21e1bf817300b6 0x266c38d84970fed) (w 0x93c5c182810dba 0x2c477826903ae 0x148c3fc408b840e 0x21c04587631342)))) (q (q (q (w 0x5cc005820700b6 0x21e15981e106fe 0x1f4c4d081e10fbd 0x180400587d51a16) (w 0x2202045c37f02e6 0x22a046c04b052a 0xc0228051010e 0xdfc1b3817280a3)) (q (w 0xa9c093826f1122 0xa9c016888e810f 0x21c04788831342 0x49c1bf817304de) (w 0xc0228051054e 0x11619981bc805b 0x1466bf822f0ff1 0x2414043c3751031))) (q (q (w 0x9bc47780510932 0x16c4023800b11fa 0x88a028c2690a66 0x125406e82810686) (w 0x1d424c84890fee 0x11c30087d311f2 0x1104134802d0b62 0xc5c527408b8006)) (q (w 0x11c10b812900b6 0x23e0eb82690b62 0x125419483430501 0x23c3ef84990912) (w 0xb4300800b0116 0x22e0eb80030882 0x9a447d89f7102d 0x2c4527408f83ae))))) (q (q (q (q (w 0x9a403a812905d6 0x86a04ac1b903ae 0x6c30782c500fa 0x2e742a280950fc2) (w 0x11c028808b011e 0xb400185330b62 0x23b200dc003158e 0xf42028c8e1042e)) (q (w 0x8b40ca84e1001a 0x1443e8400d8882 0x16c4005800d11c6 0xc00d8ac70a66) (w 0xa0200dc0cb005a 0x23ba028c3e1092a 0xfa03ec8fd010e 0x75c04a88170302))) (q (q (w 0x1431d403f84d2 0x82c22083591412 0xfc03e40058016 0x210201fc00b00b6) (w 0x13a41348045808a 0xfc3ea87d318ee 0x82c028800501a6 0x6c300800b00e2)) (q (w 0xc01685b1008e 0x2c00681cc800b 0xc3c196400d9a72 0xfe00584c50516) (w 0x1401f800d0fa1 0x32c00d802d0006 0x366118a08800b 0x6e00187a90059)))) (q (q (q (w 0x1201fc0470195 0x11c3e340058036 0x14cc02088828037 0x266c3a386b50eae) (w 0xa5c36e86e1158e 0x221413481d705fa 0xa9c448880b0016 0x4e409e800c8083)) (q (w 0x18040918749045a 0x3615388810882 0x24ec19783491349 0x110407786ef1516) (w 0xa9c441800b110a 0x34c022827e80b7 0x9a402d8b851502 0x220c44781b909d2))) (q (q (w 0x82c153887d110a 0x34e402884410016 0x134400580410416 0xb400287a9001a) (w 0x1609f80038006 0x36001808111b5 0xb6204865b103d 0x331a01bc003006d)) (q (w 0x1dac11d4041858a 0x250c00740458d62 0x7e411f814c801f 0x44434987610b22) (w 0x1ac55988550c8a 0x1a1c35287290f3e 0xd2c62f86e3124e 0x28040fd82fd1886)))))) (q (q (w 0x14625d860f0212 0x33fa02dc3f5035d 0x12242e785d7078a 0x9fc21d81a280d7) (w 0x25ac4b1845d135a 0x1cd4493866d127a 0x1e2426e83530e82 0x24344578921094e)) (w 0x2324204800311b6 0xe3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(1,1761333),(2,17047683125),(3,9408979020804116897844),(4,508963388110790664),(5,2040039),(6,16644038709),(7,8377397775155182643893644088827929),(8,1261024940040331272),(9,1085491219885859020),(10,123710025187543),(11,15369576601),(12,16644874441),(13,1121479877615747096),(14,9335137994714801250492),(15,59152937974807478257833098148273266694),(16,77078245480486929828659399),(18,732890728837639914272332111893),(20,5172623587370187814919665049829428),(21,515044718053547161499015979150),(22,9150094020649983483929),(23,16175112393),(24,115465624975089177826025480),(25,15237582622516415488022),(26,16644251700),(27,136345952182325),(28,1049454175321366676),(29,58491711169031809867262145437702029337),(31,1121479877615747125),(32,20771479621278345034845632212507205676),(33,16711860310),(34,15348254081408953655343),(35,136902150586440),(36,1459210814321369092),(37,15101255881),(38,129659876868988179732037639),(39,136354811420724),(40,2576175538527269965763982647353369),(41,72544109497566629081940020),(42,16107774064),(43,123622995624126565484593177),(44,21103786595463052248763070833339129878),(45,136354543165583),(46,1148550411634647231),(47,9408920465210988494996),(49,1139543212245393585),(50,5172640921855763515111249121124542),(51,1148555360644612191),(52,2213847999418753818629),(53,9335169526511611740336),(54,139654620438559),(56,5152346118037470218073221647040534),(57,136355616727140),(59,136905305038960),(61,124826276857168573766492182),(64,16644038743),(65,1116978478018699361),(66,16644284512),(68,4686022494356817559590),(70,9408960992110076231705),(72,15237519568273341603919),(73,1333127614658977809),(78,126457260597391),(79,136341656674329),(82,389300641935207681905832873525591345864708),(84,4685909891718997868566),(86,62871780364736985262334092),(87,1121514518138265747),(89,28412966809682179250135060),(90,1148550411634352305),(92,37783101264014817846616089),(96,9408956494008477647008),(97,15101182144),(98,1062177338641738441851440119827),(99,31133049804735902688378888),(100,1085494519158989007),(102,29319919383774186656972820),(103,1878069771674361909),(104,119695093600579740055552004),(113,1033125766064871882756),(114,19949194611137382822494212),(116,932355636938809479),(117,10000425012),(118,9298194951023394218009),(121,118211258556468),(123,10537312308),(124,10000310324),(128,169333179719725),(130,103365100068916),(137,1787976885251268612),(138,170427658002439),(141,1540282755446284295),(144,1572966),(145,1121520016971981000),(146,67),(149,10330316306611169296401),(163,1148550411634614462),(168,103372308125991632708026390),(172,5172638442649035714316601402818702),(175,1148548761762930849),(181,3468379737510031597588),(183,1085491220154163353),(184,1540284404982276118),(185,16107044936),(186,9150670555079096615127),(188,62871559080369843699064974),(189,77077507516134640141353094),(196,9335178533160573436076),(197,4169401061500938010641),(198,106115556941876),(200,9408924972659309617328),(203,125908510998661),(207,767554864101150264854581649426),(211,1121520017173307552),(213,38387564200851428121821215),(215,16644841678),(216,9298194909239469219865),(223,89471284000410157895974916),(224,68913457754040667925676119),(225,4686036006804967374918),(226,1657386792192180271),(229,38387195256955056484040735),(238,16644841596),(239,8892402626147359522989),(242,15436406918),(243,3579028655863706599444),(247,4685981958111478079513),(250,9798992004),(256,208915598368821),(257,1387164214594281522),(258,77077913371533560258298049),(260,38388006967746292936851536),(262,1843324),(263,1860038328989302815),(266,13208332683066888069164),(268,1878069767647412269),(270,16980230348),(274,9408708775685859410080),(277,1148549861341847756),(278,132506252402848),(280,1121518367436030152),(281,9408920468511134507060),(282,9408947495607329104049),(283,7517069384),(284,188022797295635),(286,15101206729),(290,9298280535364602503316),(291,9408911461309530554439),(292,9187586566172522086600),(301,136903627776207),(302,9298280545261885071561),(304,38085258954455229361668140),(309,1855545175393771552),(310,32039854985043498058162180),(311,16710942744),(313,12987016787982039621649),(314,12987016787981033013279),(315,1771058585455820980241),(316,37780887443024900887068680),(317,846774596413063205),(318,1387137825643896837),(320,14631420108),(323,1753174),(324,14056927951404959326309),(326,9408979020254361084097),(327,7637744768020833730696),(328,900803494196871191),(329,140202833682592),(335,136904230830132),(336,12953264180),(338,4685968444013389520921),(340,75263896975367770611646517),(341,16644571189),(342,16644243509),(344,9408960997057878687840),(345,136904567349449),(346,14021137853412247388220),(349,136903559659572),(351,136354542657689),(360,1116962533086461977),(364,103915527053364),(366,9408924972109419585729),(368,139101174472756),(371,9187586557374481858656),(372,3481969),(374,138555177050236),(375,1121522214787137617),(379,1148550411634614491),(383,1117016417075994769),(384,72544035688027798838632521),(385,140200686117036),(386,15033639008),(387,61147043699235356224753855194479411246),(388,1139543212379906263),(393,4612194978516762591264),(394,1860039978256744479),(396,463926290513338390),(398,1540298698364862486),(399,1139548160517480500),(400,12987210473002788118559),(401,68623971425745345577507974570825662468),(402,77077507516134644034158792),(403,77078097834468498770297022),(405,76171182117838041390915780),(408,4612122919274396745760),(410,1459208065542299657),(411,38388006967746292735189021),(412,12987016787980898770969),(413,463918595274326047),(415,15033171992),(416,123709689569425),(423,9150611950002038603829),(430,14462814868921438027822),(431,262474119257666047147497807878),(437,1687709),(438,140204578291884),(446,1148557009375518913),(448,262463237855265752723526688774),(452,1148557008569901247),(453,9408979025202968535231),(454,1121518367435563140),(463,1044949476249747465),(465,15053020595190753755202),(468,125357748543540),(478,114860939934234693262360653),(480,169331569164341),(485,14361501719),(492,1657386792527716400),(494,1657456611449118793),(495,1265573624207843345),(497,4685981958111276752969),(510,12986944728737727979552),(513,1585320400316342304),(515,71335072983965762107768884),(536,9334737104521325355032),(538,594281344819589377503037784199),(542,12618036865012607426579),(559,623994323909329235073845215428),(566,4612172460519565484064),(585,38388006895683748143300637),(600,2576128491667288936085707345477676),(606,17614218290707897049534109230584676396),(614,4685981958111478079561),(615,4612122915423555657753),(638,1134989028707237940),(639,37783101282034713646039072),(646,846789374361613980964590247961),(649,1148557009039663156),(654,8523538463),(673,1261025489796145157),(678,14093884498193834369118),(680,11474446833129337110566),(717,144295842390971137499199812168315419279364),(718,138555176222816),(722,1117002665663586329),(730,123153825923159),(734,623991300413729154540505931863),(735,194072191590460),(739,983009019209995686307134906386),(755,58491711169031809867262145436292685844),(772,609131486839352852615627276313),(779,37783433305411991298613273),(786,3911007009242331013124),(788,1026874047126208537),(801,136902620348488),(806,140203706269886),(809,1751936540138848260),(810,1396185706023608345),(813,3579060207452598558745),(815,1823994134176776196),(816,1842008532686258180),(820,463922444504735766),(822,3547445),(827,9150157074339610173448),(828,3579060207449779937300),(830,767560909431238121950898536470),(831,1769972931565568044),(832,14499618272979467206722),(834,1711437685778686053),(837,1333122119449739289),(839,3514649),(840,3547417),(843,3318043),(845,262470492037476332793191841836),(846,3547421),(847,2287567419519688425480),(850,3514655),(858,3481897),(860,3547433),(862,14942340130748496445506),(863,1783483730447679532),(864,15385147559110341443610),(865,1819512527466643500),(866,1842030525603495980),(872,3579060196456140087321),(883,1585329197751713865),(888,3252549),(893,9076798001593969737874),(894,1333127614524760081),(900,3481929),(901,3514697),(905,16980115552),(914,8486511190180530675737),(916,3514711),(920,463918595274489878),(924,1878069768117198884),(926,3514721),(929,1148541614467727495),(931,3416421),(932,136905372770519),(936,140195182403647),(938,138555176222744),(939,3481959),(945,563012082606710813),(946,4686035998007800332320),(950,99143871148963304418385990),(960,3579091728798947942420),(962,136354073264332),(968,1148555360644874430),(971,563012082606768181),(977,84633071946762460648939545),(980,136905372655817),(988,76171219011325637846204527),(994,4686022496006085001254),(996,1585389670891126816),(997,4686036006804833099807),(1012,1603336998251732997),(1037,1819512526996881452),(1042,14942159953224739758086),(1043,31133566336097861169782806),(1048,1860034479557951510),(1055,1860038328989302806),(1057,1860056472676524126),(1062,1261055729318699028),(1063,436899197473046560),(1064,15975357804924149080093),(1072,12617996332615759814681),(1073,1657393389933035565),(1076,732880452451601299967869861894),(1079,2150190460839210870385627984396327),(1082,16711688244),(1083,16711950460),(1085,1022563257273840241868556894227),(1092,10200973336),(1098,3210012724991264808980),(1108,1878069771338817572),(1114,3579028678406580731912),(1122,9408924972109151125670),(1159,9371981927318366642201),(1161,208915598770227),(1171,3547447),(1173,154487894032416),(1178,463918595274326038),(1179,3579060201952221798408),(1180,12618009843414641926169),(1182,3383639),(1185,3383607),(1187,2287634973514098982932),(1188,1720444885033295903),(1189,3416445),(1190,3121505),(1193,37783433323428041827393568),(1194,864776896871931929),(1197,140203706269907),(1198,3468379716618840866835),(1201,1540282755446104086),(1203,1396163717401845791),(1205,3383679),(1213,34156213174251582665654304),(1215,136345952182359),(1223,140204713017532),(1224,131951932645510),(1227,139104060145843),(1229,3416373),(1231,3383655),(1232,563012082741321781),(1240,169877902245910),(1258,170430141087763),(1260,229256563998780),(1263,4612235510913610252320),(1266,139652338819167),(1269,423328047859794258857536158406868568612886),(1273,140204444524745),(1276,4612172460518827065376),(1278,1585329197751541792),(1282,76171219038349435975893196),(1285,3468379744108309430294),(1286,17114800360),(1291,1787965337157812228),(1295,1711436586065436741),(1298,12101573072442572193817),(1299,1787965337627713540),(1303,4169450602749797728288),(1304,4169401049959085899784),(1309,900773256620154905),(1310,154487893917728),(1311,3579028655863706583048),(1314,1585320401456832537),(1315,3800421130838011592726),(1318,1040455223410835663),(1320,170431214952470),(1323,1261048029985841174),(1333,16711360564),(1336,72544035579977143990100055),(1337,12885614615),(1340,16711360542),(1341,14020088513050473570349),(1343,34155954870293305093668937),(1346,1396172515172589593),(1348,1711436585461194781),(1356,1022615550695204518670360952854),(1357,56630687506439),(1368,16980574414),(1372,594257162724064806676216750104),(1378,9076870067985173766183),(1381,8855401035659521876039),(1386,9408911461310067622054),(1388,1860043277261791263),(1391,1477224663142137873),(1392,1144046256412147761),(1394,1261025489527685125),(1399,2941239),(1400,123314603042287727034376258),(1402,131954281414705),(1409,196819964190821),(1410,1148557009845076156),(1412,314468809833471633322033012780),(1414,123160269340878),(1417,122408425186410819356295234),(1418,1585336894333083680),(1422,119688342092277903713206338),(1423,16644038719),(1426,702614870398566425),(1427,196819494387782),(1430,16980574236),(1435,572017632728621118),(1436,170430141186055),(1439,131957302001805),(1444,208915598368797),(1446,136345951674393),(1454,1603340847884836932),(1458,1148557009912447198),(1459,1860038328989302809),(1461,1771058585455820980232),(1462,13134644785966536564804),(1464,1333121018260299781),(1471,1261055726567235591),(1472,138553499181212),(1474,9298167939327006572692),(1475,631425591254555267487008948396),(1479,7464832944337904382840132078010414),(1480,13577366650332836921392),(1484,11364333897556675043381),(1486,59380540940341),(1500,1711437685778194461),(1503,136905774579814),(1508,37783433354953239218593817),(1513,1540298698834763798),(1521,37782510954693659118010390),(1527,1148557009912316094),(1529,1603340847884836900),(1530,436899197472735254),(1534,10330568523584135995417),(1536,436896998113927197),(1538,1148555360108077278),(1540,1148550411231813822),(1541,262474421489161483201370275844),(1542,911234490275623093608414576718),(1546,72241878047169870420320452),(1547,125908175888532),(1555,140204444623049),(1559,15238406781248626540566),(1570,135254830145734),(1571,1108007568553951367),(1572,136904097587335),(1575,169328817643540),(1583,1860038328989499417),(1585,549493036447744019),(1588,10330415389101976133654),(1591,12027736547755672788998),(1593,3800466176181677580313),(1595,169331569106964),(1600,136904097587398),(1604,119687567288493311217205314),(1611,14020921680630468886550),(1614,1603338098971279396),(1617,13134644792563807584292),(1625,309519165997544756919495245870),(1630,1400676115739484189),(1632,139654687866904),(1642,10367565622014466637846),(1645,702609372504858647),(1651,34155954870289456265691158),(1653,1612350795918622767),(1656,1148554259522642124),(1664,16643710999),(1665,1148557008704356559),(1667,1148557009710866622),(1669,136905708314825),(1670,10201260055),(1671,314468810091766581100472901652),(1674,1139547611097202740),(1675,12886466733),(1677,132506789404744),(1682,279805582297442755326731616278),(1683,4685981958111276548149),(1684,1148557009375502524),(1685,1261061227816362001),(1687,1265563178176593945),(1690,1724926490199891999),(1692,140204444623077),(1695,103366958029716177836752903),(1699,1585329197751574560),(1703,83569393541149),(1706,14905446626656480772125),(1711,1148557009845403838),(1716,77078356174452266839613462),(1722,56630687875097),(1723,56630687899673),(1727,8486204919017993150497),(1729,1008876141962584151),(1731,105563586043937),(1733,1333091880531075077),(1734,9371927889075674161278),(1736,900773258164101192),(1738,15089733919008555704326),(1741,1035875747950215193),(1742,67704531880377345194516553),(1743,1044949476249731207),(1744,3468379728164182761491),(1748,10330568511489306730504),(1750,136902620684360),(1751,13423026248),(1753,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x341c101838911ed 0x19b449e8ab112c6 0x240c3a087350c06 0x1c401b8d2509ba) (w 0xc46d891f111a 0x1c648c88c90812 0x1c440f817d1659 0x180c6af4071923e)) (q (w 0x240c1788b1f1242 0x1b3c4a18a510532 0x6447b82690782 0x291a038c91f00e2) (w 0x54203ec26903ae 0x1ca447b802f006e 0x240c52886e3197a 0x248424c837d1002))) (q (q (w 0xc48f8071001a 0x25343734071911a 0x2f4c31740879772 0x1cdc39a894b127a) (w 0x236c40f84a90dce 0x1c448c88c90006 0x22c00c834e8117 0x91a038c0711232)) (q (w 0x259c23081cf05e2 0x1b3c4a1893d107e 0x8142cb88f70406 0x236c13489351206) (w 0x12a403688c90006 0x1b600188db103e 0x236c464835100f9 0xf04039407d8006)))) (q (q (q (w 0x1b452886dd1336 0x2c3460240739206 0xb740c887850c42 0x346c28e8921016a) (w 0x134400188db00e6 0x1c440f806d06fe 0x16fc53f406d911a 0x1b2038c40909aa)) (q (w 0x1b600188db1a02 0x1db40db87390e09 0x116464486f10226 0x25ec129826080e7) (w 0x4640be8669145e 0x263c2aa881f0952 0xb2416183d311b6 0x18e458284991002))) (q (q (w 0x247c001806d0582 0x232448c8409000a 0x240c08c807c8117 0x247c045837d103e) (w 0x14446800311b6 0xd2c65983068117 0xba40b8846103a2 0x1cd439d893d041e)) (q (w 0x12a408c86690dce 0x1431c88af103e 0x236c036808b058a 0x246446484090006) (w 0x11743f480e2811f 0x1ca463b82390236 0x1b74371899b0e8e 0xc6c47b82f10532))))) (q (q (q (q (w 0x1f448180b5040a 0x9a44bf881f0232 0xb34400818f011e 0x236c46480050116) (w 0x223415681270006 0x16203ec06d0582 0x6e4134811905fa 0x236c48c88af1242)) (q (w 0x6447b881f006e 0x1eda02cc07d0006 0x9cc1f383f502f2 0x214448187411a06) (w 0x6242aa8221173a 0x186c4c788011562 0x6447b80590932 0x2234156890d123e))) (q (q (w 0x246403e806d0582 0x22e01b800311b6 0x18e460683d306d5 0x31bc21c8462811f) (w 0x1c043b3808f15e2 0x1dac02281150d8a 0x268406786dd0e46 0x22bc00c88f70aae)) (q (w 0x246403e837f121a 0x200416582c5006e 0x164036808b059a 0x236c40f811904d2) (w 0x27ac14c40378006 0x207c08c82fd02fa 0x1f448f801d11ee 0xdc446806d0582)))) (q (q (q (w 0xc46d8921094e 0x247c24c880104d2 0x15545ce8902808b 0x23dc022898f06fa) (w 0xb04446891f003a 0x7601b807d00da 0x11610a8aef14a1 0x207c17e8d351291)) (q (w 0x248400e800311b6 0x2d40c8836a80b3 0x46402289031a36 0x236c00c88f7103e) (w 0x200402c800306fe 0x7416682c50596 0x2234036807d006e 0x12cc0a286c08033))) (q (q (w 0x19341f481ae803b 0x200201bc19909ca 0x123467840458922 0x236c44a82f1006e) (w 0x247c16682ad0006 0x16600c88e9091e 0xcbc370870915bd 0x256c178845112ce)) (q (w 0x33c421983e9006e 0x1edc206848d0182 0x34c0cc800311b6 0x23a4156881f00b2) (w 0xde46489190032 0x123406084850681 0xdc02240598332 0x6447482ad00b2)))))) (q (q (q (q (q (w 0x36155800d1242 0x10bc0ef805b0055 0x23dc3db858104ca 0xf0408080a50c8a) (w 0x3844cd86a50f3e 0x225436e86e3124e 0x207c08c82fd12ce 0x5bc30782cd093a)) (q (w 0x664247848d123e 0xc46d890d115e 0x2004156801911d2 0x6447484910556) (w 0x33c40b7402b801a 0x64474888d091a 0x340158921055a 0x23a415f82ac801b))) (q (q (w 0x3400282930032 0x277a002c01911d2 0xe04141400d859a 0x43c137401984fe) (w 0xde5fe826e8057 0x1fe440284cd0fe1 0xa4403d40458ffe 0x21c45d4059899a)) (q (w 0x16e46c88df0fe6 0x240440c84090cf1 0x2072036c0dd0016 0x1b426683510166) (w 0x424692407b81ba 0x3674471407d9046 0x239c45e88ed010f 0x247403888cc8117)))) (q (q (q (w 0x1141668493120e 0x14005800300b6 0x22ec204800c811f 0x129c30788d90fe6) (w 0x16e46f88dd00b6 0x129c04785bd1235 0xc02d80050016 0x1f842678922811f)) (q (w 0xc02d8045011e 0x10c2047c0050016 0xc02184cd00da 0x1ec3ed406d800a) (w 0xc02184a700da 0x2ae46bf406d800a 0x10c022806d030e 0x1b6002800b0006))) (q (q (w 0x61c02c868717f9 0x1b446088c70f9a 0x2c0018043008a 0x279403e4059800a) (w 0x241c48e88cd030e 0x2c02280590fc2 0x16600280030086 0x1b65fe810f19a9)) (q (w 0xc02180590115 0x16a02cc0050016 0x16e3f987cf030e 0x1f8203dc059011d) (w 0x35fc3ed87cd099a 0x16c022807b030e 0x164002800b0006 0x233c0058086808b))))) (q (q (q (q (w 0x11447388bd11da 0x2242022c0050006 0xc14382a714e2 0x11418280050016) (w 0x1d043e48790808b 0x3744a3869105e2 0x186c218802b006e 0x160403687be806f)) (q (w 0x16624e84a916ca 0xd4402c8d0d1a49 0x19a01bc409006e 0x43c4a3816b05e2) (w 0x24043ed8acb01ba 0x14021800b006e 0x353c02280030c36 0x17f454c826a806f))) (q (q (w 0x1ffc66d83510c36 0x10c00587f90f7a 0x1ef459280050006 0x1b4201bc045006e) (w 0x351c0ed86bd1aaa 0x339c4a187410536 0x43c343869117ea 0x1fc40c3826917fa)) (q (w 0x230c46088c70f9a 0x10c00580371126 0x9ba01bc0050006 0x24d202cc005024e) (w 0xc02182a714e6 0x16401b8269000a 0xdc153887d006e 0x31a440a4037800a)))) (q (q (q (w 0x17f40878a990d0e 0x2c47183510c36 0xdc19f88bd0fea 0x11400280030086) (w 0x1660018286806f 0x16e3ea84cf1209 0x1b40b58751128d 0x1ca033c0dd021e)) (q (w 0x24d44fc80710aba 0x1f5c3ef82cd09fe 0xd44204826900ce 0x33aa02dc00b00b6) (w 0x129439a8cb3133e 0x1c426f85d90c26 0xb3400689f9109e 0xd4420482a7111e))) (q (q (w 0x1402d812704de 0x1efc1538d86801b 0x114006818702fa 0x1401b8059024a) (w 0x11603b87da801b 0x164006891b099e 0x1fe2006c005006e 0xc3f9800b1aee)) (q (w 0xa9c3f5405b800a 0x3402d80678f7a 0x8c000400d800a 0x1a7434a828502c2) (w 0x434084814f0cda 0x1d042ee86130206 0xcc430b8be3019a 0x3740c38d91148a))))))) (q (q (q (q (q (q (w 0xc45d88930f9a 0x36b40024001859a 0x3446587f10002 0x35dc4714001806e) (w 0xcfc45e88cf0016 0x600080050006 0x36343894314a1 0x2c483810f17fa)) (q (w 0x2ff2011c4a71982 0x6dc03440379256 0x1a6137800480b7 0x1b63eb82a7110d) (w 0x3304421873509b1 0x14011800500d2 0x1640028023006e 0x8e000837f02e6))) (q (q (w 0x2ce44ea819f0031 0x154436782fb05ea 0x9a40eb88431a4e 0x5cc0368cc1094e) (w 0xdfc011818704de 0x1402c81250002 0xa6c0eb89048033 0x1a1c178894317de)) (q (w 0x9a40878bfd128e 0x127406e80050016 0xa9c4414023806e 0x7c0f840378fa6) (w 0x275459c874f0d6a 0x6e465e88510daa 0x75c01b84e91732 0x1b43aa8d0b0c36)))) (q (q (q (w 0x17f41bf826f02e6 0x8c002801f84d2 0x61c00f4023824a 0x1409280190046) (w 0xcda00cc0590002 0x133c1378cc1094e 0x27cc3cb8036803f 0x140b9801f099e)) (q (w 0x6400082cd06fe 0x27cc3fb401980b2 0x1fe40f78319100a 0xea00fc10f0016) (w 0x7c3ff40238e7a 0x7c0338004803f 0xc3f98001000a 0x3447140018032))) (q (q (w 0x1fd43d1810f0016 0xc000833f119e 0x1443b8001800a 0x294442688c0801b) (w 0x1b3c36b89430d1e 0x16406e810f189e 0x3416680050016 0x7e43b80048033)) (q (w 0x252c033c7570569 0x343452886dd0dc2 0xa9c3e68351059a 0x141378003050e) (w 0x1a60008019003e 0x1b64a18a7314a1 0x46452880670dc1 0xb3403687871016))))) (q (q (q (q (w 0xc143887d06a2 0x1a4002801904de 0x342a00cc001003e 0x1d8c477401f84ba) (w 0x19e313800b003e 0x75c627810f1361 0xb3406e806704d2 0x268400f803680cf)) (q (w 0x164033826f0c4e 0x641bf8173000a 0x1fda006c00d0002 0x35dc4d087f1003e) (w 0xa9c3de800b0ff2 0xc3f9848f1006 0x43ff87eb000a 0x12644824001801a))) (q (q (w 0x196c40c400d8016 0x230413780198812 0xc021800b11c6 0x31cc410401f800a) (w 0x12642ce88cb00cf 0x1400180430002 0x12643aa401f803e 0x14000801f00d3)) (q (w 0x140068000803f 0x1b624c8000801b 0x1c62ce81ef1245 0x75c087882711f1) (w 0x1c42fe8d0b04d2 0x10c00f800d00da 0x40348003000a 0x35dc022400d800a)))) (q (q (q (w 0x2c006890102e6 0x3600180050086 0x367a00fc4170501 0x34c4c881e707f6) (w 0x32034c33d048a 0x2302006c00510ee 0x1b6002800b0032 0xc7413e810d142d)) (q (w 0x1afc659862b1226 0x1b9c406849f0402 0x1cec21e83dd10c6 0x252c49e80910ee6) (w 0x1c0c38587090cda 0x2894004870d0e0a 0xd4420480750cb6 0x302a038cd910013))) (q (q (w 0x16c18983311b42 0x246ba88c31476 0x362c605405b80e2 0x94c346895d0d6a) (w 0x1a6c43780571b2a 0x15e1ab835b0746 0x2fd2039c0b91021 0x49c03980570522)) (q (w 0xb2c16288931186 0x16c03880091476 0x164006806d1aea 0x1a2439b803a8013) (w 0x125c08780688077 0x33c47786270a6e 0x2c47e88a30076 0x15e0c088188077)))))) (q (q (q (q (q (w 0x8a01dc00b0076 0x1b8c54240238d1e 0x8e092803b0046 0x1a5c32f814b0189) (w 0x9f410081c50d86 0x266c4a5821905d2 0x115436e86e10dc6 0x43c6ba8a9b150a)) (q (w 0x55424f84d304d2 0x16401181810076 0x8e0028001001a 0x144453d83bd0081) (w 0x1e1c39a875713b2 0x1b842ed85df0872 0x2a145058b670dba 0x8c134810f03ae))) (q (q (w 0x3402c80090076 0x23c2011c0050002 0x10650685371342 0x8c02081ef1229) (w 0x164004803b024a 0x260028001001a 0xb9a011c00b0e49 0xee47685fd0552)) (q (w 0x2a12020c0231b06 0x238c2a6879f124e 0x8c01d80410016 0x340018009119e) (w 0x31cc40e4009800a 0xee00589010047 0x2c4808023118d 0x15400188d9000a)))) (q (q (q (w 0x1efa004c00911ce 0x36b43e6404194f2 0x16e134833a80ab 0x1f343df800b0faa) (w 0x140018009050e 0x21f402d8a7880d3 0xa1c1378069054e 0x1a600280030012)) (q (w 0x33044f989a1006d 0xbba036c26f094e 0x33040e182090692 0x9bc4d0803713e6) (w 0xcfc143806900da 0x1400680090006 0x260048005008a 0x600484910001))) (q (q (w 0x24f4019850d107d 0x14440c4009894e 0x37c1918686801b 0x23f40158d0f14ae) (w 0x42d880050016 0x35dc02c84a7024a 0x6046cd403380b2 0x1400580590066)) (q (w 0xc6401788828067 0x11c43e8885021e 0x16c4002800b0066 0x238a019c0590002) (w 0x35dc002800b091e 0x16c4006405180b2 0xcc02881b10002 0x35dc002800b00b2))))) (q (q (q (q (w 0x16c4002803f00b2 0x192006c1270002 0x3c40c40338716 0x23f434486871336) (w 0x3e002800b00b2 0x6c4007805714ad 0x241c5df802b0066 0x140058003110a)) (q (w 0x134402c800d0002 0x1fe2006c0591aee 0x238c13482790922 0x1440d880750056) (w 0x140058059001a 0x16c401f80591aee 0x3609380050002 0xa1c002805b04dd))) (q (q (w 0x140208003001a 0x309c43e400f801a 0x330428e80408057 0xc0068005050e) (w 0x16c400780470056 0x4a000c0050002 0xff435e40038846 0x162018b151626)) (q (w 0x7a006c4950439 0xa3c1b5400f8842 0x29aa009c09704c6 0x401a801f8002) (w 0x443a891e8057 0x3e40cb4033911e 0xfe01587c6806b 0x21f2028c02b055d)))) (q (q (q (w 0x182444540578566 0x1264300895500ae 0x14438987490882 0x19da01fc033007e) (w 0x12644818801030e 0x1d400383091242 0x13c24788e91192 0x102416840078002)) (q (w 0x23a402788c91232 0xac3ee8007091e 0x2482028c0010066 0x1f740038051051a) (w 0x21d401f80330056 0x2462003c001007e 0x34c01c4033805a 0x129c0c384070f02))) (q (q (w 0x248440085ef0be2 0x126418f899700d6 0x23242b380631a52 0x123c47482e1009e) (w 0x123c47480330002 0x13c46488db111a 0x1c01587dd123e 0xbc07640398002)) (q (w 0x1c01c80430016 0x10d201fc02b0fbe 0xd2407b84fd1702 0xcac2fa8d7508a2) (w 0x232c19e853700a6 0x10c01587df05da 0xe40058905000e 0x10c01f80670002)))))))) (q (q (q (q (q (q (q (w 0x167401587df000e 0xfe01c800b120a 0x2222028c8750f8d 0x345202bc0010056) (w 0x5ca02cc00110ea 0x62c3d9405b83de 0x14c244800f021e 0x2304480833d0a6e)) (q (w 0x400584a700b6 0x61412b827680b7 0x3c08781d70f5e 0x14c24c84890fea) (w 0x22f4471833d0a6e 0x123c005805b11ce 0xf8c011405b8002 0x644804023894e))) (q (q (w 0xc0400580230033 0x15c005805900b6 0xe424780070086 0x34e44874023807e) (w 0x1eea02cc00b005e 0x36340c38ae104ee 0x12642448a0d100a 0x419e853700a6)) (q (w 0xe24683800c80b7 0x16c46685fd10fa 0x3602c810f03ae 0x123c47689f31179) (w 0x23045df8d0a80b7 0x36005805b001a 0xfc02b80231aee 0x16e01c80070086)))) (q (q (q (w 0x3402d801911c5 0x123c02b802300b2 0xe40058043007e 0x99c13d4007800e) (w 0x223415087dc801b 0x94c18340198002 0x2b1414e40238b8a 0x12cc25e40399062)) (q (w 0x118417c8a1f0972 0x4944188383063a 0x8a01fc119127a 0x206a011c55d1692) (w 0x10e14e829903a2 0x10c17982f90d89 0x10e09283a30d7a 0x10a00ec4390039))) (q (q (w 0x218c01f834b0046 0x157c5c740238232 0x10c3af81f704aa 0x8c20283ff0d02) (w 0x252c0928119003a 0x8e0008034803b 0x21a201ac0c906d5 0x34345403f8002)) (q (w 0x1a344a186b50536 0x4d400081d70d0e 0x207c006c1070302 0x124447480f700ea) (w 0x10e0008801031a 0x223402180351205 0x13c00c88011192 0x1d400640358002))))) (q (q (q (q (w 0x60451e8134801b 0x2464204881f020e 0x200424888e9006a 0x6402788c900ea) (w 0x2c7452240358002 0x289c35b873d0806 0x49409b8543004a 0x40eb818700ea)) (q (w 0x102c3658258804b 0x7cc26f80050426 0x1ad43a080310d16 0x1a34348899f12d6) (w 0x61c03a81250d0e 0x9409a400583ae 0x160c38075000a 0x144433f834d06b9))) (q (q (w 0x1a2c2f08213164e 0x250c4cf86b50536 0x1a1c34682f905e6 0x41c008869f16d6) (w 0x24342788005103e 0x6401a818700ea 0x402788c903ae 0x1ae435681be800b)) (q (w 0x1d041aa8027104a 0x27f45188a3f116a 0x13c40eb80050812 0x13c4648075024a) (w 0x401a8019030e 0x18842648650800b 0x181c0ba859700ba 0x1c0aa8082804b)))) (q (q (q (w 0x207a013c8db006a 0x27f43a086910022 0x9c49080251232 0x1d40c380051206) (w 0xd400c804f1192 0x132002c00111b6 0x1aac32980a306aa 0x4b406a80db037e)) (q (w 0x1b8437186b50d1e 0x1edc0bb81070caa 0x49417f822d103e 0x9600081d700ea) (w 0x2c7c01287c51231 0x23240eb860f111a 0x22340af80c0804b 0x31146d983a507de))) (q (q (w 0x18142628743064a 0x13c428580251242 0x11040278019000e 0x236c00288e9006a) (w 0x29340d740258002 0x23a40128903004f 0x1646d8441000a 0x2044908205055d)) (q (w 0x114c4648d771206 0x13c00c8127000a 0x1401980258002 0x402788c90032) (w 0xce04080048063 0x42018c0310109 0x4617e84bb1a5e 0x250c486801d103d)))))) (q (q (q (q (q (w 0x1c24174874113fa 0x1a24343868d0d22 0x24646bb8075026a 0xc44008007004a) (w 0x13c00288c9021e 0x27c00080330032 0x1600c80311002 0x150c5bf859b0bcd)) (q (w 0x960c38a450672 0x3cc0fa822b1891 0x102018c001015e 0x183c2c1808905fa) (w 0x1f1a019c26f03ae 0xc600088750062 0x11401880331981 0xacc01180070e92))) (q (q (w 0xdb2018c287000a 0x8468b802902b2 0x1804193860b034e 0xfbc005809d0922) (w 0x8600082311902 0x1415d87490009 0x21d443e40298002 0x21d440540338002)) (q (w 0x222021c001006b 0x75c2c1880b05fa 0x183c43a81211116 0x1360008005000e) (w 0x59412880ad15e9 0x2dac16c818d02d2 0x41c0c0800d04b6 0x1d407b804306d6)))) (q (q (q (w 0x1e02006c00103ae 0x34c01a849d0302 0x2e04118847b170a 0x110431384d1001a) (w 0x1c00282b30066 0x414f400d8002 0xe340f280208067 0x48c00a88911892)) (q (w 0x2c003862710ea 0x400280230566 0x8643a8884802b 0x13400a8033001a) (w 0x1401480310016 0x21d4002400d8002 0x3443f80158002 0x14dc11e8052801b))) (q (q (w 0x8e0008005067a 0x79a014c3510e61 0xcac2fa8c1701a6 0xcf429b805307f6) (w 0x400280070c4e 0xd64a18c2e8063 0x142021c0f7182d 0x40028055002e)) (q (w 0xa408c8040802f 0x14006826f002e 0x190c6bb8020802f 0x1400585b1005e) (w 0x40068029802e 0x17d40218954805f 0x14dc018845f10ea 0x140038627067a))))) (q (q (q (q (w 0xc5439a40078002 0x5443e40318642 0x35dc6ba8349000e 0xbc0068017021e) (w 0x4002800b0042 0x560008028800f 0x21d443e80231101 0x5c00a80051aee)) (q (w 0x840008007001a 0x1600080050016 0x7d2003c3df1a55 0x82006c07900fe) (w 0x21d200ac0010016 0x407540178002 0x8e00080f88043 0xea2014c00105c1))) (q (q (w 0x4072402f8002 0x13600086288087 0x412027c0011a29 0x428940518002) (w 0x166000818c80a7 0x8ca02dc0010541 0x169446d40018002 0x18e6d787cc80bb)) (q (w 0x19644280171205 0x86010802303e9 0x1f74011c04d11d1 0x16e002888d00b6) (w 0x1400f804d0f8d 0x220402d801700b6 0x2c2202dc05b002e 0xa9405482cf0b1a)))) (q (q (q (w 0x1fac5fa89530eca 0x49430784a712aa 0x144418887021e 0x1a6040805a80cf) (w 0x1a4445804f111d 0x4cc20a839e80d7 0x1a1c357803f0502 0xd240aa84970916)) (q (w 0x19c0048a9b18c6 0x14e40878d7503ae 0x221427488790c1e 0x7c3e388830016) (w 0x35dc43e4009800a 0x221400f87c70012 0x2c02d806b1116 0x1cd4522400980d2))) (q (q (w 0x19e00b8068807f 0x1401b40098012 0x75c0d58040806f 0x2c0048037110a) (w 0x7bc442403780d2 0x2c004805b006e 0x16a004c06700d2 0x220a004c0090b6a)) (q (w 0xde00288f7002e 0x246202dc04b0011 0xbc37d4067803e 0x2232034c0050882) (w 0x834004404f809e 0x14fc3dc8b3680d7 0x6bc2718a4d1206 0x110417e8627091a))))))) (q (q (q (q (q (q (w 0xdc0028009045a 0x16e035805b103e 0x49c11684e100d1 0x243d4860100ae) (w 0x222a02dc28700b6 0x16e02d8919002e 0xcd464e406d8102 0x1be432f81bb03e2)) (q (w 0x16a038c6c50d86 0x7c00d40738a3a 0x72c020401b86fe 0x16c01b801b00c6) (w 0x6e036826f03ae 0x178c2588d3f00e1 0x6d42b082fb05ea 0x32745ae829d0536))) (q (q (w 0x1abc3a289270e52 0xd4197875b0eb2 0x318c2c08c151606 0x75c0878a050c1e) (w 0x221424682ed09d2 0x14e40238237009e 0x114c01b837f0852 0x6c092800b00b6)) (q (w 0xd6002800900da 0x12443fc80111031 0x1d400580091aee 0x1b402d80350c86) (w 0x1cc40e40118036 0x110401340118022 0x1a12004c0650012 0x19400dc5830512)))) (q (q (q (w 0xdc2ab888d0016 0x155c00d40278022 0x5c004801b8022 0xa1c0358037004e) (w 0x9e40f851d0013 0xd600487cb0021 0x2400881c111dd 0x6c40c4009800a)) (q (w 0x2c0358009006a 0xd244624009804e 0x18cc489867c8023 0x1814034401b9512) (w 0x10ec43d4027898a 0x1f8400f8920806b 0x309c02240378012 0x10601b801900aa))) (q (q (w 0x2449080471121 0x11e002804c808b 0x64c13280130449 0x34ac09a87b700c2) (w 0x4e02c8b4d021e 0x460e780111205 0x24f45b38ad910c2 0x25fc40f80130d0e)) (q (w 0x75c0184013984e 0x247c1be8903103e 0x14bc5c34031911a 0x2b643a2404f800a) (w 0x6d4027890317e6 0x23dc31382110ac6 0x2db4208404f800a 0x135c2ef804907aa))))) (q (q (q (q (w 0x1ca439e886108ba 0x34436e86e30e8e 0x43c48684a9009e 0x1c743db82650082) (w 0xc440f800511ee 0x3542e386610df2 0x34ac5bf8ae50262 0x20040c3810f024e)) (q (w 0x114613888d0026 0x4449c40138082 0x24f4254831515b2 0x4940098687103e) (w 0x1146138041008e 0xac4474401182e6 0x2322008c0450022 0x4600880138c86))) (q (q (w 0x3022018c06f018d 0xa4c61381af061e 0x1140b98c27111a 0x2482008c0130022) (w 0xdc026890f0016 0x1400488ed06fe 0xbc456a40138022 0x1a1c18a8c5f039e)) (q (w 0x24dc2cb81350692 0x207c48181810952 0xde22983cb00ba 0x1d401b8d770029) (w 0x35dc442401586fe 0x5600a8046806f 0x15c00a803311d1 0x1f6a009c0130022)))) (q (q (q (w 0xec48c401580ce 0x4c4738015009a 0xe2009c0050022 0x301432685ef05e2) (w 0x564a185970c06 0x2444880171241 0x5c02e89028067 0x1a1a01cc37f006e)) (q (w 0x15c46d48cf1002a 0x207c2e988010606 0xc0878491028e 0x165c17b888d046a) (w 0xa1c01c800b0c06 0x1d4093837f004e 0x15c00980110066 0x2c2fe82488007))) (q (q (w 0x247448c8013800a 0x24008837f0006 0x4600280228007 0x2f41fa83f702bd) (w 0x1edc007800d016e 0x89c1108051000e 0x186c5828189167e 0x247c244802900a6)) (q (w 0x223449088e91192 0x6400185b10022 0x328a003c009000a 0x1d1c17483d904da) (w 0x1c8c39381eb03d2 0x9c421d82391416 0x2dfc57281310086 0x43c0018557026a)))))) (q (q (q (q (q (w 0x75413a835e801b 0xc5456c87411272 0x343438691127a 0x60425480b908da) (w 0x207c006c0030aae 0x6447b890d024a 0x176c5e4400f800a 0x2e4200ac4a91802)) (q (w 0x22a41748af103da 0x35439b873b0cc2 0x2dfc5728131004a 0x155c0c3846d026a) (w 0x252c4a1801a8047 0x5401186890d0e 0x23dc2ab810f001e 0x49400888e9121a))) (q (q (w 0x2400380190006 0xb44744007800a 0xc00380190022 0xbc623817a800f) (w 0x131430284410002 0x285a000c0050096 0x6d431280d1006a 0x1ad437e809316e2)) (q (w 0x4ac343868d1286 0x1edc084803d04ae 0x66c40f80d30042 0x23dc486829300be) (w 0x236c2488801115e 0x1c44689210002 0xc2d88019024e 0x72007c0050012)))) (q (q (q (w 0x1a344a1870905d2 0x1d46d486890d0e 0x134440f80091aee 0x124440081dd121a) (w 0x446d800f1192 0x16c409380071242 0x600480190006 0x21fc023808d0025)) (q (w 0x400185b11122 0x400b800900ae 0x223c006880a800f 0x221c43c87eb0932) (w 0x3600280071106 0x3e0eb8b67007d 0x1a1c4a58943192d 0x223c2ab80230d12))) (q (q (w 0x34007849d1ad2 0xac3e38037021e 0x220c43c889103ae 0x22040058885110e) (w 0x1400380010006 0xc43d340058012 0x1c00185b115ea 0x1e000800b110a)) (q (w 0x1c01080e90185 0x1f1c149817701a6 0x400f801300be 0xc2d880051122) (w 0x4c02f844f0012 0x16c44488005003e 0x5c00480010006 0x2))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h20 h27 h28 h32 h44 h52 h58 h59 h64 h79 h92 h106 h108 h110 h122 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3958 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),Z2019,(R u121 Z3028 121)⟩,⟨⟨Z182,(R Z4070 u32 32),Z182,Z182⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),Z3408⟩,⟨⟨(R u27 Z515 27),Z4150,(R u27 Z515 27),(R u27 Z515 27)⟩,(R Z1577 u32 32),(R Z2588 u122 122),Z3651⟩,⟨Z784,Z1822,Z2806,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3979 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1106 85),Z2050,(R u121 Z3143 121)⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,(R u92 Z1432 92),Z2385,Z3462⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z4166 u60 60),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2644,Z3716⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1870 u108 108),Z2849,Z3895⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u121 (R u106 Z2093 106) 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4107,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1500,Z2411,Z3522⟩,⟨Z619,Z1754,(R Z2699 u84 84),Z3764⟩,⟨Z927,(R Z1931 u46 46),(R Z2883 u64 64),Z3920⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,Z1223,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨Z476,Z4133,Z476,Z476⟩,Z1539,(R u110 Z2465 110),Z3577⟩,⟨(R Z697 u46 46),Z1791,Z2770,Z3821⟩,⟨(R (R Z983 u84 84) u91 91),(R u37 Z1974 37),(R u57 Z2927 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3964 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),Z2028,(R u92 Z3087 92)⟩,⟨⟨Z247,(R Z4074 u32 32),Z247,Z247⟩,(R u92 Z1315 92),(R u110 (R u106 Z2361 106) 110),Z3433⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,(R (R Z1605 u79 79) u91 91),(R Z2593 u122 122),Z3656⟩,⟨Z792,(R (R Z1843 u44 44) u52 52),Z2814,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3987 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),Z2054,Z3167⟩,⟨⟨(R Z323 u5 5),Z4093,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 (R (R Z1441 u84 84) u91 91) 92),Z2389,Z3470⟩,⟨Z566,(R u101 (R u65 Z1698 65) 101),Z2675,Z3722⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z2853,Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R Z3259 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4111 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1517,Z2420,Z3546⟩,⟨Z634,Z1765,(R u37 (R u21 Z2719 21) 37),Z3778⟩,⟨(R Z931 u84 84),(R u110 (R u101 Z1936 101) 110),Z2888,Z3926⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4042,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2218 u108 108),Z3335⟩,⟨⟨(R u106 Z492 106),(R Z4138 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1543,(R u57 Z2490 57),Z3608⟩,⟨(R u110 Z717 110),Z1799,Z2791,Z3826⟩,⟨(R u20 Z992 20),(R u101 Z1987 101),(R u121 Z2936 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3969 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2034,(R u57 Z3111 57)⟩,⟨⟨(R Z270 u5 5),(R Z4078 u32 32),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1328 92),(R u110 (R u106 Z2368 106) 110),Z3439⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,Z1640,(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨Z816,Z1854,Z2829,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),Z2058,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z379,(R Z4098 u60 60),Z379,Z379⟩,(R u21 Z1449 21),Z2394,Z3509⟩,⟨(R (R Z588 u28 28) u44 44),Z1724,Z2681,Z3752⟩,⟨Z883,(R u101 Z1896 101),Z2859,Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4011 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3263⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R Z1521 u32 32),Z2435,Z3564⟩,⟨(R (R Z668 u69 69) u79 79),Z1773,(R u101 (R u85 Z2745 85) 101),Z3784⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1941 101),Z2908,Z3931⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,(R u57 (R u27 Z1251 27) 57),Z2222,Z3347⟩,⟨⟨(R u106 Z500 106),Z4142,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1553,Z2541,Z3620⟩,⟨Z747,Z1809,Z2795,Z3830⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1997 101),(R u121 Z2940 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3974 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1083 21),Z2045,(R u57 Z3124 57)⟩,⟨⟨Z290,Z4084,Z290,Z290⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u110 (R u106 Z2374 106) 110),Z3452⟩,⟨⟨(R u27 Z531 27),(R Z4162 u60 60),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u92 Z1649 92),Z2630,Z3672⟩,⟨Z822,(R Z1866 u108 108),Z2838,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u57 Z2076 57),Z3211⟩,⟨⟨Z403,Z4102,Z403,Z403⟩,(R u21 Z1467 21),Z2400,Z3515⟩,⟨(R u92 Z597 92),(R u106 Z1749 106),Z2690,Z3760⟩,⟨(R u20 Z898 20),Z1905,Z2875,Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4015,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u32 32),Z2188,Z3321⟩,⟨⟨Z465,Z4129,Z465,Z465⟩,Z1532,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3570⟩,⟨Z676,Z1784,Z2765,Z3791⟩,⟨(R u20 Z946 20),(R u37 Z1961 37),(R u57 Z2923 57),Z3935⟩⟩,⟨⟨⟨Z174,(R Z4065 u32 32),Z174,Z174⟩,(R Z1282 u91 91),(R Z2299 u46 46),Z3388⟩,⟨⟨(R u106 Z505 106),Z4146,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u27 Z1570 27),(R (R Z2565 u52 52) u58 58),Z3641⟩,⟨Z778,Z1814,Z2800,Z3835⟩,⟨(R u21 Z1050 21),Z2009,(R u121 Z2944 121),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3959,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),Z2022,(R u121 Z3036 121)⟩,⟨⟨Z185,(R Z4071 u32 32),Z185,Z185⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2316 101),Z3412⟩,⟨⟨Z516,(R Z4151 u60 60),Z516,Z516⟩,Z1583,(R Z2589 u122 122),Z3652⟩,⟨Z786,(R (R Z1839 u44 44) u52 52),Z2811,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3980 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1107 85),Z2051,(R u121 Z3144 121)⟩,⟨⟨Z305,Z4089,Z305,Z305⟩,(R u92 Z1433 92),Z2386,Z3463⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4167,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R u37 (R u1 Z1677 1) 37),Z2645,Z3718⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z2850,Z3899⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1157 85),(R u121 (R u106 Z2096 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4108,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1506,Z2413,Z3524⟩,⟨Z621,(R u106 Z1755 106),Z2700,Z3773⟩,⟨Z928,(R u101 Z1932 101),(R (R Z2884 u52 52) u64 64),Z3921⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4038,(R u20 Z149 20),(R u20 Z149 20)⟩,Z1224,(R Z2196 u59 59),Z3328⟩,⟨⟨(R Z481 u42 42),Z4134,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1540,(R u110 Z2476 110),Z3578⟩,⟨(R u110 Z712 110),Z1796,Z2771,Z3823⟩,⟨(R (R Z984 u84 84) u91 91),Z1983,(R u57 Z2928 57),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3966 u32 32) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),Z2029,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z258,(R Z4075 u32 32),Z258,Z258⟩,(R u92 Z1316 92),(R u110 (R u106 Z2362 106) 110),Z3434⟩,⟨⟨(R u27 Z520 27),Z4155,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u92 Z1633 92),Z2594,Z3658⟩,⟨Z795,(R (R Z1844 u44 44) u52 52),Z2815,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3988 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),Z2055,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z333,Z4095,Z333,Z333⟩,(R u92 (R (R Z1442 u84 84) u91 91) 92),Z2390,Z3488⟩,⟨Z567,(R u101 (R u65 Z1703 65) 101),Z2676,Z3724⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),Z2855,Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u110 (R u106 Z2148 106) 110),(R Z3260 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1518,Z2425,Z3550⟩,⟨(R Z642 u5 5),Z1770,(R u37 (R u21 Z2720 21) 37),Z3780⟩,⟨(R Z932 u84 84),(R u101 Z1937 101),Z2889,Z3927⟩⟩,⟨⟨⟨Z156,Z4043,Z156,Z156⟩,(R u57 Z1242 57),(R Z2219 u108 108),Z3337⟩,⟨⟨(R u106 Z495 106),Z4139,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1544,Z2511,Z3610⟩,⟨Z718,Z1800,Z2792,Z3827⟩,⟨(R u20 Z995 20),(R u101 Z1988 101),(R u121 Z2937 121),(R Z3946 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3971 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),Z2042,(R u57 Z3112 57)⟩,⟨⟨Z284,Z4079,Z284,Z284⟩,(R Z1339 u122 122),(R u110 Z2370 110),Z3445⟩,⟨⟨(R u27 Z528 27),Z4159,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u92 Z1643 92),(R (R Z2618 u52 52) u59 59),Z3666⟩,⟨Z817,Z1856,Z2830,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3993,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),Z2060,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,(R u21 Z1452 21),Z2395,Z3510⟩,⟨(R (R Z589 u28 28) u44 44),Z1728,Z2684,Z3756⟩,⟨(R u20 Z894 20),(R u101 Z1898 101),Z2862,Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u20 Z1189 20),Z2170,Z3317⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,Z1527,Z2444,Z3566⟩,⟨(R (R Z670 u69 69) u79 79),Z1774,(R u101 (R u85 Z2746 85) 101),Z3786⟩,⟨(R u20 Z943 20),Z1958,(R Z2909 u128 128),Z3932⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4047 u60 60),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u57 Z1254 57),(R u37 Z2287 37),Z3351⟩,⟨⟨(R u106 Z501 106),Z4143,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u27 Z1565 27),Z2551,Z3632⟩,⟨Z749,Z1810,Z2796,Z3831⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1998 101),(R u121 Z2941 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3976 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),Z2046,(R u121 Z3132 121)⟩,⟨⟨(R Z295 u69 69),Z4085,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u110 Z2379 110),Z3456⟩,⟨⟨(R u27 Z532 27),Z4163,(R u27 Z532 27),(R u27 Z532 27)⟩,(R Z1656 u128 128),Z2641,Z3680⟩,⟨Z823,Z1867,Z2839,Z3883⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,(R u21 Z1142 21),(R u57 Z2080 57),Z3231⟩,⟨⟨Z404,Z4104,Z404,Z404⟩,(R u85 Z1475 85),Z2401,Z3517⟩,⟨(R u92 Z599 92),Z1750,(R Z2695 u84 84),Z3761⟩,⟨(R u20 Z899 20),(R u37 Z1906 37),(R (R Z2880 u52 52) u64 64),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨⟨Z470,(R Z4130 u60 60),Z470,Z470⟩,Z1533,(R (R Z2459 u46 46) u64 64),Z3572⟩,⟨Z677,Z1785,Z2766,Z3792⟩,⟨(R u27 Z954 27),(R u37 Z1969 37),(R u57 Z2924 57),Z3936⟩⟩,⟨⟨⟨Z176,(R Z4066 u32 32),Z176,Z176⟩,Z1288,(R u110 (R u101 Z2304 101) 110),Z3395⟩,⟨⟨Z506,Z4147,Z506,Z506⟩,(R u27 Z1571 27),(R Z2566 u58 58),Z3644⟩,⟨Z779,Z1815,Z2802,Z3840⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R (R u121 Z2945 121) u122 122),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3960,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1065 85),Z2023,(R u121 Z3037 121)⟩,⟨⟨(R Z188 u84 84),(R Z4072 u32 32),(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1313 u58 58),(R u110 (R u106 Z2356 106) 110),Z3417⟩,⟨⟨Z517,Z4152,Z517,Z517⟩,Z1588,(R Z2591 u122 122),Z3653⟩,⟨Z788,(R Z1841 u52 52),Z2812,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2052,Z3155⟩,⟨⟨Z308,Z4090,Z308,Z308⟩,(R u92 Z1436 92),Z2387,Z3465⟩,⟨(R (R Z563 u79 79) u91 91),(R u37 (R u1 Z1678 1) 37),Z2646,Z3719⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),Z2851,Z3901⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2100 106) 121),(R Z3237 u59 59)⟩,⟨⟨Z429,Z4109,Z429,Z429⟩,Z1507,Z2414,Z3525⟩,⟨Z622,(R u106 Z1758 106),(R u37 (R u21 Z2710 21) 37),Z3775⟩,⟨Z929,(R u110 (R u101 Z1933 101) 110),(R (R Z2885 u52 52) u64 64),Z3923⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4040,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1228,Z2214,Z3331⟩,⟨⟨(R Z484 u42 42),Z4136,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1541,(R (R Z2486 u108 108) u128 128),Z3579⟩,⟨(R u110 Z713 110),Z1797,Z2776,Z3824⟩,⟨(R (R Z986 u84 84) u91 91),(R u101 Z1985 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),Z2030,Z3105⟩,⟨⟨Z261,(R (R Z4076 u32 32) u60 60),Z261,Z261⟩,(R u92 Z1317 92),(R u110 (R u106 Z2366 106) 110),Z3436⟩,⟨⟨Z521,(R Z4156 u60 60),Z521,Z521⟩,(R u92 Z1637 92),Z2613,Z3660⟩,⟨(R Z801 u32 32),Z1847,Z2823,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,Z2056,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z336,Z4096,Z336,Z336⟩,(R u92 (R (R Z1444 u84 84) u91 91) 92),Z2391,Z3495⟩,⟨(R Z586 u28 28),(R u101 (R u65 Z1704 65) 101),Z2678,Z3735⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),Z2856,Z3906⟩⟩,⟨⟨⟨Z113,Z4009,Z113,Z113⟩,(R u85 Z1171 85),(R u110 (R u106 Z2150 106) 110),(R Z3261 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4113,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1519,(R Z2430 u79 79),Z3551⟩,⟨(R Z643 u5 5),Z1771,(R u101 (R u85 Z2736 85) 101),Z3782⟩,⟨(R Z933 u84 84),(R u110 (R u101 Z1939 101) 110),(R Z2906 u128 128),Z3928⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4044,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u57 Z1245 57),(R Z2220 u108 108),Z3339⟩,⟨⟨Z496,Z4140,Z496,Z496⟩,Z1547,(R u121 Z2516 121),Z3611⟩,⟨Z736,Z1801,Z2793,Z3828⟩,⟨(R u20 Z1001 20),(R u101 Z1995 101),(R u121 Z2938 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3972 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),Z2043,(R u57 Z3117 57)⟩,⟨⟨Z285,Z4080,Z285,Z285⟩,(R u27 Z1358 27),(R u110 (R u106 Z2372 106) 110),Z3446⟩,⟨⟨(R u27 Z529 27),Z4160,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u92 Z1644 92),(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨Z819,Z1860,Z2832,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3994,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1132 21),Z2061,(R u110 Z3204 110)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,(R u21 Z1456 21),Z2398,Z3512⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1734 u42 42),Z2685,Z3758⟩,⟨(R u20 Z896 20),(R u101 Z1901 101),Z2863,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u20 Z1195 20),Z2181,Z3318⟩,⟨⟨Z460,Z4127,Z460,Z460⟩,Z1529,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3568⟩,⟨Z671,Z1775,Z2753,Z3787⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1959 37),(R Z2910 u128 128),Z3933⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4048,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u121 Z1268 121),(R u37 Z2291 37),Z3380⟩,⟨⟨(R u106 Z503 106),Z4144,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u27 Z1566 27),(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨Z750,Z1811,Z2797,Z3832⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1999 101),(R u121 Z2942 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3977 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),Z2048,(R u121 Z3137 121)⟩,⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2382,Z3458⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,Z1659,Z2642,Z3691⟩,⟨(R Z824 u79 79),(R Z1868 u108 108),Z2840,Z3885⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,(R u21 Z1144 21),(R u57 Z2083 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z405,Z4105,Z405,Z405⟩,(R u85 Z1488 85),Z2406,Z3519⟩,⟨(R u92 Z603 92),(R u106 Z1752 106),(R Z2696 u84 84),Z3762⟩,⟨Z903,(R u37 Z1908 37),(R (R Z2881 u52 52) u64 64),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4035 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,Z1537,(R (R Z2460 u44 44) u64 64),Z3574⟩,⟨(R Z694 u46 46),Z1787,Z2767,Z3816⟩,⟨(R u27 Z956 27),(R u37 Z1970 37),(R u57 Z2925 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z178,(R Z4067 u32 32),Z178,Z178⟩,Z1305,(R u110 (R u101 Z2310 101) 110),Z3401⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u27 Z1572 27),(R (R Z2567 u52 52) u58 58),Z3645⟩,⟨Z781,Z1817,Z2803,Z3841⟩,⟨(R u85 Z1060 85),Z2016,(R u121 Z3026 121),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3962 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),Z2025,(R u121 Z3039 121)⟩,⟨⟨(R Z191 u84 84),(R Z4073 u32 32),(R Z191 u84 84),(R Z191 u84 84)⟩,(R (R Z1314 u28 28) u58 58),(R u110 Z2359 110),Z3432⟩,⟨⟨(R u27 Z518 27),Z4153,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z1600 u79 79) u91 91),(R Z2592 u122 122),Z3654⟩,⟨Z790,(R (R Z1842 u44 44) u52 52),Z2813,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2053,Z3158⟩,⟨⟨Z318,Z4092,Z318,Z318⟩,(R u92 Z1439 92),Z2388,Z3467⟩,⟨Z565,(R u101 (R u65 Z1692 65) 101),Z2674,Z3721⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),Z2852,(R Z3903 u32 32)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R Z3258 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4110,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1510,Z2416,Z3545⟩,⟨Z631,Z1761,(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨(R Z930 u84 84),(R u101 Z1934 101),Z2886,(R Z3925 u32 32)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4041,(R u20 Z153 20),(R u20 Z153 20)⟩,Z1235,(R Z2217 u108 108),Z3333⟩,⟨⟨(R u106 Z489 106),Z4137,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1542,Z2488,Z3598⟩,⟨(R u110 Z715 110),Z1798,Z2790,Z3825⟩,⟨(R u20 Z990 20),(R u101 Z1986 101),(R u121 Z2935 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3968 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2031,(R u57 Z3106 57)⟩,⟨⟨Z262,(R Z4077 u32 32),Z262,Z262⟩,(R u92 Z1325 92),(R u110 (R u106 Z2367 106) 110),Z3437⟩,⟨⟨(R u27 Z522 27),(R Z4157 u60 60),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u92 Z1638 92),(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨Z815,Z1850,Z2824,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,Z2057,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4097 u60 60),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 (R (R Z1445 u84 84) u91 91) 92),Z2392,Z3508⟩,⟨(R Z587 u44 44),Z1712,Z2679,Z3739⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),Z2858,Z3909⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,(R u110 (R u106 Z2161 106) 110),(R Z3262 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1520,(R Z2432 u79 79),Z3563⟩,⟨(R Z644 u5 5),Z1772,(R u101 (R u85 Z2742 85) 101),Z3783⟩,⟨Z936,(R u110 (R u101 Z1940 101) 110),(R Z2907 u128 128),Z3930⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4045,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2221 u108 108),Z3341⟩,⟨⟨(R u106 Z498 106),Z4141,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1550,Z2537,Z3613⟩,⟨Z740,Z1808,Z2794,Z3829⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1996 101),(R u121 Z2939 121),Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3973 u79 79),Z35,Z35⟩,(R u21 Z1080 21),Z2044,(R u57 Z3118 57)⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u110 (R u106 Z2373 106) 110),Z3447⟩,⟨⟨Z530,Z4161,Z530,Z530⟩,Z1646,Z2626,Z3670⟩,⟨Z820,(R Z1865 u108 108),Z2837,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3997,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),Z2064,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z402,Z4101,Z402,Z402⟩,(R u21 Z1461 21),Z2399,Z3514⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1737 u42 42),Z2687,Z3759⟩,⟨(R u20 Z897 20),(R u101 (R Z1904 u69 69) 101),Z2869,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u20 Z1201 20),Z2185,Z3319⟩,⟨⟨Z462,Z4128,Z462,Z462⟩,Z1530,(R (R Z2457 u44 44) u46 46),Z3569⟩,⟨Z674,Z1782,Z2764,Z3789⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1960 37),(R Z2911 u128 128),Z3934⟩⟩,⟨⟨⟨Z163,Z4049,Z163,Z163⟩,(R u121 Z1271 121),(R u37 Z2296 37),Z3384⟩,⟨⟨(R u106 Z504 106),(R Z4145 u60 60),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1569,(R (R Z2563 u52 52) u58 58),Z3639⟩,⟨Z777,Z1813,Z2798,Z3833⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),(R u121 Z2943 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3978 u60 60) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1105 85),Z2049,(R u121 Z3138 121)⟩,⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u27 Z1367 27) u59 59),Z2383,Z3460⟩,⟨⟨Z547,(R Z4165 u60 60),Z547,Z547⟩,(R u37 (R u1 Z1666 1) 37),Z2643,Z3703⟩,⟨Z830,(R Z1869 u108 108),Z2841,Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1145 21),(R Z2086 u42 42),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,(R u85 Z1490 85),Z2409,Z3521⟩,⟨(R Z613 u108 108),(R u106 Z1753 106),(R Z2697 u84 84),Z3763⟩,⟨Z908,(R u37 Z1911 37),(R Z2882 u52 52),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,Z1222,(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,Z1538,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3575⟩,⟨(R Z695 u46 46),Z1788,Z2768,Z3820⟩,⟨Z981,(R u37 Z1971 37),(R u57 Z2926 57),Z3938⟩⟩,⟨⟨⟨Z180,(R Z4069 u32 32),Z180,Z180⟩,(R (R Z1310 u28 28) u58 58),(R u110 (R u101 Z2311 101) 110),Z3403⟩,⟨⟨Z513,Z4149,Z513,Z513⟩,Z1573,Z2583,Z3649⟩,⟨Z782,Z1818,Z2804,Z3854⟩,⟨(R u85 Z1061 85),Z2017,(R u121 Z3027 121),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
